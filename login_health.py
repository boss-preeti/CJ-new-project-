"""Real-login health check: uses the engine's own login path so a matchmaking
ban / protection-bypass refusal is reported the same way the farm sees it."""
import asyncio
import json
import os
import sys

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
os.chdir(r"C:\Users\Linuxito\Desktop\Gloryx")
sys.path.insert(0, r"C:\Users\Linuxito\Desktop\Gloryx")

import br_engine  # noqa: E402


def load_accounts():
    out = []
    for name in sorted(os.listdir("teams")):
        if not (name.startswith("group_") and name.endswith(".json")):
            continue
        with open(os.path.join("teams", name), encoding="utf-8") as f:
            d = json.load(f)
        for a in d.get("accounts", []):
            out.append({"squad": name, "uid": a.get("uid"),
                        "password": a.get("password"), "account_id": a.get("account_id")})
    return out


async def main():
    accounts = load_accounts()
    print(f"checking {len(accounts)} accounts with a real login...\n", flush=True)
    results = []
    for a in accounts:
        try:
            res = await br_engine.process_account_uid_pass(
                a["uid"], a["password"], region_hint="ME")
        except Exception as e:
            res = f"EXC:{type(e).__name__}:{e}"
        if res == "BANNED":
            verdict = "BANNED"
        elif isinstance(res, dict):
            verdict = "OK" if res.get("account_id") else "NO_ACCOUNT"
            a["level"] = res.get("level")
        else:
            verdict = "FAIL"
        a["verdict"] = verdict
        if isinstance(res, dict):
            a["nickname"] = res.get("nickname")
            a["region"] = res.get("region")
        results.append(a)
        print(f"{verdict:9s} {a['squad']:26s} uid={a['uid']} acct={a['account_id']} "
              f"lvl={a.get('level')} nick={a.get('nickname')}", flush=True)
        await asyncio.sleep(1.0)

    with open("account_health.json", "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    bad = [r for r in results if r["verdict"] != "OK"]
    print("\n=== summary ===")
    print("ok:", sum(1 for r in results if r["verdict"] == "OK"),
          " banned:", sum(1 for r in results if r["verdict"] == "BANNED"),
          " fail:", sum(1 for r in results if r["verdict"] == "FAIL"))
    print("non-ok:", [(r["squad"], r["uid"], r["verdict"]) for r in bad])


asyncio.run(main())
