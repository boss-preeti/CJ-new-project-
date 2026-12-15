"""Homer active skill (id 5506): REST equip + in-match UDP caster.

Ported from the reference implementation in
``C:\\Users\\Linuxito\\Desktop\\Glory farming\\squad_worker\\homer.py``.
The skill channel is a dedicated UDP socket that sends cmd 248
(RUDP_USE_ACTIVE_SKILL) with an OICQ/TEA payload, a CRC7 header and an
ordered (cycling) message key.  Nothing runs at import time.
"""
from __future__ import annotations

import asyncio
import random
import socket
import struct
import time
from typing import Optional

import httpx

SKILL_ID = 5506
CMD_USE_ACTIVE_SKILL = 248

# The skill channel uses its own msg-key window, separate from the match
# session's 90..109 range.  Keys are handed out in order, current value first.
_MSG_KEY_MIN = 0x6E  # 110
_MSG_KEY_MAX = 0x75  # 117
_MSG_KEY_COUNT = _MSG_KEY_MAX - _MSG_KEY_MIN + 1

_DELTA = 0x9E3779B9
_ROUNDS = 16
_M32 = 0xFFFFFFFF


# ---------------------------------------------------------------------------
# Skill TEA (plaintext-block CBC feedback, as used by cmd 248)
# ---------------------------------------------------------------------------

def _tea_enc_block_words(v0: int, v1: int, k0: int, k1: int,
                         k2: int, k3: int):
    s = 0
    for _ in range(_ROUNDS):
        s = (s + _DELTA) & _M32
        v0 = (v0 + ((((v1 << 4) + k0) & _M32)
                    ^ ((v1 + s) & _M32)
                    ^ (((v1 >> 5) + k1) & _M32))) & _M32
        v1 = (v1 + ((((v0 << 4) + k2) & _M32)
                    ^ ((v0 + s) & _M32)
                    ^ (((v0 >> 5) + k3) & _M32))) & _M32
    return v0, v1


def _tea_encode_skill(payload: bytes, key: bytes) -> bytes:
    """Byte-for-byte port of the reference ``tea_encode`` for cmd 248."""
    if not key or len(key) < 16:
        raise ValueError("skill TEA requires a 16-byte key")
    pad_len = (8 - (len(payload) + 10) % 8) % 8
    padded = bytes([pad_len, 0, 0]) + bytes(pad_len) + bytes(payload) + bytes(7)
    if len(padded) % 8:
        padded += bytes(8 - len(padded) % 8)
    k0, k1, k2, k3 = struct.unpack("<4I", bytes(key)[:16])
    out = bytearray(len(padded))
    pi = pc = bytes(8)
    for off in range(0, len(padded), 8):
        blk = bytes(a ^ b for a, b in zip(padded[off:off + 8], pc))
        e0, e1 = _tea_enc_block_words(
            struct.unpack_from("<I", blk, 0)[0],
            struct.unpack_from("<I", blk, 4)[0], k0, k1, k2, k3)
        enc = struct.pack("<2I", e0, e1)
        out[off:off + 8] = bytes(a ^ b for a, b in zip(enc, pi))
        pi = padded[off:off + 8]      # plaintext-block feedback (homer variant)
        pc = bytes(out[off:off + 8])
    return bytes(out)


# ---------------------------------------------------------------------------
# CRC7 / varints (self-contained, same polynomial as the match channel)
# ---------------------------------------------------------------------------

def _build_crc7_table():
    table = []
    for b in range(256):
        c = 0
        for i in range(8):
            top = ((c >> 6) & 1) ^ ((b >> (7 - i)) & 1)
            c = (c << 1) & 0x7F
            if top:
                c ^= 0x09
        table.append(c)
    return table


_CRC7 = _build_crc7_table()


def crc7_buf(crc: int, data: bytes) -> int:
    for b in data:
        crc = _CRC7[((crc << 1) ^ b) & 0xFF]
    return crc


def uleb_encode(n: int) -> bytes:
    n &= 0xFFFFFFFFFFFFFFFF
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            break
    return bytes(out)


def zigzag_encode(n: int) -> bytes:
    n = int(n)
    return uleb_encode((n << 1) ^ (n >> 63))


# ---------------------------------------------------------------------------
# Logging adapter: accepts print-style callables or (msg, level) loggers
# ---------------------------------------------------------------------------

def _call_log(log, message: str, level: str = "info") -> None:
    if not callable(log):
        return
    for attempt in (
        lambda: log(message, level),
        lambda: log(level, message),
        lambda: log(message),
    ):
        try:
            attempt()
            return
        except TypeError:
            continue
        except Exception:
            return


# ---------------------------------------------------------------------------
# REST equip: GiveAccountNewbieRoles + SelectPresetLoadout
# ---------------------------------------------------------------------------

_ROLE_HEADERS = {
    "x-ga": "v1 1",
    "content-type": "application/x-www-form-urlencoded",
    "accept-encoding": "deflate, gzip",
    "user-agent": (
        "UnityPlayer/2022.3.47f1 (UnityWebRequest/1.0, libcurl/8.5.0-DEV)"
    ),
    "accept": "*/*",
    "x-unity-version": "2022.3.47f1",
}


def _role_headers(jwt_token: str, server_url: str, release_version: str) -> dict:
    host = (str(server_url)
            .replace("https://", "").replace("http://", "")
            .split("/")[0])
    headers = dict(_ROLE_HEADERS)
    headers.update({
        "authorization": f"Bearer {jwt_token}",
        "host": host,
        "releaseversion": str(release_version),
    })
    return headers


async def _post_role(url: str, payload: bytes, headers: dict) -> bool:
    timeout = httpx.Timeout(6.0)
    try:
        async with httpx.AsyncClient(verify=False, timeout=timeout) as client:
            resp = await client.post(url, headers=headers, content=payload)
            await resp.aread()
            return int(resp.status_code) == 200
    except Exception:
        return False


async def _encoded_body(create_proto_fn, aes_encrypt_fn, fields: dict,
                        aes_key, aes_iv) -> bytes:
    proto = create_proto_fn(fields)
    enc = aes_encrypt_fn(proto, aes_key, aes_iv)
    if asyncio.iscoroutine(enc):
        enc = await enc
    if isinstance(enc, str):
        return bytes.fromhex(enc)
    return bytes(enc)


async def _give_account_newbie_roles(jwt_token: str, server_url: str,
                                     release_version: str, aes_key, aes_iv,
                                     create_proto_fn, aes_encrypt_fn,
                                     log=None) -> bool:
    url = f"{str(server_url).rstrip('/')}/GiveAccountNewbieRoles"
    payload = await _encoded_body(create_proto_fn, aes_encrypt_fn,
                                  {"1": 1}, aes_key, aes_iv)
    ok = await _post_role(url, payload,
                          _role_headers(jwt_token, server_url, release_version))
    _call_log(log, f"[HOMER] GiveAccountNewbieRoles {'OK' if ok else 'FAILED'}",
              "debug" if ok else "warning")
    return ok


async def _select_preset_loadout(jwt_token: str, server_url: str,
                                 release_version: str, aes_key, aes_iv,
                                 create_proto_fn, aes_encrypt_fn,
                                 log=None) -> bool:
    url = f"{str(server_url).rstrip('/')}/SelectPresetLoadout"
    fields = {
        "1": {"1": 102000037},
        "2": {"1": 102000037, "2": 50462976,
              "3": 414929892933512066, "4": 0},
        "6": {"1": {"1": 1, "2": 102000037,
                    "3": {"1": 3, "2": SKILL_ID},
                    "6": "PRESET 1", "7": 1}},
        "11": 1,
    }
    payload = await _encoded_body(create_proto_fn, aes_encrypt_fn,
                                  fields, aes_key, aes_iv)
    ok = await _post_role(url, payload,
                          _role_headers(jwt_token, server_url, release_version))
    _call_log(log, f"[HOMER] SelectPresetLoadout {'OK' if ok else 'FAILED'}",
              "debug" if ok else "warning")
    return ok


async def equip_homer(jwt_token: str, server_url: str, release_version: str,
                      aes_key, aes_iv, create_proto_fn, aes_encrypt_fn,
                      log=None) -> bool:
    """Equip the Homer skill.  True only when *both* REST calls succeed."""
    if not (jwt_token and server_url and aes_key and aes_iv):
        return False
    ok1 = await _give_account_newbie_roles(
        jwt_token, server_url, release_version, aes_key, aes_iv,
        create_proto_fn, aes_encrypt_fn, log)
    await asyncio.sleep(0.4)
    ok2 = await _select_preset_loadout(
        jwt_token, server_url, release_version, aes_key, aes_iv,
        create_proto_fn, aes_encrypt_fn, log)
    return bool(ok1) and bool(ok2)


# ---------------------------------------------------------------------------
# In-match caster
# ---------------------------------------------------------------------------

class HomerCaster:
    """Async sender for the cmd 248 skill packet on a private UDP socket."""

    SKILL_ID = SKILL_ID

    def __init__(self, host: str, port: int, key: bytes, log=None):
        if not key or len(key) < 16:
            raise ValueError("HomerCaster requires a 16-byte match key")
        self.server_addr = (str(host), int(port))
        self.key = bytes(key)[:16]
        self.log = log
        self._sock: Optional[socket.socket] = None
        self._order_id = random.randint(0x8000, 0xFFF0) & 0xFFFF
        self._msg_key = random.randint(_MSG_KEY_MIN, _MSG_KEY_MAX)
        self._lock = asyncio.Lock()

    # -- lifecycle ---------------------------------------------------------

    def connect(self) -> None:
        """Open the private, non-blocking UDP socket (idempotent)."""
        if self._sock is not None:
            return
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        try:
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 131072)
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, 131072)
        except Exception:
            pass
        try:
            # Windows: stop ICMP port-unreachable from raising WSAECONNRESET
            if hasattr(socket, "SIO_UDP_CONNRESET"):
                sock.ioctl(socket.SIO_UDP_CONNRESET, False)
        except Exception:
            pass
        sock.setblocking(False)
        self._sock = sock

    async def close(self) -> None:
        sock, self._sock = self._sock, None
        if sock is not None:
            try:
                sock.close()
            except Exception:
                pass

    # -- key ordering ------------------------------------------------------

    def _next_order(self) -> int:
        self._order_id = (self._order_id + 1) & 0xFFFF
        return self._order_id

    def _next_msg_key(self) -> int:
        """Return the current key first, then advance (the "ordered" fix)."""
        current = self._msg_key
        self._msg_key = _MSG_KEY_MIN + (
            (self._msg_key - _MSG_KEY_MIN + 1) % _MSG_KEY_COUNT
        )
        return current

    # -- packet ------------------------------------------------------------

    def build_packet(self, tick: int, x: int, y: int, z: int,
                     target_uid: int = 0) -> bytes:
        payload = (
            uleb_encode(self.SKILL_ID)
            + uleb_encode(target_uid)
            + zigzag_encode(tick)
            + zigzag_encode(x)
            + zigzag_encode(y)
            + zigzag_encode(z)
        )
        enc = _tea_encode_skill(payload, self.key)
        k = self.key[0]
        kk = (k << 8) | k
        frame = bytearray([self._next_msg_key(), 0x00])
        frame += struct.pack("<H", self._next_order() ^ kk)
        frame += struct.pack("<H", CMD_USE_ACTIVE_SKILL ^ kk)
        frame += struct.pack("<H", len(enc) ^ kk)
        frame += enc
        frame[1] = crc7_buf(0, bytes(frame[2:])) & 0x7F
        return bytes(frame)

    # -- cast --------------------------------------------------------------

    async def cast(self, tick: int, x: int, y: int, z: int,
                   target_uid: int = 0) -> bool:
        """Send one Homer skill packet.  Network errors are swallowed."""
        try:
            if self._sock is None:
                self.connect()
            pkt = self.build_packet(tick, x, y, z, target_uid)
            async with self._lock:
                loop = asyncio.get_running_loop()
                await loop.sock_sendto(self._sock, pkt, self.server_addr)
            return True
        except asyncio.CancelledError:
            raise
        except Exception as exc:
            _call_log(self.log, f"[HOMER] cast failed: {exc!r}", "debug")
            return False


__all__ = [
    "HomerCaster", "equip_homer", "SKILL_ID", "CMD_USE_ACTIVE_SKILL",
]
