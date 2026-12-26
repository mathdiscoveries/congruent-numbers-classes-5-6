"""Pure-Python exact segmented sieve for T(lo, hi) and classical families A, B."""

from __future__ import annotations

import json
import math
from pathlib import Path

_DOMAIN = json.loads((Path(__file__).resolve().parent / 'domain.json').read_text(encoding='utf-8'))
LO = int(_DOMAIN['lo'])
HI = int(_DOMAIN['hi'])


def small_primes(limit: int) -> list[int]:
    """Return all primes <= limit."""
    flags = bytearray(b'\x01') * (limit + 1)
    flags[0] = flags[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if flags[p]:
            start = p * p
            flags[start::p] = b'\x00' * len(range(start, limit + 1, p))
    return [p for p in range(2, limit + 1) if flags[p]]


def targets_and_families(lo: int = LO, hi: int = HI) -> tuple[list[int], list[int], list[int]]:
    """Return sorted exact lists (T, family A primes 5 mod 8, family B 2p with p 3 mod 8)."""
    primes = small_primes(math.isqrt(hi))
    first = lo + 1
    n_len = hi - first
    sqf = bytearray(b'\x01') * n_len
    pmask = bytearray(b'\x01') * n_len
    for p in primes:
        q = p * p
        s_sq = (-first) % q
        sqf[s_sq::q] = b'\x00' * len(range(s_sq, n_len, q))
        s_p = max(q, ((first + p - 1) // p) * p) - first
        if s_p < n_len:
            pmask[s_p::p] = b'\x00' * len(range(s_p, n_len, p))

    t_list = [
        first + i
        for i in range(n_len)
        if sqf[i] and ((first + i) % 8 == 5 or (first + i) % 16 == 6)
    ]
    a_list = [first + i for i in range(n_len) if pmask[i] and (first + i) % 8 == 5]

    plo, phi = lo // 2, (hi + 1) // 2
    pfirst = plo + 1
    plen = phi - pfirst
    pmask2 = bytearray(b'\x01') * plen
    plim = math.isqrt(phi)
    for p in primes:
        if p > plim:
            break
        s_p = max(p * p, ((pfirst + p - 1) // p) * p) - pfirst
        if s_p < plen:
            pmask2[s_p::p] = b'\x00' * len(range(s_p, plen, p))
    b_list = [
        2 * (pfirst + i)
        for i in range(plen)
        if pmask2[i] and (pfirst + i) % 8 == 3 and lo < 2 * (pfirst + i) < hi
    ]
    return t_list, a_list, b_list
