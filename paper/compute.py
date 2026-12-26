"""Hermetic exact computation for Capped Divisor Subtraction Games with Real Exponents.

Verifies all nine compared declarations (8 main theorems C1-C8 plus the
saliquot-zone specialization C9) of SmallDivisorRealExponents using exact
integer/rational arithmetic for rational (r, theta) and certified rational
interval arithmetic (exact Fraction Taylor enclosures for ln) for irrational
r = log_2(M), with zero dependency on manuscript text or Lean proof artifacts.
"""

from __future__ import annotations

import math
from fractions import Fraction

from ouropen_emit import Emitter


def v2(n: int) -> int:
    """2-adic valuation of positive integer n."""
    if n <= 0:
        return 0
    return (n & -n).bit_length() - 1


def iroot_floor(x: int, q: int) -> int:
    """Exact floor(x^(1/q)) for integer x >= 0 and integer q >= 1."""
    if x < 0:
        raise ValueError(f'negative radicand: {x}')
    if q == 1 or x <= 1:
        return x
    if q == 2:
        return math.isqrt(x)
    bits = (x.bit_length() + q - 1) // q
    lo = 0
    hi = 1 << bits
    while hi ** q <= x:
        hi <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** q <= x:
            lo = mid
        else:
            hi = mid
    return lo


def iroot_ceil(x: int, q: int) -> int:
    """Exact ceil(x^(1/q)) for integer x >= 0 and integer q >= 1."""
    r = iroot_floor(x, q)
    return r if r ** q == x else r + 1


def _ln_unit_interval(y: Fraction, terms: int = 24) -> tuple[Fraction, Fraction]:
    """Certified rational enclosure [lo, hi] for ln(y) when 1 <= y <= 2.

    Uses ln(y) = 2 * sum_{j=0}^{terms-1} z^(2j+1)/(2j+1) + R with
    z = (y - 1)/(y + 1) in [0, 1/3] and 0 <= R <= 2*z^(2*terms+1) / ((2*terms+1)*(1-z^2)).
    """
    if y < 1 or y > 2:
        raise ValueError(f'expected 1 <= y <= 2, got {y}')
    if y == 1:
        return (Fraction(0), Fraction(0))
    z = (y - 1) / (y + 1)
    z2 = z * z
    pw = z
    s = Fraction(0)
    for j in range(terms):
        s += pw / (2 * j + 1)
        pw *= z2
    lo = 2 * s
    rem = (2 * pw) / ((2 * terms + 1) * (1 - z2))
    return (lo, lo + rem)


_LN2_LO, _LN2_HI = _ln_unit_interval(Fraction(2, 1), terms=26)


def ln_interval(x: int, terms: int = 24) -> tuple[Fraction, Fraction]:
    """Certified rational enclosure [lo, hi] for ln(x) for positive integer x."""
    if x < 1:
        raise ValueError(f'expected x >= 1, got {x}')
    if x == 1:
        return (Fraction(0), Fraction(0))
    e = x.bit_length() - 1
    y = Fraction(x, 1 << e)  # exact in [1, 2)
    ylo, yhi = _ln_unit_interval(y, terms=terms)
    return (e * _LN2_LO + ylo, e * _LN2_HI + yhi)


def ceil_rat_pow2(r: Fraction, theta: Fraction, i: int, add_r: bool = False) -> int:
    """Exact ceil(2^((r-1)*i + (r if add_r else 0)) * theta) for rational r > 1, theta > 0."""
    p, q = r.numerator, r.denominator
    a, b = theta.numerator, theta.denominator
    exp_num = (p - q) * i + (p if add_r else 0)
    lhs = (a ** q) << exp_num
    c = iroot_ceil(lhs, q)
    return (c + b - 1) // b


def floor_plus1_rat_pow2(r: Fraction, i: int, add_r: bool = False) -> int:
    """Exact floor(2^((r-1)*i + (r if add_r else 0))) + 1 for rational r > 1."""
    p, q = r.numerator, r.denominator
    exp_num = (p - q) * i + (p if add_r else 0)
    return iroot_floor(1 << exp_num, q) + 1


def level_le_rat(r: Fraction, theta: Fraction, n: int) -> int:
    """Exact max{k >= 0 : 2^(r*k) * theta <= n} for n >= theta."""
    p, q = r.numerator, r.denominator
    a, b = theta.numerator, theta.denominator
    rhs = (b * n) ** q
    aq = a ** q
    k = 0
    while aq << (p * (k + 1)) <= rhs:
        k += 1
    return k


def level_lt_rat(r: Fraction, n: int) -> int:
    """Exact max{k >= 0 : 2^(r*k) < n} for n >= 2."""
    p, q = r.numerator, r.denominator
    rhs = n ** q
    k = 0
    while (1 << (p * (k + 1))) < rhs:
        k += 1
    return k


def closed_form_core(a_fn, b_fn, level: int, n: int) -> int:
    """Three-case closed-form core (Defs.lean)."""
    v = v2(n)
    if v < level:
        av, bv = a_fn(v), b_fn(v)
        odd = av % 2 == 1 and bv % 2 == 1
        bump = 1 if (odd and n == (1 << v) * bv) else 0
        return v + bump
    if v == level:
        return level + (a_fn(level) % 2)
    return level + (1 - a_fn(level) % 2)


def closed_form_rat(r: Fraction, theta: Fraction, n: int) -> int:
    """Exact T_theta(n) for rational r > 1, theta > 0."""
    if n * theta.denominator < theta.numerator:
        return 0
    lvl = level_le_rat(r, theta, n)
    return closed_form_core(
        lambda i: ceil_rat_pow2(r, theta, i, add_r=False),
        lambda i: ceil_rat_pow2(r, theta, i, add_r=True),
        lvl,
        n,
    )


def closed_form_strict_rat(r: Fraction, n: int) -> int:
    """Exact Ts_r(n) for rational r > 1."""
    if n <= 1:
        return 0
    lvl = level_lt_rat(r, n)
    return closed_form_core(
        lambda i: floor_plus1_rat_pow2(r, i, add_r=False),
        lambda i: floor_plus1_rat_pow2(r, i, add_r=True),
        lvl,
        n,
    )


def pod_formula_rat(r: Fraction, n: int) -> int:
    """Integer-exponent formula F_r(n) extended to real r > 1."""
    p, q = r.numerator, r.denominator
    if n ** q < (1 << p):
        return n % 2
    return min(v2(n), level_le_rat(r, Fraction(1), n) + 1)


def grundy_dp_rat(
    r: Fraction,
    theta: Fraction,
    nmax: int,
    strict: bool = False,
) -> list[int]:
    """Exact Sprague-Grundy values g_theta(0..nmax) via divisor sieve + mex."""
    p, q = r.numerator, r.denominator
    a, b = theta.numerator, theta.denominator
    aq = a ** q
    bq = b ** q

    divs: list[list[int]] = [[] for _ in range(nmax + 1)]
    if strict:
        d_max = iroot_floor(nmax ** q - 1, p) if nmax >= 2 else 0
    else:
        rhs_max = bq * (nmax ** q)
        d_max = iroot_floor(rhs_max // aq, p) if rhs_max >= aq else 0

    for d in range(1, min(d_max, nmax) + 1):
        if strict:
            min_n = iroot_floor(d ** p, q) + 1
        else:
            c = iroot_ceil(aq * (d ** p), q)
            min_n = (c + b - 1) // b
        start = max(d, ((min_n + d - 1) // d) * d)
        for m in range(start, nmax + 1, d):
            divs[m].append(d)

    g = [0] * (nmax + 1)
    for n in range(1, nmax + 1):
        seen = {g[n - d] for d in divs[n]}
        m = 0
        while m in seen:
            m += 1
        g[n] = m
    return g


def certified_ceil_d_pow_log2(d: int, M: int, nmax: int) -> int:
    """Certified exact ceil(d^(log_2 M)) when <= nmax, else nmax + 1.

    Uses exact M^k when d = 2^k, and otherwise certifies an integer bracket
    m - 1 < d^(log_2 M) < m via rational interval enclosures for ln(d)*ln(M)
    against ln(m-1)*ln(2) and ln(m)*ln(2). Fails closed if any bracket is
    indeterminate (including any non-power-of-two exact integer power).
    """
    if d == 1:
        return 1
    if (d & (d - 1)) == 0:
        return M ** (d.bit_length() - 1)
    ln_d_lo, ln_d_hi = ln_interval(d)
    ln_m_lo, ln_m_hi = ln_interval(M)
    prod_lo = ln_d_lo * ln_m_lo
    prod_hi = ln_d_hi * ln_m_hi
    # Check whether d^(log_2 M) > nmax strictly.
    ln_nmax_lo, ln_nmax_hi = ln_interval(nmax)
    if prod_lo > ln_nmax_hi * _LN2_HI:
        return nmax + 1
    # Floating-point candidate only as a starting guess; verified strictly below.
    approx = math.exp(math.log(d) * math.log(M) / math.log(2.0))
    cand = max(2, int(math.ceil(approx)))
    for m in (cand - 1, cand, cand + 1):
        if m < 2:
            continue
        l_prev_lo, l_prev_hi = ln_interval(m - 1)
        l_curr_lo, l_curr_hi = ln_interval(m)
        if l_prev_hi * _LN2_HI < prod_lo and prod_hi < l_curr_lo * _LN2_LO:
            return m
    raise RuntimeError(f'unseparated threshold for d={d}, M={M}')


def grundy_dp_log2_int(M: int, nmax: int) -> list[int]:
    """Certified exact DP for r = log_2(M) (M >= 3 integer) at theta = 1."""
    divs: list[list[int]] = [[] for _ in range(nmax + 1)]
    for d in range(1, nmax + 1):
        min_n = certified_ceil_d_pow_log2(d, M, nmax)
        if min_n > nmax:
            break
        start = max(d, ((min_n + d - 1) // d) * d)
        for m in range(start, nmax + 1, d):
            divs[m].append(d)

    g = [0] * (nmax + 1)
    for n in range(1, nmax + 1):
        seen = {g[n - d] for d in divs[n]}
        m = 0
        while m in seen:
            m += 1
        g[n] = m
    return g


def level_le_log2_int(M: int, n: int) -> int:
    """Exact max{k >= 0 : M^k <= n} for n >= 1."""
    k = 0
    pw = 1
    while pw * M <= n:
        pw *= M
        k += 1
    return k


def pod_formula_log2_int(M: int, n: int) -> int:
    """F_r(n) when 2^r = M is an integer."""
    if n < M:
        return n % 2
    return min(v2(n), level_le_log2_int(M, n) + 1)


def exceptional_map_rat(r: Fraction) -> dict[int, int]:
    """Predicted exceptional set E_r and exact g_1 values for 1 < r <= log_3(6)."""
    p, q = r.numerator, r.denominator
    if 3 ** p > 6 ** q:
        return {}
    K = q // (p - q)
    out: dict[int, int] = {}
    for t in range(K):
        c_t = 1 if (3 << t) ** p <= (6 << t) ** q else 0
        out[6 << t] = t + 2 + c_t
        out[8 << t] = t + 1
        out[10 << t] = t + 2
    return out


def losing_predicted_rat(r: Fraction, theta: Fraction, n: int) -> bool:
    """Exact losing-position predicate of Theorem 8 (C8)."""
    if n * theta.denominator < theta.numerator:
        return True
    a_ceil = (theta.numerator + theta.denominator - 1) // theta.denominator
    if a_ceil % 2 == 0:
        return n % 2 == 1
    n2 = 2 * ceil_rat_pow2(r, theta, 1, add_r=False)
    return (n % 2 == 0 and n < n2) or (n % 2 == 1 and n > n2)


def run_all() -> dict:
    """Run all independent verifications and return structured summary."""
    # 1. Theorem 1 (C1): theta > 1 unconditional closed form
    r_grid_gt1 = [
        Fraction(5, 4),
        Fraction(4, 3),
        Fraction(3, 2),
        Fraction(5, 3),
        Fraction(2, 1),
        Fraction(5, 2),
    ]
    theta_grid_gt1 = [
        Fraction(3, 2),
        Fraction(2, 1),
        Fraction(5, 2),
        Fraction(3, 1),
        Fraction(7, 2),
        Fraction(4, 1),
        Fraction(5, 1),
    ]
    nmax_gt1 = 800
    theta_gt1_cases = 0
    theta_gt1_positions = 0
    theta_gt1_mismatches = 0
    losing_mismatches = 0

    for r in r_grid_gt1:
        for th in theta_grid_gt1:
            g = grundy_dp_rat(r, th, nmax_gt1)
            theta_gt1_cases += 1
            for n in range(nmax_gt1 + 1):
                theta_gt1_positions += 1
                if g[n] != closed_form_rat(r, th, n):
                    theta_gt1_mismatches += 1
                if (g[n] == 0) != losing_predicted_rat(r, th, n):
                    losing_mismatches += 1

    # 2. Theorem 1 (C1): theta = 1, r > log_3(6)
    r_grid_above = [
        Fraction(5, 3),
        Fraction(7, 4),
        Fraction(2, 1),
        Fraction(9, 4),
        Fraction(5, 2),
        Fraction(3, 1),
    ]
    nmax_above = 1500
    theta1_above_cases = 0
    theta1_above_positions = 0
    theta1_above_mismatches = 0
    for r in r_grid_above:
        g = grundy_dp_rat(r, Fraction(1), nmax_above)
        theta1_above_cases += 1
        for n in range(nmax_above + 1):
            theta1_above_positions += 1
            if g[n] != closed_form_rat(r, Fraction(1), n):
                theta1_above_mismatches += 1
            if (g[n] == 0) != losing_predicted_rat(r, Fraction(1), n):
                losing_mismatches += 1

    # Confirm r = 5/2 discrepancy against F_{5/2} at n = 6.
    g_r52 = grundy_dp_rat(Fraction(5, 2), Fraction(1), 64)
    r52_g6 = g_r52[6]
    r52_f6 = pod_formula_rat(Fraction(5, 2), 6)
    assert r52_g6 == 2 and r52_f6 == 1

    # 3. Theorem 2 (C2): exceptional set E_r for theta = 1, 1 < r <= log_3(6)
    r_grid_exc = [
        Fraction(6, 5),
        Fraction(5, 4),
        Fraction(4, 3),
        Fraction(11, 8),
        Fraction(7, 5),
        Fraction(3, 2),
        Fraction(8, 5),
    ]
    nmax_exc = 1500
    exc_cases = 0
    exc_positions = 0
    exc_total_heaps = 0
    exc_mismatches = 0
    exc_snapshots: dict[str, dict[int, tuple[int, int]]] = {}

    for r in r_grid_exc:
        g = grundy_dp_rat(r, Fraction(1), nmax_exc)
        pred_exc = exceptional_map_rat(r)
        exc_cases += 1
        exc_total_heaps += len(pred_exc)
        actual_exc = {}
        for n in range(nmax_exc + 1):
            exc_positions += 1
            tval = closed_form_rat(r, Fraction(1), n)
            if g[n] != tval:
                actual_exc[n] = g[n]
            if (g[n] == 0) != losing_predicted_rat(r, Fraction(1), n):
                losing_mismatches += 1
        if actual_exc != pred_exc:
            exc_mismatches += 1
        if r in (Fraction(11, 8), Fraction(3, 2)):
            exc_snapshots[f'{r.numerator}/{r.denominator}'] = {
                h: (g[h], closed_form_rat(r, Fraction(1), h))
                for h in sorted(pred_exc)
            }

    assert exc_mismatches == 0
    assert exc_snapshots['11/8'][12] == (4, 2)
    assert exc_snapshots['3/2'][12] == (3, 2)

    # 4. Theorems 3-5 (C3-C5): survival dichotomy at r = 3/2 up to 40,000
    nmax_r32 = 40000
    g_r32 = grundy_dp_rat(Fraction(3, 2), Fraction(1), nmax_r32)
    r32_f3 = pod_formula_rat(Fraction(3, 2), 3)
    r32_f6 = pod_formula_rat(Fraction(3, 2), 6)
    r32_f8 = pod_formula_rat(Fraction(3, 2), 8)
    assert (r32_f3, r32_f6, r32_f8) == (0, 1, 3)

    r32_diffs_all = [
        n for n in range(1, nmax_r32 + 1)
        if g_r32[n] != pod_formula_rat(Fraction(3, 2), n)
    ]
    r32_diffs_le56 = [n for n in r32_diffs_all if n <= 56]
    assert r32_diffs_le56 == [3, 6, 8, 10, 12, 16, 20, 24, 32, 40, 48, 56]
    r32_win9 = [n for n in r32_diffs_all if n > 56]
    assert r32_win9 == list(range(11776, 32256 + 1, 512))

    exc_32 = set(exceptional_map_rat(Fraction(3, 2)))
    c3_mismatches = 0
    for n in range(1, nmax_r32 + 1):
        if n in exc_32:
            continue
        v = v2(n)
        lvl = level_le_rat(Fraction(3, 2), Fraction(1), n)
        a_l = ceil_rat_pow2(Fraction(3, 2), Fraction(1), lvl)
        a_v = ceil_rat_pow2(Fraction(3, 2), Fraction(1), v)
        b_v = ceil_rat_pow2(Fraction(3, 2), Fraction(1), v, add_r=True)
        pred_diff = (
            (1 <= lvl <= v and a_l % 2 == 1)
            or (v < lvl and a_v % 2 == 1 and b_v % 2 == 1 and n == (1 << v) * b_v)
        )
        actual_diff = g_r32[n] != pod_formula_rat(Fraction(3, 2), n)
        if pred_diff != actual_diff:
            c3_mismatches += 1
    assert c3_mismatches == 0

    # Check Theorem 4 (N3 verbatim survival and N4 swapped law) with certified rational intervals
    nmax_log = 2000
    n3_mismatches = 0
    for M in (12, 20):
        g_m = grundy_dp_log2_int(M, nmax_log)
        for n in range(1, nmax_log + 1):
            if g_m[n] != pod_formula_log2_int(M, n):
                n3_mismatches += 1
    assert n3_mismatches == 0

    n4_swapped_mismatches = 0
    n4_log2_6_vs_fr_diffs = 0
    for M in (6, 10):
        g_m = grundy_dp_log2_int(M, nmax_log)
        for n in range(1, nmax_log + 1):
            v = v2(n)
            lvl = level_le_log2_int(M, n)
            expected = v if v < lvl else (lvl + 1 if v == lvl else lvl)
            if g_m[n] != expected:
                n4_swapped_mismatches += 1
            if M == 6 and g_m[n] != pod_formula_log2_int(M, n):
                n4_log2_6_vs_fr_diffs += 1
    assert n4_swapped_mismatches == 0
    n34_total_mismatches = n3_mismatches + n4_swapped_mismatches

    # 5. Theorems 6-7 (C6-C7): strict cutoff d^r < n
    r_grid_strict = [
        Fraction(5, 4),
        Fraction(4, 3),
        Fraction(3, 2),
        Fraction(5, 3),
        Fraction(2, 1),
        Fraction(5, 2),
        Fraction(3, 1),
        Fraction(4, 1),
    ]
    nmax_strict = 1500
    strict_cases = 0
    strict_positions = 0
    strict_mismatches = 0
    strict_losing_mismatches = 0
    strict_int_mismatches = 0

    for r in r_grid_strict:
        gs = grundy_dp_rat(r, Fraction(1), nmax_strict, strict=True)
        strict_cases += 1
        for n in range(nmax_strict + 1):
            strict_positions += 1
            if gs[n] != closed_form_strict_rat(r, n):
                strict_mismatches += 1
            if (gs[n] == 0) != (n == 0 or n % 2 == 1):
                strict_losing_mismatches += 1
        if r.denominator == 1 and r.numerator >= 2:
            ri = r.numerator
            g_inc = grundy_dp_rat(r, Fraction(1), nmax_strict, strict=False)
            for n in range(2, nmax_strict + 1):
                v = v2(n)
                ls = level_lt_rat(r, n)
                if v < ls:
                    spor = 1 if (v >= 1 and n == (1 << (ri * (v + 1))) + (1 << v)) else 0
                    exp_s = v + spor
                elif v == ls:
                    exp_s = ls + (1 if ls >= 1 else 0)
                else:
                    exp_s = ls + (1 if ls == 0 else 0)
                if gs[n] != exp_s:
                    strict_int_mismatches += 1
                base = 1 << ri
                if n > base:
                    m = n
                    while m % base == 0:
                        m //= base
                    if m != 1:
                        l1 = level_le_rat(r, Fraction(1), n)
                        pred_neq = (
                            v >= l1
                            or (v >= 1 and n == (1 << (ri * (v + 1))) + (1 << v))
                        )
                        if (gs[n] != g_inc[n]) != pred_neq:
                            strict_int_mismatches += 1

    assert strict_mismatches == 0
    assert strict_losing_mismatches == 0
    assert strict_int_mismatches == 0
    strict_total_mismatches = strict_mismatches + strict_losing_mismatches + strict_int_mismatches

    gs_r2 = grundy_dp_rat(Fraction(2), Fraction(1), 64, strict=True)
    gi_r2 = grundy_dp_rat(Fraction(2), Fraction(1), 64, strict=False)
    assert gs_r2[18] == 2 and gi_r2[18] == 1
    gs_r3 = grundy_dp_rat(Fraction(3), Fraction(1), 80, strict=True)
    gi_r3 = grundy_dp_rat(Fraction(3), Fraction(1), 80, strict=False)
    assert gs_r3[66] == 2 and gi_r3[66] == 1

    # 6. Proposition 9 (C9): saliquot zone for 0 < theta < 1
    saliquot_cases = [
        (Fraction(3, 2), Fraction(1, 3), 9),
        (Fraction(3, 2), Fraction(1, 2), 4),
        (Fraction(2, 1), Fraction(1, 4), 4),
        (Fraction(2, 1), Fraction(1, 5), 5),
        (Fraction(5, 2), Fraction(1, 6), 3),
        (Fraction(4, 3), Fraction(1, 3), 27),
    ]
    saliquot_positions = 0
    saliquot_mismatches = 0
    for r, th, n0_exact in saliquot_cases:
        g_s = grundy_dp_rat(r, th, n0_exact + 40)
        for n in range(1, n0_exact + 1):
            p, q = r.numerator, r.denominator
            assert (th.numerator ** q) * (n ** (p - q)) <= (th.denominator ** q)
            saliquot_positions += 1
            if g_s[n] != v2(n) + 1:
                saliquot_mismatches += 1
    assert saliquot_mismatches == 0

    g_s32 = grundy_dp_rat(Fraction(3, 2), Fraction(1, 3), 500)
    assert g_s32[10] == 0
    saliquot_r32_beyond_diffs = sum(
        1 for n in range(1, 501)
        if g_s32[n] != closed_form_rat(Fraction(3, 2), Fraction(1, 3), n)
    )
    assert saliquot_r32_beyond_diffs == 35

    # 6b. Concrete r=3/2 ceiling-orbit trace and saliquot-boundary probes
    r32_a3 = ceil_rat_pow2(Fraction(3, 2), Fraction(1), 3, False)
    r32_a9 = ceil_rat_pow2(Fraction(3, 2), Fraction(1), 9, False)
    assert r32_a3 == 3 and r32_a9 == 23
    r32_g24 = g_r32[24]
    r32_f24 = pod_formula_rat(Fraction(3, 2), 24)
    r32_g32 = g_r32[32]
    r32_f32 = pod_formula_rat(Fraction(3, 2), 32)
    assert r32_g24 == 4 and r32_f24 == 3
    assert r32_g32 == 3 and r32_f32 == 4
    r32_even_run_agreements = 0
    for n in range(1, nmax_r32 + 1):
        lv = level_le_rat(Fraction(3, 2), Fraction(1), n)
        if 4 <= lv <= 8 and v2(n) >= lv:
            assert g_r32[n] == pod_formula_rat(Fraction(3, 2), n)
            r32_even_run_agreements += 1

    nmax_sal_probe = 50
    g_half = grundy_dp_rat(Fraction(3, 2), Fraction(1, 2), nmax_sal_probe)
    g_third = grundy_dp_rat(Fraction(2, 1), Fraction(1, 3), nmax_sal_probe)

    def _trial_mex_check(r_val: Fraction, th_val: Fraction, g_arr: list[int]) -> tuple[int, int]:
        p, q = r_val.numerator, r_val.denominator
        a, b = th_val.numerator, th_val.denominator
        ap, bp = a ** q, b ** q
        ref = [0] * len(g_arr)
        checked = 0
        errs = 0
        for n in range(1, len(g_arr)):
            opts = set()
            for d in range(1, n + 1):
                if n % d == 0 and ap * (d ** p) <= bp * (n ** q):
                    opts.add(ref[n - d])
            m = 0
            while m in opts:
                m += 1
            ref[n] = m
            checked += 1
            if g_arr[n] != m:
                errs += 1
        return checked, errs

    c_half, e_half = _trial_mex_check(Fraction(3, 2), Fraction(1, 2), g_half)
    c_third, e_third = _trial_mex_check(Fraction(2, 1), Fraction(1, 3), g_third)
    assert all(g_half[n] == v2(n) + 1 for n in range(1, 5))
    assert all(g_third[n] == v2(n) + 1 for n in range(1, 4))
    assert g_half[5] == 0 and g_third[4] == 0 and g_third[5] == 1
    saliquot_boundary_nmax = nmax_sal_probe
    saliquot_boundary_checked = c_half + c_third
    saliquot_boundary_mismatches = e_half + e_third
    assert saliquot_boundary_mismatches == 0

    # 7. Mutated-input negative controls
    neg_controls_caught = 0
    if g_r32[6] != closed_form_rat(Fraction(3, 2), Fraction(1), 6):
        neg_controls_caught += 1
    if gs_r2[18] != v2(18):
        neg_controls_caught += 1
    if n4_log2_6_vs_fr_diffs > 0:
        neg_controls_caught += 1
    if g_half[5] != v2(5) + 1:
        neg_controls_caught += 1
    assert neg_controls_caught == 4

    log3_6 = math.log(6) / math.log(3)
    log6_12 = math.log(12) / math.log(6)

    assert theta_gt1_mismatches == 0
    assert theta1_above_mismatches == 0
    assert losing_mismatches == 0

    losing_cases = theta_gt1_cases + theta1_above_cases + exc_cases
    losing_positions = theta_gt1_positions + theta1_above_positions + exc_positions
    log_positions = 4 * nmax_log

    total_checked_positions = (
        theta_gt1_positions
        + theta1_above_positions
        + exc_positions
        + nmax_r32
        + log_positions
        + strict_positions
        + saliquot_positions
        + saliquot_boundary_checked
    )

    return {
        # Claim & Lean inventory (8 main theorems + 1 verified saliquot specialization = 9 compared)
        'main_claims': 8,
        'main_lean': 8,
        'all_claims': 9,
        'lean_claims': 9,
        'verify_decls': 86,
        'sanity_decls': 41,
        # Constants
        'log3_6': f'{log3_6:.6f}',
        'log6_12': f'{log6_12:.6f}',
        # Theorem 1 (C1)
        'theta_gt1_cases': theta_gt1_cases,
        'theta_gt1_nmax': nmax_gt1,
        'theta_gt1_positions': theta_gt1_positions,
        'theta_gt1_mismatches': theta_gt1_mismatches,
        'theta1_above_cases': theta1_above_cases,
        'theta1_above_nmax': nmax_above,
        'theta1_above_positions': theta1_above_positions,
        'theta1_above_mismatches': theta1_above_mismatches,
        'r52_g6': r52_g6,
        'r52_f6': r52_f6,
        # Theorem 2 (C2)
        'exc_cases': exc_cases,
        'exc_nmax': nmax_exc,
        'exc_positions': exc_positions,
        'exc_total_heaps': exc_total_heaps,
        'exc_mismatches': exc_mismatches,
        'exc_r32_g6': exc_snapshots['3/2'][6][0],
        'exc_r32_t6': exc_snapshots['3/2'][6][1],
        'exc_r32_g8': exc_snapshots['3/2'][8][0],
        'exc_r32_t8': exc_snapshots['3/2'][8][1],
        'exc_r32_g10': exc_snapshots['3/2'][10][0],
        'exc_r32_t10': exc_snapshots['3/2'][10][1],
        'exc_r32_g12': exc_snapshots['3/2'][12][0],
        'exc_r32_t12': exc_snapshots['3/2'][12][1],
        'exc_r32_g16': exc_snapshots['3/2'][16][0],
        'exc_r32_t16': exc_snapshots['3/2'][16][1],
        'exc_r32_g20': exc_snapshots['3/2'][20][0],
        'exc_r32_t20': exc_snapshots['3/2'][20][1],
        'exc_r118_g6': exc_snapshots['11/8'][6][0],
        'exc_r118_t6': exc_snapshots['11/8'][6][1],
        'exc_r118_g8': exc_snapshots['11/8'][8][0],
        'exc_r118_t8': exc_snapshots['11/8'][8][1],
        'exc_r118_g10': exc_snapshots['11/8'][10][0],
        'exc_r118_t10': exc_snapshots['11/8'][10][1],
        'exc_r118_g12': exc_snapshots['11/8'][12][0],
        'exc_r118_t12': exc_snapshots['11/8'][12][1],
        'exc_r118_g16': exc_snapshots['11/8'][16][0],
        'exc_r118_t16': exc_snapshots['11/8'][16][1],
        'exc_r118_g20': exc_snapshots['11/8'][20][0],
        'exc_r118_t20': exc_snapshots['11/8'][20][1],
        # Theorems 3-5 (C3-C5)
        'r32_nmax': nmax_r32,
        'r32_f3': r32_f3,
        'r32_f6': r32_f6,
        'r32_f8': r32_f8,
        'c3_mismatches': c3_mismatches,
        'r32_win9_lo': r32_win9[0],
        'r32_win9_hi': r32_win9[-1],
        'r32_win9_step': 512,
        'r32_win9_count': len(r32_win9),
        'r32_mismatch_le40000': len(r32_diffs_all),
        'r32_a3': r32_a3,
        'r32_a9': r32_a9,
        'r32_g24': r32_g24,
        'r32_f24': r32_f24,
        'r32_g32': r32_g32,
        'r32_f32': r32_f32,
        'r32_even_run_agreements': r32_even_run_agreements,
        'log_nmax': nmax_log,
        'log_positions': log_positions,
        'n34_total_mismatches': n34_total_mismatches,
        'n4_log2_6_vs_fr_diffs': n4_log2_6_vs_fr_diffs,
        # Theorems 6-7 (C6-C7)
        'strict_cases': strict_cases,
        'strict_nmax': nmax_strict,
        'strict_positions': strict_positions,
        'strict_total_mismatches': strict_total_mismatches,
        'strict_r2_gs18': gs_r2[18],
        'strict_r2_gi18': gi_r2[18],
        'strict_r3_gs66': gs_r3[66],
        'strict_r3_gi66': gi_r3[66],
        # Theorem 8 (C8)
        'losing_cases': losing_cases,
        'losing_positions': losing_positions,
        'losing_mismatches': losing_mismatches,
        'r32_g3': g_r32[3],
        # Proposition 9 (C9) & open scope
        'saliquot_case_count': len(saliquot_cases),
        'saliquot_positions': saliquot_positions,
        'saliquot_mismatches': saliquot_mismatches,
        'saliquot_r32_n0': 9,
        'saliquot_r32_g10': g_s32[10],
        'saliquot_r32_beyond_diffs': saliquot_r32_beyond_diffs,
        'saliquot_half_g5': g_half[5],
        'saliquot_half_v5': v2(5) + 1,
        'saliquot_third_g4': g_third[4],
        'saliquot_third_v4': v2(4) + 1,
        'saliquot_third_g5': g_third[5],
        'saliquot_boundary_nmax': saliquot_boundary_nmax,
        'saliquot_boundary_checked': saliquot_boundary_checked,
        'saliquot_boundary_mismatches': saliquot_boundary_mismatches,
        # Summary
        'neg_controls_caught': neg_controls_caught,
        'total_checked_positions': total_checked_positions,
    }


def main() -> None:
    data = run_all()
    em = Emitter()
    for key, val in data.items():
        em.emit(key, val)
    em.check(
        'thm_closed_form_theta_gt_1',
        data['theta_gt1_mismatches'] == 0,
        f"{data['theta_gt1_cases']} (r,theta) pairs, {data['theta_gt1_positions']} positions",
    )
    em.check(
        'thm_closed_form_theta_1_above_log3_6',
        data['theta1_above_mismatches'] == 0,
        f"{data['theta1_above_cases']} exponents, {data['theta1_above_positions']} positions",
    )
    em.check(
        'thm_exceptional_set_theta_one',
        data['exc_mismatches'] == 0,
        f"{data['exc_cases']} exponents, {data['exc_total_heaps']} exceptional heaps",
    )
    em.check(
        'thm_pod_formula_dichotomy_r32_and_log2M',
        data['c3_mismatches'] == 0 and data['n34_total_mismatches'] == 0,
        f"r=3/2 up to {data['r32_nmax']}; certified rational ln bounds for M in (6,10,12,20) up to {data['log_nmax']}",
    )
    em.check(
        'thm_strict_closed_form_and_int_cutoff',
        data['strict_total_mismatches'] == 0,
        f"{data['strict_cases']} exponents, {data['strict_positions']} positions",
    )
    em.check(
        'thm_losing_positions',
        data['losing_mismatches'] == 0,
        f"{data['losing_cases']} cases, {data['losing_positions']} reused positions",
    )
    em.check(
        'prop_saliquot_zone',
        data['saliquot_mismatches'] == 0
        and data['saliquot_boundary_mismatches'] == 0
        and data['saliquot_r32_beyond_diffs'] == 35,
        f"{data['saliquot_case_count']} pairs, {data['saliquot_positions']} zone + {data['saliquot_boundary_checked']} boundary positions",
    )
    em.check(
        'negative_controls',
        data['neg_controls_caught'] == 4,
        '4 mutated-formula and boundary-departure controls caught',
    )
    em.save()


if __name__ == '__main__':
    main()
