"""Generate publication-grade 300-DPI figures for Draft 3.

Imports exact Sprague-Grundy and closed-form functions directly from
`compute.py` so every plotted point matches the verified numbers.
"""

from __future__ import annotations

import math
import sys
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
import numpy as np

DRAFT_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(DRAFT_DIR))

from compute import (
    ceil_rat_pow2,
    closed_form_rat,
    exceptional_map_rat,
    grundy_dp_log2_int,
    grundy_dp_rat,
    level_le_log2_int,
    pod_formula_log2_int,
    pod_formula_rat,
    v2,
)

OUT_DIR = Path(__file__).resolve().parent

NAVY = '#1B365D'
TEAL = '#0E7C7B'
CORAL = '#D1495B'
GOLD = '#D99B26'
SLATE = '#4A5568'
LIGHT_BLUE = '#EBF3FA'
LIGHT_AMBER = '#FDF4E3'
LIGHT_GRAY = '#F4F6F8'

plt.rcParams.update({
    'font.family': 'DejaVu Sans',
    'font.size': 9.0,
    'axes.titlesize': 10.2,
    'axes.titleweight': 'bold',
    'axes.labelsize': 9.2,
    'axes.edgecolor': '#CBD5E0',
    'axes.linewidth': 0.8,
    'xtick.labelsize': 8.2,
    'ytick.labelsize': 8.2,
    'legend.fontsize': 8.0,
    'figure.dpi': 300,
    'savefig.dpi': 300,
})


def make_hero() -> Path:
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(12.4, 3.38), gridspec_kw={'width_ratios': [1.02, 1.18]}
    )
    fig.patch.set_facecolor('white')

    # --- Panel A: Phase diagram in (r, theta) ---
    log3_6 = math.log(6) / math.log(3)
    ax1.set_xlim(1.0, 3.0)
    ax1.set_ylim(0.0, 2.6)

    # Shaded regions
    ax1.axhspan(1.0, 2.6, color=LIGHT_BLUE, zorder=0)
    ax1.axhspan(0.0, 1.0, color=LIGHT_AMBER, alpha=0.85, zorder=0)

    # Vertical dashed line at r = log_3(6)
    ax1.plot(
        [log3_6, log3_6], [1.0, 2.55],
        linestyle=':', color=SLATE, linewidth=1.0, zorder=2
    )

    # Line theta = 1 split into exceptional segment and unconditional segment
    ax1.plot(
        [1.02, log3_6], [1.0, 1.0],
        color=CORAL, linewidth=4.2, solid_capstyle='butt', zorder=4,
        label=r'$\theta = 1,\; 1 < r \leq \log_3 6$: finite $E_r$ (Thm. 2)'
    )
    ax1.plot(
        [log3_6, 3.0], [1.0, 1.0],
        color=TEAL, linewidth=3.8, solid_capstyle='butt', zorder=4,
        label=r'$\theta = 1,\; r > \log_3 6$: $g_1 = T_1$ (Thm. 1)'
    )
    ax1.scatter(
        [log3_6], [1.0], s=48, color=CORAL, edgecolor='white',
        linewidth=1.1, zorder=6
    )

    # Strict cutoff limit annotation (theta -> 1+)
    ax1.annotate(
        r'Strict $d^r < n$ ($\theta \to 1^+$): $gs_r = Ts_r$, $0$ exc. (Thm. 6)',
        xy=(1.92, 1.04), xytext=(1.22, 1.48),
        fontsize=7.6, color=NAVY, fontweight='normal',
        bbox=dict(boxstyle='round,pad=0.28', fc='white', ec=NAVY, lw=0.8, alpha=0.95),
        arrowprops=dict(arrowstyle='->', color=NAVY, lw=1.0, connectionstyle='arc3,rad=-0.12'),
        zorder=7,
    )

    # Region labels
    ax1.text(
        2.08, 2.22,
        r'$\theta > 1,\; r > 1$: Unconditional $g_\theta = T_\theta$ (Thm. 1)',
        ha='center', va='center', fontsize=8.4, fontweight='bold', color=NAVY,
        bbox=dict(boxstyle='round,pad=0.3', fc='white', ec='#A0AEC0', lw=0.7, alpha=0.94),
        zorder=5,
    )

    ax1.text(
        2.44, 1.12,
        r'$\theta=1,\; r>\log_3 6$: $g_1 = T_1$ (Thm. 1)',
        ha='center', va='bottom', fontsize=7.4, color=TEAL, fontweight='bold',
        zorder=6,
    )

    ax1.annotate(
        r'$\log_3 6 \approx 1.631$, $|E_r| = 3\lfloor 1/(r-1)\rfloor$ (Thm. 2)',
        xy=(1.34, 0.99), xytext=(1.05, 0.42),
        fontsize=7.3, color=CORAL, fontweight='bold',
        bbox=dict(boxstyle='round,pad=0.25', fc='white', ec=CORAL, lw=0.8),
        arrowprops=dict(arrowstyle='->', color=CORAL, lw=1.0),
        zorder=7,
    )

    ax1.text(
        2.40, 0.46,
        r'$0 < \theta < 1$: $g_\theta = v_2+1$ on $1 \leq n \leq \theta^{-1/(r-1)}$' '\n'
        r'(Prop. 9); beyond $N_0$: OPEN',
        ha='center', va='center', fontsize=7.2, color='#7B341E',
        bbox=dict(boxstyle='round,pad=0.28', fc='white', ec=GOLD, lw=0.9, alpha=0.95),
        zorder=5,
    )

    ax1.set_xlabel(r'Exponent $r > 1$')
    ax1.set_ylabel(r'Threshold multiplier $\theta$')
    ax1.set_title('A. Complete phase map of $\\Gamma(r,\\theta)$', loc='left', pad=8)
    ax1.set_xticks([1.0, 1.4, log3_6, 2.0, 2.5, 3.0])
    ax1.set_xticklabels(['1.0', '1.4', r'$\log_3 6$', '2.0', '2.5', '3.0'])
    ax1.set_yticks([0.0, 0.5, 1.0, 1.5, 2.0, 2.5])
    ax1.grid(True, linestyle='--', alpha=0.25, color=SLATE)

    # --- Panel B: r = 3/2, theta = 1 on n = 1..36 ---
    r32 = Fraction(3, 2)
    nmax = 36
    g = grundy_dp_rat(r32, Fraction(1), nmax)
    t_vals = [closed_form_rat(r32, Fraction(1), n) for n in range(nmax + 1)]
    f_vals = [pod_formula_rat(r32, n) for n in range(nmax + 1)]
    exc_set = set(exceptional_map_rat(r32))

    ns = np.arange(1, nmax + 1)
    g_arr = np.array(g[1:])
    t_arr = np.array(t_vals[1:])
    f_arr = np.array(f_vals[1:])

    # Shade L = 3 failure window (2^(9/2) = 22.627 .. 36)
    ax2.axvspan(22.63, 36.5, color='#FEF3C7', alpha=0.65, zorder=0)
    ax2.text(
        30.5, 4.52, r'Window $L=3$ ($A_3=3$ odd)' '\n' r'$g_1 = T_1 \neq F_{3/2}$ at $n=24,32$',
        ha='center', va='top', fontsize=7.5, color='#92400E',
        bbox=dict(boxstyle='round,pad=0.25', fc='white', ec=GOLD, lw=0.7, alpha=0.94),
        zorder=5,
    )

    # Baseline stems for F_{3/2} and T_1
    ax2.plot(
        ns, f_arr, linestyle=':', color='#94A3B8', linewidth=1.1,
        marker='s', markersize=3.5, markerfacecolor='none', markeredgecolor='#64748B',
        label=r'Integer-$r$ law $F_{3/2}(n)$', zorder=2,
    )
    ax2.plot(
        ns, t_arr, linestyle='--', color=TEAL, linewidth=1.1,
        marker='^', markersize=3.8, markerfacecolor='white', markeredgecolor=TEAL,
        label=r'Closed form $T_1(n)$', zorder=3,
    )

    # Normal agreement points vs exceptional points
    normal_mask = np.array([n not in exc_set for n in ns])
    exc_mask = ~normal_mask

    ax2.scatter(
        ns[normal_mask], g_arr[normal_mask], s=26, color=NAVY, zorder=5,
        label=r'Exact $g_1(n) = T_1(n)$'
    )
    ax2.scatter(
        ns[exc_mask], g_arr[exc_mask], s=54, color=CORAL, edgecolor='white',
        linewidth=0.9, zorder=7, label=r'Exceptional $E_{3/2} = \{6,8,10,12,16,20\}$'
    )

    # Vertical connectors showing deviation g_1 vs T_1 on E_{3/2}
    for h in sorted(exc_set):
        ax2.plot([h, h], [t_vals[h], g[h]], color=CORAL, linewidth=1.4, zorder=4)

    # Annotate key heaps
    ax2.annotate(
        r'$n=3$: $g_1=1$' '\n' r'($F_{3/2}=0$)',
        xy=(3, 1.05), xytext=(1.5, 2.35),
        fontsize=7.4, color=NAVY,
        arrowprops=dict(arrowstyle='->', color=NAVY, lw=0.85),
        zorder=8,
    )
    ax2.annotate(
        r'$n=6$: $g_1=3$' '\n' r'($T_1=1$)',
        xy=(6, 3.05), xytext=(7.8, 3.65),
        fontsize=7.5, color=CORAL, fontweight='bold',
        arrowprops=dict(arrowstyle='->', color=CORAL, lw=0.9),
        zorder=8,
    )
    ax2.annotate(
        r'$n=24$: $g_1=T_1=4$' '\n' r'($F_{3/2}=3$)',
        xy=(23.8, 4.0), xytext=(13.5, 3.92),
        fontsize=7.4, color='#92400E',
        arrowprops=dict(arrowstyle='->', color='#92400E', lw=0.85),
        zorder=8,
    )

    ax2.set_xlim(0.2, 36.8)
    ax2.set_ylim(-0.3, 4.75)
    ax2.set_yticks([0, 1, 2, 3, 4])
    ax2.set_xticks([1, 6, 12, 18, 24, 30, 36])
    ax2.set_xlabel(r'Heap size $n$')
    ax2.set_ylabel('Sprague\u2013Grundy value')
    ax2.set_title(r'B. Exceptional set $E_{3/2}$ and first failure window ($r=3/2$, $\theta=1$)', loc='left', pad=8)
    ax2.grid(True, linestyle='--', alpha=0.25, color=SLATE)
    ax2.legend(
        loc='upper center', bbox_to_anchor=(0.5, -0.22),
        framealpha=0.95, edgecolor='#CBD5E0', ncol=4, fontsize=6.9,
        columnspacing=0.9, handletextpad=0.4,
    )

    fig.tight_layout(w_pad=2.0)
    out = OUT_DIR / 'hero_phase_diagram.png'
    fig.savefig(out, bbox_inches='tight')
    plt.close(fig)
    return out


def make_dichotomy_and_strict() -> Path:
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.2, 3.95), gridspec_kw={'width_ratios': [1.05, 1.15]}
    )
    fig.patch.set_facecolor('white')

    # --- Panel A: Survival dichotomy across levels L = 1..18 ---
    levels = np.arange(1, 19)
    # Parity of A_L for three regimes:
    # Row 2 (top): 2^r = 12 (A_L = 6^L even -> all survive)
    # Row 1 (mid): r = 3/2 (A_L = ceil(2^(L/2)): odd at L = 3, 9, 13, 17)
    # Row 0 (bot): 2^r = 6  (A_L = 3^L odd -> all swapped)
    par_12 = [0 for _ in levels]  # 0 = even (F_r survives), 1 = odd (swapped L <-> L+1)
    par_32 = [ceil_rat_pow2(Fraction(3, 2), Fraction(1), int(L)) % 2 for L in levels]
    par_6 = [1 for _ in levels]

    rows = [
        (0, r'$2^r = 6$ ($A_L = 3^L$, Thm. 4(N4))', par_6),
        (1, r'$r = 3/2$ ($A_L = \lceil 2^{L/2}\rceil$, Thm. 5)', par_32),
        (2, r'$2^r = 12$ ($A_L = 6^L$, Thm. 4(N3))', par_12),
    ]

    for y_idx, _, parities in rows:
        for L, p in zip(levels, parities):
            color = CORAL if p == 1 else TEAL
            rect = mpatches.FancyBboxPatch(
                (L - 0.38, y_idx - 0.30), 0.76, 0.60,
                boxstyle='round,pad=0.03,rounding_size=0.10',
                facecolor=color, edgecolor='white', linewidth=0.9, alpha=0.92,
                zorder=3,
            )
            ax1.add_patch(rect)
            txt = 'O' if p == 1 else 'E'
            ax1.text(
                L, y_idx, txt, ha='center', va='center',
                color='white', fontsize=7.6, fontweight='bold', zorder=4,
            )

    ax1.set_xlim(0.3, 18.7)
    ax1.set_ylim(-0.65, 2.75)
    ax1.set_xticks(levels)
    ax1.set_yticks([0, 1, 2])
    ax1.set_yticklabels([r[1] for r in rows], fontsize=8.1)
    ax1.set_xlabel(r'Level index $L \geq 1$ (governs $v_2(n) \geq L$ via parity of $A_L$)')
    ax1.set_title(r'A. Parity of $A_L$ drives the survival dichotomy of $F_r$', loc='left', pad=8)

    # Highlight odd failure windows for r = 3/2
    odd_ls = [int(L) for L, p in zip(levels, par_32) if p == 1]
    ax1.text(
        9.5, 2.52,
        f'At $r=3/2$, failure windows in $L \\leq 18$: $L \\in \\{{{", ".join(map(str, odd_ls))}\\}}$',
        ha='center', va='center', fontsize=7.9, color=NAVY,
        bbox=dict(boxstyle='round,pad=0.25', fc=LIGHT_GRAY, ec='#CBD5E0', lw=0.7),
    )

    p_even = mpatches.Patch(color=TEAL, label=r'E: $A_L$ even ($F_r$ holds off $E_r$)')
    p_odd = mpatches.Patch(color=CORAL, label=r'O: $A_L$ odd ($L \leftrightarrow L+1$ swap off $E_r$)')
    ax1.legend(
        handles=[p_even, p_odd], loc='lower center', bbox_to_anchor=(0.5, -0.34),
        ncol=2, frameon=True, framealpha=0.95, edgecolor='#CBD5E0', fontsize=7.6,
    )
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    # --- Panel B: Strict vs inclusive cutoff at r = 2, n = 1..32 ---
    nmax_b = 32
    r2 = Fraction(2, 1)
    gs = grundy_dp_rat(r2, Fraction(1), nmax_b, strict=True)
    gi = grundy_dp_rat(r2, Fraction(1), nmax_b, strict=False)

    ns_b = np.arange(1, nmax_b + 1)
    gs_arr = np.array(gs[1:])
    gi_arr = np.array(gi[1:])

    # Highlight power-of-4 level thresholds n = 4, 16
    for thresh in (4, 16):
        ax2.axvline(thresh, color='#CBD5E0', linestyle=':', linewidth=1.0, zorder=1)

    ax2.plot(
        ns_b, gi_arr, linestyle='--', color=SLATE, linewidth=1.0,
        marker='o', markersize=4.4, markerfacecolor='white', markeredgecolor=SLATE,
        label=r'Inclusive $g_1(n)$ ($d^2 \leq n$)', zorder=3,
    )
    ax2.plot(
        ns_b, gs_arr, linestyle='-', color=NAVY, linewidth=1.2,
        marker='D', markersize=4.0, markerfacecolor=NAVY, markeredgecolor=NAVY,
        label=r'Strict $gs_2(n)$ ($d^2 < n$)', zorder=4,
    )

    # Highlight differing heaps with subtle vertical connectors
    for n in range(1, nmax_b + 1):
        if gs[n] != gi[n]:
            col = CORAL if n == 18 else GOLD
            ax2.plot([n, n], [gi[n], gs[n]], color=col, linewidth=1.8, zorder=2)

    # Highlight sporadic heap n = 18
    ax2.scatter(
        [18], [gs[18]], s=72, color=CORAL, edgecolor='white', linewidth=1.0, zorder=6,
        label=r'Sporadic bump $n = 2^{2(v+1)}+2^v$ ($n=18$)'
    )
    ax2.annotate(
        r'Sporadic $n=18$ ($v=1 < L_s=2$):' '\n' r'$gs_2(18)=2$ vs. $g_1(18)=1$',
        xy=(18, 2.08), xytext=(19.2, 3.38),
        fontsize=7.3, color=CORAL, fontweight='bold',
        bbox=dict(boxstyle='round,pad=0.24', fc='white', ec=CORAL, lw=0.8),
        arrowprops=dict(arrowstyle='->', color=CORAL, lw=1.0, connectionstyle='arc3,rad=0.14'),
        zorder=7,
    )
    ax2.annotate(
        r'Swapped ($n>4, n\neq 4^k, v\geq L_1$)' '\n' r'(e.g. $n=6, 8, 12, 20$)',
        xy=(8, 1.05), xytext=(3.8, 3.32),
        fontsize=7.2, color='#92400E',
        bbox=dict(boxstyle='round,pad=0.24', fc='white', ec=GOLD, lw=0.8),
        arrowprops=dict(arrowstyle='->', color=GOLD, lw=1.0),
        zorder=7,
    )

    ax2.set_xlim(0.2, 32.8)
    ax2.set_ylim(-0.3, 4.15)
    ax2.set_yticks([0, 1, 2, 3, 4])
    ax2.set_xticks([1, 4, 8, 12, 16, 20, 24, 28, 32])
    ax2.set_xlabel(r'Heap size $n$')
    ax2.set_ylabel('Sprague\u2013Grundy value')
    ax2.set_title(r'B. Strict ($d^2 < n$) vs. inclusive ($d^2 \leq n$) values at $r = 2$', loc='left', pad=8)
    ax2.grid(True, linestyle='--', alpha=0.25, color=SLATE)
    ax2.legend(
        loc='lower center', bbox_to_anchor=(0.5, -0.34),
        ncol=2, frameon=True, framealpha=0.95, edgecolor='#CBD5E0', fontsize=7.4,
    )

    fig.tight_layout(w_pad=2.2)
    out = OUT_DIR / 'dichotomy_and_strict.png'
    fig.savefig(out, bbox_inches='tight')
    plt.close(fig)
    return out


def make_orbit_and_saliquot() -> Path:
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.2, 3.25), gridspec_kw={'width_ratios': [1.05, 1.15]}
    )
    fig.patch.set_facecolor('white')

    # --- Panel A: Ceiling-sequence parity A_i = ceil(2^(i/2)) at r = 3/2 ---
    r32 = Fraction(3, 2)
    t1 = Fraction(1)
    levels = list(range(13))
    a_vals = [ceil_rat_pow2(r32, t1, i, False) for i in levels]
    colors = [
        NAVY if i == 0 else (CORAL if (a % 2 == 1) else TEAL)
        for i, a in zip(levels, a_vals)
    ]

    # Exact L = 9 failure window endpoints (multiples of 2^9 = 512 with L_1(n) = 9)
    win9_mults = [
        n for n in range(512, 40001, 512)
        if 2 ** 27 <= n ** 2 < 2 ** 30
    ]
    win9_lo, win9_hi = win9_mults[0], win9_mults[-1]

    ax1.bar(
        levels, a_vals, color=colors, edgecolor='white', linewidth=0.9,
        width=0.72, zorder=3
    )
    for i, a in zip(levels, a_vals):
        ax1.text(
            i, a + 1.4, str(a), ha='center', va='bottom',
            fontsize=7.3, fontweight='bold' if (i >= 1 and a % 2 == 1) else 'normal',
            color=CORAL if (i >= 1 and a % 2 == 1) else NAVY, zorder=5
        )

    # Highlight the even run L = 4..8
    ax1.axvspan(3.55, 8.45, color=LIGHT_BLUE, alpha=0.85, zorder=1)
    ax1.text(
        6.0, 56.5,
        r'Levels $L = 4\ldots 8$ ($A_L$ even):' '\n' r'$g_1 = F_{3/2}$ on $v_2 \geq L$ ($n \notin E_{3/2}$)',
        ha='center', va='center', fontsize=7.2, color=NAVY,
        bbox=dict(boxstyle='round,pad=0.26', fc='white', ec=TEAL, lw=0.8, alpha=0.95),
        zorder=6,
    )

    ax1.annotate(
        r'$A_3 = 3$ (odd): first level flip' '\n' r'($g_1(24)=4 \neq 3$)',
        xy=(3, 8.4), xytext=(-0.25, 34.5),
        fontsize=7.1, color=CORAL, fontweight='bold',
        bbox=dict(boxstyle='round,pad=0.22', fc='white', ec=CORAL, lw=0.8),
        arrowprops=dict(arrowstyle='->', color=CORAL, lw=0.95, connectionstyle='arc3,rad=0.14'),
        zorder=7,
    )
    ax1.annotate(
        rf'$A_9 = {a_vals[9]}$ (odd): ${len(win9_mults)}$ multiples' '\n' rf'of $512$ in $[{win9_lo:,},\,{win9_hi:,}]$ flip',
        xy=(8.92, 29.0), xytext=(4.35, 36.5),
        fontsize=7.0, color=CORAL, fontweight='bold',
        bbox=dict(boxstyle='round,pad=0.22', fc='white', ec=CORAL, lw=0.8),
        arrowprops=dict(arrowstyle='->', color=CORAL, lw=0.95, connectionstyle='arc3,rad=-0.12'),
        zorder=7,
    )

    base_patch = mpatches.Patch(color=NAVY, label=r'Level $0$ ($A_0=1$): parity base case ($L=0$)')
    odd_patch = mpatches.Patch(color=CORAL, label=r'Odd $A_L$ ($L\geq 1$): $v_2\geq L$ swaps vs. $F_{3/2}$ off $E_{3/2}$ (Thm. 3)')
    even_patch = mpatches.Patch(color=TEAL, label=r'Even $A_L$ ($L\geq 1$): $v_2\geq L$ agrees with $F_{3/2}$ off $E_{3/2}$')
    ax1.set_xticks(levels)
    ax1.set_xlim(-0.65, 12.65)
    ax1.set_ylim(0, 74)
    ax1.set_xlabel(r'Halving level $i$')
    ax1.set_ylabel(r'Ceiling threshold $A_i = \lceil 2^{i/2} \rceil$')
    ax1.set_title(r'A. Ceiling parity $A_i$ at $\theta = 1$, $r = 3/2$ (off $E_{3/2}$)', loc='left', pad=8)
    ax1.grid(True, axis='y', linestyle='--', alpha=0.25, color=SLATE, zorder=0)
    ax1.legend(
        handles=[base_patch, odd_patch, even_patch], loc='upper center',
        bbox_to_anchor=(0.5, -0.22), ncol=1, frameon=True,
        framealpha=0.95, edgecolor='#CBD5E0', fontsize=7.0
    )

    # --- Panel B: Saliquot boundary sharpness at r = 3/2, theta = 1/2 ---
    nmax_s = 24
    g_half = grundy_dp_rat(Fraction(3, 2), Fraction(1, 2), nmax_s)
    ns = np.arange(1, nmax_s + 1)
    sal = np.array([v2(int(n)) + 1 for n in ns])
    gh = np.array(g_half[1:])

    # Shade saliquot zone 1 <= n <= 4
    ax2.axvspan(0.4, 4.5, color='#E6FFFA', alpha=0.9, zorder=0)
    ax2.axvline(4.5, color=TEAL, linestyle='--', linewidth=1.3, zorder=2)

    ax2.plot(
        ns, sal, linestyle=':', color='#94A3B8', linewidth=1.2,
        marker='s', markersize=4.0, markerfacecolor='white', markeredgecolor='#64748B',
        label=r'Uncapped saliquot $v_2(n) + 1$', zorder=3
    )

    in_zone = ns <= 4
    depart = (ns > 4) & (gh != sal)
    agree_out = (ns > 4) & (gh == sal)

    ax2.scatter(
        ns[in_zone], gh[in_zone], s=48, color=TEAL, edgecolor='white',
        linewidth=0.8, zorder=5, label=r'Saliquot zone $1 \leq n \leq 4$ (Prop. 9)'
    )
    ax2.scatter(
        ns[agree_out], gh[agree_out], s=32, color=NAVY, zorder=5,
        label=r'Beyond zone: $g_{1/2}(n) = v_2(n) + 1$'
    )
    ax2.scatter(
        ns[depart], gh[depart], s=50, color=CORAL, edgecolor='white',
        linewidth=0.8, zorder=6, label=r'Beyond zone: $g_{1/2}(n) \neq v_2(n) + 1$'
    )

    for n_val in ns[depart]:
        ax2.plot(
            [n_val, n_val], [gh[n_val - 1], sal[n_val - 1]],
            color=CORAL, linewidth=1.1, alpha=0.55, zorder=4
        )

    ax2.annotate(
        r'Cap activates at $n=5$:' '\n' r'$d=5$ illegal $\Rightarrow g_{1/2}(5)=0$',
        xy=(5, 0.14), xytext=(8.8, 4.48),
        fontsize=7.2, color=CORAL, fontweight='bold',
        bbox=dict(boxstyle='round,pad=0.24', fc='white', ec=CORAL, lw=0.8),
        arrowprops=dict(arrowstyle='->', color=CORAL, lw=0.95, connectionstyle='arc3,rad=0.16'),
        zorder=7,
    )
    ax2.text(
        2.45, 4.92, r'Zone' '\n' r'$n \leq 4$', ha='center', va='top',
        fontsize=7.4, color=TEAL, fontweight='bold',
        bbox=dict(boxstyle='round,pad=0.22', fc='white', ec=TEAL, lw=0.7),
        zorder=6,
    )

    ax2.set_xlim(0.4, 24.6)
    ax2.set_ylim(-0.35, 5.55)
    ax2.set_yticks([0, 1, 2, 3, 4, 5])
    ax2.set_xticks([1, 4, 8, 12, 16, 20, 24])
    ax2.set_xlabel(r'Heap size $n$')
    ax2.set_ylabel('Sprague\u2013Grundy value')
    ax2.set_title(r'B. Sharp saliquot boundary at $r = 3/2$, $\theta = 1/2$ ($N_0 = 4$)', loc='left', pad=8)
    ax2.grid(True, linestyle='--', alpha=0.25, color=SLATE)
    ax2.legend(
        loc='upper center', bbox_to_anchor=(0.5, -0.22),
        ncol=2, frameon=True, framealpha=0.95, edgecolor='#CBD5E0', fontsize=7.2
    )

    fig.tight_layout(w_pad=2.2)
    out = OUT_DIR / 'orbit_and_saliquot.png'
    fig.savefig(out, bbox_inches='tight')
    plt.close(fig)
    return out


def main() -> None:
    p1 = make_hero()
    p2 = make_dichotomy_and_strict()
    print(f'Wrote {p1} and {p2}')


if __name__ == '__main__':
    main()
