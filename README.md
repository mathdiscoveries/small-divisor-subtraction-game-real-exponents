# Capped Divisor Subtraction Games with Real Exponents (Lean 4)

Formalization of the Sprague-Grundy theory for the real-exponent capped divisor subtraction game family $\Gamma(r, \theta)$ ($\theta \ge 1$, the strict cutoff $d^r < n$, and the saliquot zone for $0 < \theta < 1$) in Lean 4 (`leanprover/lean4:v4.35.0`) with Mathlib.

> **Status & Disclosure:** Generated and checked by AI systems; the human maintainer (Tyler B. Hughes) directed problem selection, operated the automated workflow, and curated the repository without manually authoring or refereeing the proofs. Raw prompt and session transcripts are not included in this archive. **No human mathematician has yet refereed the proof.**

## Problem Statement

For real parameters $r > 1$ and $\theta > 0$, $\Gamma(r, \theta)$ is the normal-play impartial game on a single heap of size $n \ge 0$ in which a legal move reduces $n$ to $n - d$ for any divisor $d \mid n$ with $d \ge 1$ and $\theta d^r \le n$. In the strict-cutoff variant, the cap is $d^r < n$.

For real $r > 1$ and $\theta \ge 1$, let $v_2(n)$ be the 2-adic valuation of $n$, $L_\theta(n) = \max\{k \ge 0 : 2^{rk}\theta \le n\}$ (defaulting to $0$ when $n < \theta$; for $r > 1$ and $\theta \ge 1$ every qualifying $k$ satisfies $k \le n$), $A_i = \lceil 2^{(r-1)i}\theta \rceil$, and $B_i = \lceil 2^{(r-1)i+r}\theta \rceil$. Define $T_\theta(n) = 0$ for $n < \theta$ and, for $n \ge \theta$:
- $v + [A_v \text{ odd} \land B_v \text{ odd} \land n = 2^v B_v]$ when $v < L$,
- $L + [A_L \text{ odd}]$ when $v = L$,
- $L + [A_L \text{ even}]$ when $v > L$.

## Formalized Results (8 Main Theorems + 1 Verified Specialization; 9 of 9 Compared Declarations)

All 9 compared declarations in `comparator.json` (8 main theorems C1–C8 plus 1 verified Iannucci–Larsson saliquot specialization C9) are proved unconditionally in `Solution.lean` and the `SmallDivisorRealExponents` library:

| Claim | Paper Label | Declaration | Summary |
|---|---|---|---|
| C1 | Theorem 1 | `thm_closed_form` | For $r > 1$, $\theta \ge 1$ with $\theta > 1$ or $3^r > 6$, $g_\theta(n) = T_\theta(n)$ for all $n \ge 0$ (Theorem T, Corollaries C1–C2). |
| C2 | Theorem 2 | `thm_exceptional_set_theta_one` | At $\theta = 1$, $1 < r \le \log_3 6$, $g_1(n) = T_1(n)$ off $E_r = \{6, 8, 10\} \cdot 2^t$ ($0 \le t < \lfloor 1/(r-1) \rfloor$), with exact values and strict inequality $g_1 \ne T_1$ at every point of $E_r$ (Theorem X). |
| C3 | Theorem 3 | `thm_pod_formula_exact_and_finite` | Exact mismatch criterion against the integer-$r$ formula $F_r(n)$ off $E_r$, and finiteness dichotomy $\{n : g_1(n) \ne F_r(n)\}$ finite iff $\{i : A_i \text{ odd}\}$ finite (Theorems N1–N2). |
| C4 | Theorem 4 | `thm_pod_formula_n3_n4` | Verbatim survival $g_1(n) = F_r(n)$ when $2^r = 4b$ (integer $b \ge 1$), and swapped law when $2^r = 2a$ (odd integer $a \ge 3$) (Theorems N3–N4). |
| C5 | Theorem 5 | `thm_pod_formula_n5_n6` | Dense no-go class in every $(x, y) \subset (1, \infty)$, plus infinitely many failures and infinitely many $v_2(n) \ge L(n)$ agreements at $r = 3/2$ (Theorems N5–N6). |
| C6 | Theorem 6 | `thm_strict_closed_form` | Exact closed form for the strict cutoff $d^r < n$ (via $\theta \to 1^+$ reduction in `strict_closed_form_eq`) and losing-position classification ($n = 0$ or $n$ odd, proved directly by strong induction on heap size in `strict_losing_iff`) (Theorems B1, B3). |
| C7 | Theorem 7 | `thm_strict_int_cutoff` | Exact strict-cutoff formula at integer $r \ge 2$ and mismatch characterization against $g_1(n)$ for $n > 2^r$ not a power of $2^r$ (Theorems B2, B4). |
| C8 | Theorem 8 | `thm_losing_positions` | Complete classification of losing positions $g_\theta(n) = 0$ for all $r > 1$, $\theta \ge 1$ (Theorem A1). |
| C9 | Proposition 9 (Lemma S) | `thm_saliquot_zone` | Verified Iannucci–Larsson saliquot specialization: for $r > 1$, $0 < \theta < 1$, and $n \ge 1$ with $\theta n^{r-1} \le 1$, $g_\theta(n) = v_2(n) + 1$. |

**Scope boundary:** For $0 < \theta < 1$, this formalization proves only the saliquot specialization $\theta n^{r-1} \le 1$ (Proposition 9 / Lemma S, specializing Iannucci–Larsson). The general $0 < \theta < 1$ regime beyond that zone remains open and is not claimed here.

## Verification & Structure

- `Challenge.lean` — 79-non-blank-line specification module holding the 16 definitions and 9 compared theorem statements (with intentional `sorry` placeholders for Palomar Comparator).
- `Solution.lean` — Exports the proved `SmallDivisorRealExponents` library matching `Challenge.lean` via `comparator.json`.
- `SmallDivisorRealExponents/` — Modular proof library (`Defs.lean`, `MexGrundy.lean`, `Halving.lean`, `Exceptional.lean`, `Dichotomy.lean`, `StrictAndSaliquot.lean`), plus `Sanity.lean` (9 hypothesis-satisfiability witnesses and 32 positive/negative definition tests covering all 16 definitions) and `Verify.lean`.
- `SmallDivisorRealExponents/Verify.lean` — Audits axioms across all 86 explicitly listed declarations (the 9 compared theorems and 77 supporting public lemmas and theorems). Every audited declaration depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` outside `Challenge.lean` and zero `native_decide`.
- `SmallDivisorRealExponents/{fidelity.json,axioms.out,receipt.json}` — Kernel-bound build receipt, axiom transcript, and automated statement-fidelity assessment artifacts. (Note: in `SmallDivisorRealExponents/fidelity.json`, `is_main: true` flags all 9 comparator-checked declarations—the 8 main theorems C1–C8 plus the compared Iannucci–Larsson saliquot specialization C9—as required comparison targets rather than distinguishing original theorems from Proposition 9.)

To reproduce the build and axiom checks locally:

```bash
lake build SmallDivisorRealExponents Challenge Solution SmallDivisorRealExponents.Verify SmallDivisorRealExponents.Sanity
```

Mechanical proof verification is performed by the Lean 4 kernel; Palomar Comparator verification runs after submission.

## Prior Work

- **Own earlier integer-exponent result:** T. B. Hughes, *The Small-Divisor Subtraction Game: Sprague–Grundy Values as a Capped 2-Adic Valuation* (companion finding `small-divisor-subtraction-game-g-n-min-v-2-n-flo`, AI-assisted preprint and Lean 4 formalization; not yet refereed by a human mathematician). Treats integer exponents $r \ge 2$ at $\theta = 1$.
- **Uncapped divisor subtraction (saliquot):** D. E. Iannucci and U. Larsson, *Game values of arithmetic functions*, arXiv:2101.07608v3 (2021); in *Combinatorial Game Theory*, De Gruyter (2022), 245–280, doi:10.1515/9783110755411-014 (arXiv:2101.07608v3 read; book chapter unread). Proves $\mathrm{SG}(n) = v_2(n) + 1$ for uncapped divisor subtraction.
- **Related arithmetic-function games:** P. Ellis, J. Shi, T. A. Thanatipanonda, and A. Tu, *Two Games on Arithmetic Functions: SALIQUANT and NONTOTIENT*, *Discrete Math. Lett.* 12 (2023), 209–216, arXiv:2309.01231v1, doi:10.47443/dml.2023.154 (studies SALIQUANT, subtracting a non-divisor of $n$, and NONTOTIENT, subtracting $\varphi(n)$ from $n$; abstract read); OEIS Foundation, *Nim-value of the SALIQUANT game at 2n*, OEIS A365533 (`https://oeis.org/A365533`, entry read; applies to SALIQUANT only).
- **Interval-restricted subtract-a-divisor:** A. Meyerowitz, *Sprague-Grundy Functions for Certain Infinite Acyclic Graphs*, Springer Proc. Math. Stat. 448 (2024), 393–402, doi:10.1007/978-3-031-52969-6_33 (open NSF preprint copy read; Springer page unread).
- **Multi-heap divisor games:** R. Nohagi, *Sprague-Grundy Value for Common Divisor Nim*, arXiv:2312.05466v1 (2023, abstract read); T. Morisawa, *Odd case of 2-pile divisor Nim*, *Int. J. Game Theory* 54 (2025), 21, doi:10.1007/s00182-025-00948-0 (full text read); S. Tyagi, *Removing m from m-pile Divisor Nim*, arXiv:2610.06925v1 (2026, full text read).
- **General combinatorial game theory background:** R. Sprague, *Über mathematische Kampfspiele*, *Tôhoku Math. J.* 41 (1936), 438–444 (Zbl 0013.29004 review only); A. N. Siegel, *Combinatorial Game Theory*, AMS Graduate Studies in Mathematics 146 (2013), doi:10.1090/gsm/146 (Zbl 1288.91003 review only).

Novelty claims are bounded by the prior-work searches reported in the companion archive materials.

## License

Apache-2.0 (`LICENSE`).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
