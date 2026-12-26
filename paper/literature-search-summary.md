# Literature Search Summary

This document summarizes the documented prior-work searches conducted for the capped divisor subtraction game family $\Gamma(r,\theta)$ (real $r > 1$, $\theta > 0$) and its strict-cutoff variant $d^r < n$.

## Documented Channels Searched

- **arXiv** (8 API queries covering `"subtraction game" AND divisor`, `saliquot OR aliquot AND "Sprague-Grundy"`, `"Sprague-Grundy" AND divisors`, `ti:"arithmetic functions" AND game`, `"largest divisor" AND game AND Grundy`, `au:Kupin AND game`, `"Sprague-Grundy" AND "2-adic"`, and `"divisor nim" OR "divisor game"`): returned the uncapped single-heap game *saliquot* (Iannucci and Larsson, `arXiv:2101.07608v3`), the complementary non-divisor and totient games *SALIQUANT* and *NONTOTIENT* (Ellis, Shi, Thanatipanonda, and Tu, `arXiv:2309.01231v1`), and multi-heap divisor games (Nohagi, `arXiv:2312.05466v1`; Tyagi, `arXiv:2610.06925v1`), plus unrelated ring-theory and subtraction-division papers. No single-heap divisor subtraction game with a real power cutoff $\theta d^r \le n$ or $d^r < n$ appeared.
- **Google Scholar** (3 queries covering `"subtraction game" divisor "Sprague-Grundy" "d^2"`, `divisor game "square root" Sprague-Grundy "2-adic"`, and Kupin's Rutgers dissertation): returned unrelated finite subtraction, vector subtraction, and subtraction-division results; no single-heap power-capped divisor subtraction game appeared.
- **CORE** (2 queries covering `abstract:(subtraction AND game AND divisor)` and `abstract:(Sprague-Grundy AND divisors AND game)`): returned Iannucci and Larsson (`arXiv:2101.07608`) and no capped-divisor subtraction game.
- **OEIS** (3 sequence queries for inclusive $r = 2$ on $n \ge 1$ `1,0,1,2,0,1,0,2,0,1,0,2,0,1,0,3,0,1,0,2`, inclusive $r = 3/2$ on $n \ge 1$ `1,0,1,2,0,3,0,1,0,2,0,3,0,1,0,2,0,1,0,3`, and inclusive $r = 2$ on $n \ge 0$ `0,1,0,1,2,0,1,0,2,0,1,0,2,0,1,0,3`): all three returned 0 hits. Separate entry verification confirmed that OEIS `A365533` tabulates *SALIQUANT* on $2n$ rather than a capped divisor game.
- **Hexagon** (2 queries on divisor subtraction games and 2-adic valuation cutoffs): returned 0 hits.
- **Forward citers (OpenAlex & Semantic Scholar)**: 6 OpenAlex queries (title lookups and forward citers of Iannucci and Larsson returning Ellis et al. 2023 and Morisawa 2025/2026, and Meyerowitz 2024 returning 0 citers) and 1 successful Semantic Scholar forward-citer query for `arXiv:2101.07608` (Ellis et al. 2023; Semantic Scholar forward-citer queries for Meyerowitz hit HTTP 429 rate limits and were covered via OpenAlex). None introduced a single-heap power-capped divisor subtraction game.
- **zbMATH and open-repository lookups**: verified zbMATH review entries for Iannucci and Larsson (`Zbl 1490.91038`, `Zbl 1500.91034`), Ellis et al. (`Zbl 1549.91035`), Sprague (`Zbl 0013.29004`), and Siegel (`Zbl 1288.91003`), and retrieved Meyerowitz (`doi:10.1007/978-3-031-52969-6_33`, uncapped proper-divisor subtraction SAD restricted to intervals of heap sizes) via the NSF Public Access Repository.

## Reading Depths of Cited Sources

- **Full text read:** Iannucci and Larsson (`arXiv:2101.07608v3`), Meyerowitz (open NSF Public Access Repository copy of `doi:10.1007/978-3-031-52969-6_33`), Morisawa (`doi:10.1007/s00182-025-00948-0`), Tyagi (`arXiv:2610.06925v1`), and the companion integer-exponent AI-assisted preprint (`small-divisor-subtraction-game-g-n-min-v-2-n-flo`).
- **Abstract / OEIS entry read:** Ellis et al. (`arXiv:2309.01231v1`, plus zbMATH review `Zbl 1549.91035`), Nohagi (`arXiv:2312.05466v1`), OEIS `A365533`.
- **zbMATH / JFM review only (general background):** Sprague (1936, `Zbl 0013.29004`), Siegel (2013, `Zbl 1288.91003`).

## Scope Limitations

Books in print, paywalled full texts not indexed in open repositories (including publisher-hosted Springer copies), MathSciNet, and Semantic Scholar forward citers of Meyerowitz (rate-limited at query time, covered instead via OpenAlex) were not reached. Novelty claims in the manuscript are explicitly bounded to the documented channels listed above.
