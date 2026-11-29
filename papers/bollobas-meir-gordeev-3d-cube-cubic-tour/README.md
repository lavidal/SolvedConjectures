# Certified Upper Bound $C < 61.92$ and Structural Results for 3D Unit-Cube Cubic TSP (`arXiv:2611.03403` Sec. 4)

**Problem:** Section 4 (*Question of Alexey Gordeev*) of Yana Teplitskaya (ed.), *Open problems from the Length Optimization event at MDS 2026*, [`arXiv:2611.03403`](https://arxiv.org/abs/2611.03403) (2026): determine the minimal constant $C$ such that every finite $X \subset [0, 1]^3$ ($|X| \ge 2$) admits a Hamiltonian cycle $H$ with $\sum_{e \in H} |e|^3 \le C$, and in particular whether $C = 2^{7/2} = 8\sqrt{2} \approx 11.31371$.

**Status:** **Partial Result (`Certified Upper Bound Improvement & Exact Structural Obstructions`; exact $C = 2^{7/2}$ remains open).**

- **Theorem 1 (Improved General Upper Bound):** For every finite point set $X \subset [0, 1]^3$ ($|X| \ge 2$), there exists a Hamiltonian cycle $H$ on $X$ with
  $$S_3(H) = \sum_{e \in H} |e|^3 \le \frac{2321939220567163}{37500000000000} \approx 61.918379 < 62,$$
  improving Gordeev's March 2026 upper bound $36\sqrt{6} \approx 88.18163$ (`arXiv:2603.22010`) by **$29.8\%$**. Certified via weighted $3$-fold full-ball packing ($\alpha = 1/\sqrt{8}$), coordinate-wise monotonicity for unconditional convex weights, an analytic small-radius bound via Machin's $\pi$ lower bracket, and exact integer/rational branch-and-bound over `14,953` boxes.
- **Exact Small-$n$, Cube-Vertex, and Multiplicity Results:** Proves $S_3(H) \le 6\sqrt{3} < 8\sqrt{2}$ for $n \in \{2, 3\}$; exhaustively verifies all $\binom{8}{k}$ subsets of $\{0, 1\}^3$ ($k = 3 \dots 8$); and verifies an explicit $6$-point integer witness in $\mathbb{R}^3$ whose unique $S_2$-minimal tour has $5$ obtuse edges from the origin, proving $M \ge 5$ at $\alpha = 1/2$.

## Files

- [`paper.tex`](paper.tex) — Self-contained AMS LaTeX manuscript.
- [`PROOF.md`](PROOF.md) — Complete line-by-line mathematical exposition.
- [`../../scripts/bollobas_meir_gordeev_3d_cube_cubic_tour/verify.py`](../../scripts/bollobas_meir_gordeev_3d_cube_cubic_tour/verify.py) — Exact rational/integer verifier (`int` / `fractions.Fraction` / `math.isqrt`, zero floats in certification).
- [`../../scripts/bollobas_meir_gordeev_3d_cube_cubic_tour/test_verify.py`](../../scripts/bollobas_meir_gordeev_3d_cube_cubic_tour/test_verify.py) — Automated regression suite (`pytest`, 7 tests).

## Verification

```sh
python -B scripts/bollobas_meir_gordeev_3d_cube_cubic_tour/verify.py
PYTHONDONTWRITEBYTECODE=1 pytest -p no:cacheprovider scripts/bollobas_meir_gordeev_3d_cube_cubic_tour/test_verify.py -v
```
