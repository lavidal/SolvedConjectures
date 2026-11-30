# Equality of Cop and Zombie Damage Numbers and Sharp Connected-Domination Bounds on Chordal Graphs (`arXiv:2607.16382` Conjecture 21 & Problem 25)

**Problem:** Conjecture 21 (`conj:chordal`) and Problem 25 (`prob:equality`, chordal case) of Randy Davila, *The Zombie Damage Number of a Graph*, [`arXiv:2607.16382v1`](https://arxiv.org/abs/2607.16382) (2026).

**Status:** Complete resolution (**Equality Proved** / **$\lfloor \gamma_c(G)/2 \rfloor$ Bound Disproved** / **Sharp $\gamma_c(G) - 1$ Bound Proved**).

- **Theorem 1 (Equality for All Chordal Graphs):** For every finite simple connected chordal graph $G$,
  $$\operatorname{dmg}(G) = \operatorname{zdmg}(G).$$
- **Theorem 2 (Sharp Connected-Domination Upper Bound):** For every finite simple connected chordal graph $G$,
  $$\operatorname{dmg}(G) = \operatorname{zdmg}(G) \le \gamma_c(G) - 1.$$
- **Theorem 3 (Disproof of Conjecture 21's $\lfloor \gamma_c(G)/2 \rfloor$ Bound):** The conjectured upper bound $\operatorname{zdmg}(G) \le \lfloor \gamma_c(G)/2 \rfloor$ is **false** for connected chordal graphs. There exists a 12-vertex connected chordal graph $G_3$ with $\gamma_c(G_3) = 3$ and $\operatorname{dmg}(G_3) = \operatorname{zdmg}(G_3) = 2 > 1$, and more generally an infinite family $\{G_t\}_{t \ge 3}$ of finite simple connected chordal graphs with
  $$\gamma_c(G_t) = t \qquad \text{and} \qquad \operatorname{dmg}(G_t) = \operatorname{zdmg}(G_t) = t - 1.$$
  Thus $\operatorname{zdmg}(G_t) - \lfloor \gamma_c(G_t)/2 \rfloor = \lceil t/2 \rceil - 1 \to \infty$, $\operatorname{zdmg}(G_t)/\gamma_c(G_t) \to 1$, and Theorem 2 is sharp for every connected domination number $\gamma_c(G) \ge 1$.

## Files

- [`paper.tex`](paper.tex) — Self-contained AMS LaTeX manuscript with full proofs of Theorems 1–3, Lemmas 1–6, and Propositions 1–3.
- [`PROOF.md`](PROOF.md) — Line-by-line mathematical exposition matching the computational checks.
- [`../../scripts/zombie_damage_chordal_bound/verify.py`](../../scripts/zombie_damage_chordal_bound/verify.py) — Exact deterministic integer/bitmask verifier (14,003 exact verification units: $P_n, C_n, K_{a,b}$ minimax checks, $G_3/G_4/G_5$ counterexamples, exhaustive check of all 13,879 connected chordal graphs on $n \le 9$ vertices, 100 larger chordal stress tests for $n = 10..20$, and non-chordal negative controls).
- [`../../scripts/zombie_damage_chordal_bound/test_verify.py`](../../scripts/zombie_damage_chordal_bound/test_verify.py) — Automated regression suite (`pytest`, 5 tests).
- [`../../SolvedConjectures/ZombieDamageChordal.lean`](../../SolvedConjectures/ZombieDamageChordal.lean) — Complete unconditional Lean 4 formalization of Theorems 1–3 and Lemmas 1–6 (58 audited declarations).

## Lean 4 Declaration Map

All 58 public `theorem`/`lemma` declarations in [`SolvedConjectures/ZombieDamageChordal.lean`](../../SolvedConjectures/ZombieDamageChordal.lean) are audited in [`AuditAxioms.lean`](../../AuditAxioms.lean) and depend solely on `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero `native_decide`.

| Paper Statement (`PROOF.md` / `paper.tex`) | Lean 4 Declaration(s) | Scope |
| :--- | :--- | :--- |
| Universal cop-zombie bound ($\operatorname{dmg}(G) \le \operatorname{zdmg}(G)$) | `dmg_le_zdmg` | All finite connected graphs |
| **Lemmas 1–5** (Chordal metric & restoration lemmas) | `chordal_ball_convex`, `chordal_triangle_corner₁`, `chordal_triangle_corner₂`, `pursuer_geodesic_step`, `no_zombie_dist_increase`, `no_zombie_dist_increase_conseq`, `one_step_restoration` | All finite connected chordal graphs |
| **Theorem 1** (Equality $\operatorname{dmg}(G) = \operatorname{zdmg}(G)$) | `chordal_dmg_eq_zdmg` | All finite connected chordal graphs |
| **Lemma 6 & Theorem 2** ($\operatorname{dmg}(G) = \operatorname{zdmg}(G) \le \gamma_c(G) - 1$) | `chordal_cds_separation`, `dmg_le_cds_card_sub_one`, `chordal_dmg_le_gamma_c_sub_one`, `chordal_zdmg_le_gamma_c_sub_one` | All finite connected chordal graphs |
| **Theorem 3** ($G_3$ disproof, $G_t$ family, sharpness) | `gtVert_card_three`, `Gt_connected`, `Gt_chordal`, `Gt_gamma_c`, `Gt_dmg_ge`, `chordal_family_Gt`, `disproof_conj21_G3`, `sharpness_all_t` | All $t \ge 3$ and sharpness for all $t \ge 1$ |

## Verification

```sh
python -B scripts/zombie_damage_chordal_bound/verify.py
PYTHONDONTWRITEBYTECODE=1 pytest -p no:cacheprovider scripts/zombie_damage_chordal_bound/test_verify.py -v
```
