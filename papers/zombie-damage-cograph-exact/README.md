# Zombie Damage Number of Cographs (arXiv:2607.16382, Conjecture 20)

- [Manuscript (`paper.tex`)](paper.tex)
- [Detailed Proof (`PROOF.md`)](PROOF.md)
- Exact verification: [`scripts/zombie_damage_cograph_exact/verify.py`](../../scripts/zombie_damage_cograph_exact/verify.py) (`1,393` exact checks, zero floats) and [`test_verify.py`](../../scripts/zombie_damage_cograph_exact/test_verify.py) (`7` tests)
- Lean 4 module: [`SolvedConjectures/ZombieDamageCograph.lean`](../../SolvedConjectures/ZombieDamageCograph.lean)

## Main Statements

Let $G$ be a finite simple connected cograph ($P_4$-free graph) with no universal vertex, and let $H_1, \dots, H_t$ ($t \ge 2$) be its co-components (subgraphs induced by the connected components of $\overline{G}$), ordered so that $q(H_{(1)}) \le q(H_{(2)}) \le \cdots \le q(H_{(t)})$, where $q(H) := n(H) - 1 - \Delta(H)$.

1. **Theorem 1 (Conjecture 20 of Davila, `arXiv:2607.16382`):** For every finite simple connected universal-free cograph $G$,
   $$\operatorname{zdmg}(G) = q(H_{(1)}) + q(H_{(2)}).$$
2. **Pre-Damaged Mutual Induction (Theorems A and B):** In the pre-damaged zombie damage game $(G, D)$ with initial damaged vertex set $D \subseteq V(G)$, the survivor can always force total damage $\ge q(H_{(1)}) + q(H_{(2)})$ (Theorem A); moreover, whenever $|D| < q(H_{(1)})$, the survivor can start at an undamaged vertex $s_0 \notin N_G[z_0] \cup D$ and force total damage $\ge 2\, q(H_{(1)}) - |D|$ (Theorem B).

## Lean 4 Declaration Map

All 42 public `theorem`/`lemma` declarations in [`SolvedConjectures/ZombieDamageCograph.lean`](../../SolvedConjectures/ZombieDamageCograph.lean) are audited in [`AuditAxioms.lean`](../../AuditAxioms.lean) and depend solely on `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero `native_decide`.

| Paper Statement (`PROOF.md` / `paper.tex`) | Lean 4 Declaration(s) | Scope |
| :--- | :--- | :--- |
| Seinsche's theorem & **Lemma 1** (Co-components & geodesics) | `cograph_compl_not_connected`, `lemma1_not_compl_connected`, `lemma1_two_le_coComp`, `lemma1_coComp_disconnected`, `lemma1_coComp_card_ge_two`, `lemma1_coComp_universalFree`, `lemma1_coComp_q_ge_one`, `lemma1_dist_eq_one_iff`, `lemma1_dist_eq_two`, `lemma1_legalZMove_of_not_adj` | All finite connected universal-free cographs |
| **Lemma 2** (Upper bound $\operatorname{zdmg}(G) \le q_1 + q_2$) | `zdmg_le_q1_add_q2` | Alternating strategy `x₁ ↔ x₂` |
| **Lemma 3 & Lemma 4** (Component degree & subgame) | `lemma3_universal`, `lemma3_universalFree`, `lemma4_subgame`, `subgame_transfer` | Connected components of `H_k` |
| **Theorems A & B** (Mutual strong induction) | `theoremA_and_B` | All `n(G)`, arbitrary pre-damaged `D` |
| **Main Theorem** (Conjecture 20 equality) | `cograph_zdmg_eq` | All finite connected universal-free cographs |

## Related Literature

- **Primary source:** Randy Davila, *The Zombie Damage Number of a Graph*, [`arXiv:2607.16382`](https://arxiv.org/abs/2607.16382) (July 2026), Definition 1, Proposition 9 (establishing the upper bound $\operatorname{zdmg}(G) \le q(H_{(1)}) + q(H_{(2)})$), Theorem 10 (complete multipartite graphs), and Conjecture 20.
