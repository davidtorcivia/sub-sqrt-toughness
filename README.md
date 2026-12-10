# A Sub-Square-Root Toughness Threshold for Hamilton-Connectedness

Companion repository for the manuscript *A sub-square-root toughness threshold for Hamilton-connectedness* by David Torcivia (developed with AI research and writing assistance from Gemini, Codex, and Claude).

## Main Results

- **Hamilton-connectedness below $\sqrt{n}$ (Theorem 1.1 & Corollary 1.2):** For all sufficiently large $n$, every $n$-vertex graph $G$ (with no forbidden subgraphs or degree assumptions) satisfying
  $$\tau(G) \ge 1 + n^{4/11}(\ln n)^2$$
  is Hamilton-connected; for all sufficiently large $n$ and every $0 \le j \le n - 3$, adding $j/2$ to this threshold ensures $j$-Hamilton-connectedness.
- **Linear-in-$(n/t^2)$ multi-path absorbers (Theorem 1.3 & Proposition 1.4):** For fixed constants $c_1, c_2 > 0$, sufficiently large $n$, and every $t \ge n^{1/3}(\ln n)^2$, any $c_1 t$-tough graph $K$ on at most $n$ vertices with forbidden set $|W| \le (c_1 c_2 / 1000) t^2$ and external root $w$ retaining at least $c_2 t$ neighbors in $V(K) \setminus W$ admits a multi-path absorber supported in $V(K) \setminus W$ of size $O(1 + (n/t^2)(\ln n)^3(\ln\ln n)^2)$. This matches up to polylogarithmic factors an explicit exact-toughness path-of-cliques family with $\tau(G) = u$, $\kappa(G) = 2u < \alpha(G)$, hereditary Erdős–Hajnal exponent $1/4$, and minimum simple and multi-path absorber support size $\Theta(n/u^2)$.

## External Dependencies

Theorem 1.1 uses Theorem 1.2 of the preprint by Christoph, Hunter, and Sudakov (`arXiv:2609.30165`, 2026) on independent vertex sampling in tough graphs as its sole modern input, together with standard concentration inequalities (Chernoff and Markov) and four classical combinatorial theorems: Hall (1935), Gallai (1961), Menger (1927), and Haxell (1995).

## Lean 4 Formalization

Toolchain: `leanprover/lean4:v4.33.1` with Mathlib `v4.33.1`. All six modules are imported from [`SubSqrtToughness.lean`](SubSqrtToughness.lean) (11,543 lines total), compile cleanly under `lake build SubSqrtToughness` with zero warnings and zero escape hatches, and every headline theorem depends solely on `[propext, Classical.choice, Quot.sound]` (with `HaxellBoundedRankHyp`, `GallaiAPathHyp`, and `MengerTwoDisjointHyp` passed as explicit `Prop`-valued hypotheses and Hall's theorem drawn from Mathlib):

| Module | Lines | Formalized Deterministic Components |
|---|---:|---|
| [`SubSqrtToughness/Defs.lean`](SubSqrtToughness/Defs.lean) | 1,072 | Toughness, robust diameter, simple absorbers, Lemma 2.3, Hamilton-connectedness predicates, classical `Prop` interfaces |
| [`SubSqrtToughness/Decomposition.lean`](SubSqrtToughness/Decomposition.lean) | 1,821 | Lemma 2.4(1) potential robust-diameter decomposition (exact coeff. 12) and Lemma 2.4(2) one-shot ball-carving (exact coeff. 6) |
| [`SubSqrtToughness/ReflectionSwitch.lean`](SubSqrtToughness/ReflectionSwitch.lean) | 2,136 | Lemma 2.5 local $\mathbb{Z}/(2k)$ reflection switch and ported Hall-cloning rooted absorber helper |
| [`SubSqrtToughness/ClosureAndGallai.lean`](SubSqrtToughness/ClosureAndGallai.lean) | 2,279 | `MultiPathAbsorber`, Lemma 4.1 exact Gallai halving, Lemma 4.2 deterministic multi-path closure, Corollary 1.2 deletion wrapper |
| [`SubSqrtToughness/MultiPathCascade.lean`](SubSqrtToughness/MultiPathCascade.lean) | 2,733 | Lemma 2.6 peeling (exact $D_* \ge 36\ell\lambda$), finite-budget Theorem 1.3 (`linear_multiPath_rooted_absorber`), Lemma 3.1 cascade, Haxell packings, and `hamiltonConnected_of_twoStageCertificate` / `jHamiltonConnected_of_twoStageCertificate` |
| [`SubSqrtToughness/PathOfCliques.lean`](SubSqrtToughness/PathOfCliques.lean) | 1,496 | Proposition 1.4 exact-order-$n$ family (`proposition_1_4_exact_order`), exact toughness $u$, $\kappa = 2u < \alpha$, Erdős–Hajnal $1/4$, and simple-absorber upper/lower bounds |

The probabilistic two-stage sampling claim (Claim 1 of Theorem 1.1), asymptotic parameter specializations, and the multi-path extension of the Proposition 1.4(2) lower bound are proved in the manuscript (`paper/main.pdf`).

## Building

```bash
tectonic paper/main.tex
lake build SubSqrtToughness
```
