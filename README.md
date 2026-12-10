# Toughness $n^{2/9+o(1)}$ Implies Hamilton-Connectedness

Companion repository for the manuscript *Toughness $n^{2/9+o(1)}$ implies Hamilton-connectedness* ([`paper/main.pdf`](paper/main.pdf)) by David Torcivia (developed with AI research and writing assistance from Gemini, Codex, and Claude).

## Main Results

- **Hamilton-connectedness at $n^{2/9+o(1)}$ toughness (Theorem 1.1 & Corollary 1.2):** For all sufficiently large $n$, every $n$-vertex graph $G$ (with no forbidden subgraphs or degree assumptions) satisfying
  $$\tau(G) \ge 1 + n^{2/9}(\ln n)^{18}$$
  is Hamilton-connected; for all sufficiently large $n$ and every $0 \le j \le n - 3$, adding $j/2$ to this threshold ensures $j$-Hamilton-connectedness.
- **Lifted-core bootstrap cascade and sharp $\widetilde{\Theta}(n/t^2)$ local barrier (Theorem 2.7, Lemma 3.2, Proposition 3.3):** A vertex-weighted robust-diameter decomposition, Mader-style dense core extraction, lifted-union robustness, and two-phase greedy cascade bound the set of vertices lacking polylogarithmic simple absorbers by $O((n/t^2)\,\mathrm{polylog}(n))$. An explicit exact-toughness comb path-of-cliques construction achieves $\tau(G) = u$, $\kappa(G) = 2u$, and an independent set of size $\ge n/(16 u^2 d_{\mathrm{gap}})$ whose vertices admit no simple or multi-path absorber of support size $\le d_{\mathrm{gap}}$.
- **Hierarchical hybrid passes and decoupled linked routing (Lemmas 4.2, 4.3, Proposition 4.4, Lemma 5.3):** $O(\log\log n)$ rounds of strong-diameter exponential-shift clustering and reverse-absorption hybrid switches contract the exceptional set along $\alpha_j = 3 - 2^{-j}$ to $O((n/t^3)\,\mathrm{polylog}(n))$, leaving $q_k = O((n/t^{7/2})\,\mathrm{polylog}(n))$ sampled bad roots routed simultaneously inside a pre-absorbed reservoir via $(10 q_k)$-connected cut decomposition and Thomas–Wollan's linkage theorem.

## External Dependencies

Theorem 1.1 uses Theorem 1.2 of the preprint by Christoph, Hunter, and Sudakov (`arXiv:2609.30165`, September 2026) on independent vertex sampling in tough graphs and Corollary 1.3 of Thomas and Wollan (2005) on graph linkages as its main external inputs, together with standard concentration inequalities (Chernoff and Markov), a self-contained vertex-cut exponential-shift clustering lemma in the spirit of Miller, Peng, and Xu (2013), and four classical combinatorial theorems: Hall (1935), Gallai (1961), Menger (1927), and Haxell (1995).

## Lean 4 Formalization

Toolchain: `leanprover/lean4:v4.33.1` with Mathlib `v4.33.1` (verified at commit `af57e5e`). All nine modules are imported from [`SubSqrtToughness.lean`](SubSqrtToughness.lean) (**18,085 lines** total), compile cleanly under `lake build SubSqrtToughness` with zero warnings and zero escape hatches (`sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, `partial`, `maxHeartbeats`, `set_option`, `opaque`, `csimp`), and every headline theorem depends solely on `[propext, Classical.choice, Quot.sound]`, with Hall's theorem drawn from Mathlib and `HaxellBoundedRankHyp`, `GallaiAPathHyp`, `MengerTwoDisjointHyp`, `ThomasWollanLinkedHyp`, and `MpxLddHyp` supplied as explicit `Prop`-valued hypotheses:

| Module | Lines | Formalized Deterministic Components |
|---|---:|---|
| [`SubSqrtToughness/Defs.lean`](SubSqrtToughness/Defs.lean) | 1,217 | Toughness, robust diameter, simple & multi-path absorbers, order-guarded Hamilton-connectedness, Lemma 2.3 (`cut_card_ge`, `kConnected_of_noncomplete`, `min_degree_ge`, `indep_extNeighbors_ge`, `indepNum_le`, `of_deleteVerts_le`), polylog scales, and explicit `Prop` interfaces |
| [`SubSqrtToughness/CoreDecomp.lean`](SubSqrtToughness/CoreDecomp.lean) | 2,626 | Lemma 2.4 (`exists_weighted_robust_decomp`) and Lemma 2.5 (`exists_dense_robust_core`, `exists_dense_robust_core_edgeFinset`) |
| [`SubSqrtToughness/ReflectionCore.lean`](SubSqrtToughness/ReflectionCore.lean) | 2,711 | Lemma 2.6 (`reflectionSwitch_paths`, `exists_local_absorber_external`), eq. (1) (`s0_Dlift_lt_sDoubleStar`), Theorem 2.7 (`exists_lifted_core_absorber`), and Lemma 3.1 (`card_le_six_mul_alpha_of_no_small_absorber`) |
| [`SubSqrtToughness/BootstrapCascade.lean`](SubSqrtToughness/BootstrapCascade.lean) | 1,109 | Lemma 3.2 (`exists_bootstrap_cascade`: complete-host cyclic pairs, Phase 1 full-failure forwarding, and Phase 2 retirement with hereditary independence) |
| [`SubSqrtToughness/CombSharpness.lean`](SubSqrtToughness/CombSharpness.lean) | 1,201 | Proposition 3.3 (`combPathOfCliques_sharp`: exact-order `Fin n` graph with $\tau(G) = u$, $\kappa(G) = 2u$, and multi-path/simple absorber lower bound $\lvert S \rvert \ge d_{\mathrm{gap}} + 1$) |
| [`SubSqrtToughness/HybridSwitch.lean`](SubSqrtToughness/HybridSwitch.lean) | 2,521 | Lemma 4.2 (`exists_hybrid_multipath_switch`: $4h+2$ ear cycle, $h=1$ direct and $h \ge 2$ reflection-switch lifting, reverse absorption) |
| [`SubSqrtToughness/HybridPass.lean`](SubSqrtToughness/HybridPass.lean) | 1,969 | Lemma 4.3 (`exists_hybrid_pass`: single-pool persistent-routing greedy hybrid pass modulo `MpxLddHyp`, exact bound (4)) |
| [`SubSqrtToughness/FixedPoint.lean`](SubSqrtToughness/FixedPoint.lean) | 477 | Proposition 4.4 (`hierarchical_fixed_point_contraction`, `hierarchical_fixed_point_contraction_finset`: contraction to $e M_* n / t^3$) |
| [`SubSqrtToughness/ClosureAndAssembly.lean`](SubSqrtToughness/ClosureAndAssembly.lean) | 4,245 | Lemma 5.1 (`exact_gallai_halving_of_one_tough`), Lemma 5.2 (`hamiltonPath_of_disjoint_multiPathAbsorbers`), Lemma 5.3 (`exists_linked_multipath_absorbers`), Haxell packings & S6–S9 finite margin checks (`pack_multiPath_by_haxell`, `haxell_margin_good_of_paper_bounds`, `haxell_margin_bad_of_paper_bounds`, `SamplingWitness.ofPaperMargins`), Theorem 1.1 deterministic assembly (`theorem_1_1_of_sampling_oracle` at `twoNinthsThreshold`), and Corollary 1.2 (`jHamiltonConnected_of_tough_threshold`, `corollary_1_2_of_theorem_1_1`) |
| [`SubSqrtToughness.lean`](SubSqrtToughness.lean) | 9 | Root module (**18,085 lines** total) |

**Scope note:** `Defs` through `FixedPoint` certify the deterministic theorems of Sections 2–4 as standalone modules, while `ClosureAndAssembly` independently certifies Section 5 and the deterministic assembly of Theorem 1.1 and Corollary 1.2 at $1 + n^{2/9}(\ln n)^{18}$ modulo the `SamplingWitness` interface. The probabilistic components—exponential-shift LDD (Lemma 4.1), the three-stage sampling and hierarchical composition inside Lemma 5.4 (invoking Christoph–Hunter–Sudakov Theorem 1.2 and Chernoff/Markov concentration), and the asymptotic parameter specializations to $n \ge n_{\mathrm{main}}$—remain paper-only in [`paper/main.pdf`](paper/main.pdf).

## Building

```bash
tectonic paper/main.tex
lake build SubSqrtToughness
```
