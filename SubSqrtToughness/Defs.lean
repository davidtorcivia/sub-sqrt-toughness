import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Core Definitions and Toughness Preliminaries for `SubSqrtToughness`

Foundation module for the Lean 4 formalization of the `1 + n^{2/9} (ln n)^{18}` toughness threshold
for Hamilton-connectedness in general graphs.

## Contents
1. Basic graph definitions and invariants: `numComponents`, `deleteVerts`, `IsTough`,
   `IsIndepSet`, `indepNum`, `extNeighbors`, `IsHamiltonPath`, `IsHamiltonConnected`,
   `IsJHamiltonConnected`, `IsKConnected`, `IsKLinked`.
2. Structural definitions and scale parameters: `IsRobust`, `IsBipartite`, `IsNearBipartite`,
   `Absorber`, `IsAbsorberSupport`, `AbsorberPathPair`, `MultiPathAbsorber`, and the shared
   polylogarithmic scale functions (`s0`, `Dprime`, `Daux`, `sStarPrime`, `Dlift`, `sDoubleStar`,
   `shyb`, `srest`, `sroute`).
3. Explicit `Prop`-valued external combinatorial interfaces: `HaxellBoundedRankHyp`,
   `GallaiAPathHyp`, `MengerTwoDisjointHyp`, `ThomasWollanLinkedHyp`, `MpxLddHyp`.
4. Basic toughness, completeness, bipartiteness, and absorber lemmas (Lemma 2.3).
-/

namespace SubSqrtToughness

open SimpleGraph Finset

universe u

/-! ## 1. Basic Graph Definitions and Invariants -/

section BasicDefs

/-- Number of connected components of a simple graph. For finite graphs this equals
`Fintype.card G.ConnectedComponent` without requiring any decidability instances. -/
noncomputable def numComponents {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card G.ConnectedComponent

/-- The induced subgraph of `G` obtained by deleting a finite vertex set `S`. -/
abbrev deleteVerts {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    SimpleGraph {v : V // v ∉ S} :=
  G.induce {v : V | v ∉ S}

/-- Chvátal's toughness: `G` is `t`-tough if every vertex set `S` whose deletion leaves at least
`2` connected components satisfies `t * c(G - S) ≤ |S|`. (Complete graphs are vacuously `t`-tough.) -/
def IsTough {V : Type*} (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∀ S : Finset V, 2 ≤ numComponents (deleteVerts G S) →
    t * (numComponents (deleteVerts G S) : ℝ) ≤ (S.card : ℝ)

/-- An independent set in `G`: a finite set of pairwise nonadjacent vertices. -/
abbrev IsIndepSet {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  G.IsIndepSet (I : Set V)

/-- Independence number `α(G)`: the maximum cardinality of an independent set in `G`. -/
noncomputable abbrev indepNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  G.indepNum

/-- External neighborhood `N_G(X) \ X` of a vertex set `X`. -/
noncomputable def extNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun v => v ∉ X ∧ ∃ x ∈ X, G.Adj x v)

/-- A Hamiltonian `u`-`v` path in `G`: a simple walk from `u` to `v` visiting every vertex of `G`. -/
def IsHamiltonPath {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ ∀ x : V, x ∈ p.support

/-- `G` is Hamilton-connected if `|V(G)| ≥ 3` and every pair of distinct vertices is joined by a
Hamiltonian path. -/
def IsHamiltonConnected {V : Type*} (G : SimpleGraph V) : Prop :=
  3 ≤ Nat.card V ∧ ∀ u v : V, u ≠ v → IsHamiltonPath G u v

/-- `G` is `j`-Hamilton-connected if `|V(G)| ≥ j + 3` and deleting at most `j` vertices always
leaves a Hamilton-connected graph. -/
def IsJHamiltonConnected {V : Type*} (G : SimpleGraph V) (j : ℕ) : Prop :=
  j + 3 ≤ Nat.card V ∧ ∀ S : Finset V, S.card ≤ j → IsHamiltonConnected (deleteVerts G S)

/-- Standard graph-theoretic `k`-connectivity: `|V(G)| ≥ k + 1` and deleting any set of strictly
fewer than `k` vertices leaves a connected graph. -/
def IsKConnected {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  k + 1 ≤ Nat.card V ∧ ∀ S : Finset V, S.card < k → (deleteVerts G S).Connected

/-- Standard `k`-linkedness: `|V(G)| ≥ 2k` and every sequence of `2k` pairwise distinct vertices
`s₁, …, s_k, t₁, …, t_k` can be joined by pairwise vertex-disjoint simple paths `P_i` from `s_i`
to `t_i`. -/
def IsKLinked {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  2 * k ≤ Nat.card V ∧
    ∀ (s t : Fin k → V),
      Function.Injective s → Function.Injective t →
      (∀ i j : Fin k, s i ≠ t j) →
      ∃ P : ∀ i : Fin k, G.Walk (s i) (t i),
        (∀ i : Fin k, (P i).IsPath) ∧
        Pairwise (fun i j => ∀ x : V, x ∈ (P i).support → x ∉ (P j).support)

end BasicDefs

/-! ## 2. Core Structural Definitions -/

section CoreStructures

/-- `G` has `(D, f)`-robust diameter if after deleting any set `F` of at most `f` vertices, every
pair of surviving vertices is joined by a simple path of length at most `D`. -/
def IsRobust {V : Type*} (G : SimpleGraph V) (D f : ℕ) : Prop :=
  ∀ F : Finset V, F.card ≤ f →
    ∀ u v : {x : V // x ∉ F}, ∃ p : (deleteVerts G F).Walk u v, p.IsPath ∧ p.length ≤ D

/-- `G` is bipartite if it admits a proper `2`-coloring into `Bool`. -/
def IsBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v

/-- `G` is `k`-near-bipartite if it becomes bipartite after deleting at most `k` vertices. -/
def IsNearBipartite {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ k ∧ IsBipartite (deleteVerts G S)

/-- An absorber for root `w` with support `S` in `G`: `w ∉ S`, and there exist distinct endpoints
`a, b ∈ S` joined by a simple path spanning `S` and by a simple path spanning `S ∪ {w}`. -/
def Absorber {V : Type*} (G : SimpleGraph V) (w : V) (S : Finset V) : Prop :=
  w ∉ S ∧
    ∃ a b : V, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧
      (∃ P : G.Walk a b, P.IsPath ∧ ∀ x : V, x ∈ P.support ↔ x ∈ S) ∧
      (∃ Pw : G.Walk a b, Pw.IsPath ∧ ∀ x : V, x ∈ Pw.support ↔ x = w ∨ x ∈ S)

/-- `S` is a simple absorber support for `w` of size at most `s`. -/
def IsAbsorberSupport {V : Type*} (G : SimpleGraph V) (w : V) (S : Finset V) (s : ℕ) : Prop :=
  S.card ≤ s ∧ Absorber G w S

/-- A single base/absorbing path pair in `G` with shared distinct endpoints `src ≠ dst`. -/
structure AbsorberPathPair {V : Type*} (G : SimpleGraph V) where
  src : V
  dst : V
  ne : src ≠ dst
  base : G.Walk src dst
  abs : G.Walk src dst
  base_isPath : base.IsPath
  abs_isPath : abs.IsPath

/-- A multi-path absorber for root `w` on support `S` in `G` (Definition 2.2(2)): `w ∉ S`, and
there exists a finite list of simple path pairs `((a_j, b_j), P_j^-, P_j^+)` (`a_j ≠ b_j`) whose
base paths are pairwise vertex-disjoint and partition `S`, and whose absorbing paths are pairwise
vertex-disjoint and partition `S ∪ {w}`. -/
def MultiPathAbsorber {V : Type*} (G : SimpleGraph V) (w : V) (S : Finset V) : Prop :=
  w ∉ S ∧
    ∃ parts : List (AbsorberPathPair G),
      parts.Pairwise (fun p q => ∀ x : V, x ∈ p.base.support → x ∉ q.base.support) ∧
      parts.Pairwise (fun p q => ∀ x : V, x ∈ p.abs.support → x ∉ q.abs.support) ∧
      (∀ x : V, x ∈ S ↔ ∃ p ∈ parts, x ∈ p.base.support) ∧
      (∀ x : V, x = w ∨ x ∈ S ↔ ∃ p ∈ parts, x ∈ p.abs.support)

/-- Quadratic local reflection-switch deletion and support budget `s₀(D₀) := 2 D₀² + 4 D₀ + 2`. -/
def s0 (D₀ : ℕ) : ℕ := 2 * D₀ ^ 2 + 4 * D₀ + 2

/-- Weighted robust-diameter scale `D' := ⌈2000 (ln n) (ln ln n)⌉` (Section 2.1). -/
noncomputable def Dprime (n : ℕ) : ℕ :=
  Nat.ceil (2000 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))

/-- Dense auxiliary-core diameter scale `D_aux := ⌈100 (ln n) (ln ln n)⌉` (Section 2.1). -/
noncomputable def Daux (n : ℕ) : ℕ :=
  Nat.ceil (100 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))

/-- Local absorber scale `s_*' := s₀(D')` (Section 2.3). -/
noncomputable def sStarPrime (n : ℕ) : ℕ := s0 (Dprime n)

/-- Lifted-union diameter scale `D_lift := (⌊D_aux / 2⌋ + 1)(D' + 2)` (Section 2.3). -/
noncomputable def Dlift (n : ℕ) : ℕ := (Daux n / 2 + 1) * (Dprime n + 2)

/-- Lifted absorber scale `s_{**} := D_aux² (D')²` (Section 2.3). -/
noncomputable def sDoubleStar (n : ℕ) : ℕ := Daux n ^ 2 * Dprime n ^ 2

/-- Hybrid switch robustness budget `s_hyb(d) := 4 d²` (Section 4.1). -/
def shyb (d : ℕ) : ℕ := 4 * d ^ 2

/-- Hybrid switch `V_rest`-projection size cap `s_rest(d) := d²` (Section 4.1). -/
def srest (d : ℕ) : ℕ := d ^ 2

/-- Hybrid switch routing-slice size cap `s_route(d, D₁) := d² (D₁ + 1)` (Section 4.1). -/
def sroute (d D₁ : ℕ) : ℕ := d ^ 2 * (D₁ + 1)

end CoreStructures

/-! ## 3. External Combinatorial Interfaces (`Prop`-valued) -/

section ExternalInterfaces

/-- **Haxell's Bounded-Rank Hypergraph Matching Theorem (1995), host-side transversal form:**
For a finite root set `R`, finite host set `H0`, rank bound `s`, and candidate support families
`E u` of subsets of `H0` of size at most `s`, if every nonempty `U ⊆ R` has host-side transversal
number strictly exceeding `(2 * s - 1) * (|U| - 1)`, then every root `u ∈ R` can be assigned a
support `f u ∈ E u` so that the chosen supports are pairwise disjoint.

This general formulation reduces directly to Haxell's (1995) theorem on disjoint sides with
nonempty edges of rank `1 ≤ |A| ≤ s`: overlapping `R ∩ H0` is separated by taking disjoint copies
`R ⊕ H0`; roots with `∅ ∈ E u` are assigned `∅` first while restricting the transversal bound to
the remaining roots; and for `s = 0` every `S ∈ E u` is `∅`, with `|U| = 1, W = ∅` giving
nonemptiness of each `E u`. -/
def HaxellBoundedRankHyp : Prop :=
  ∀ {V : Type u} (R H0 : Finset V) (s : ℕ) (E : V → Set (Finset V)),
    (∀ u ∈ R, ∀ S ∈ E u, S ⊆ H0 ∧ S.card ≤ s) →
    (∀ U : Finset V, U ⊆ R → U.Nonempty →
      ∀ W : Finset V, W ⊆ H0 → W.card ≤ (2 * s - 1) * (U.card - 1) →
        ∃ u ∈ U, ∃ S ∈ E u, Disjoint S W) →
    ∃ f : V → Finset V,
      (∀ u ∈ R, f u ∈ E u) ∧
      (∀ u ∈ R, ∀ v ∈ R, u ≠ v → Disjoint (f u) (f v))

/-- An `A`-path in `F`: a simple path joining two distinct terminals in `A` with no internal
vertices in `A`. -/
structure APath {V : Type*} (F : SimpleGraph V) (A : Finset V) where
  src : V
  dst : V
  src_mem : src ∈ A
  dst_mem : dst ∈ A
  ne : src ≠ dst
  walk : F.Walk src dst
  isPath : walk.IsPath
  internal_not_mem : ∀ x ∈ walk.support, x ∈ A → x = src ∨ x = dst

/-- Number of terminals from `A` lying in connected component `C` of `deleteVerts F Z`. -/
noncomputable def compTerminalCard {V : Type*} [Fintype V] (F : SimpleGraph V)
    (A Z : Finset V) (C : (deleteVerts F Z).ConnectedComponent) : ℕ := by
  classical
  letI : Fintype {x : V // x ∉ Z} := Fintype.ofFinite _
  exact (Finset.univ.filter (fun v : {x : V // x ∉ Z} =>
    v.1 ∈ A ∧ (deleteVerts F Z).connectedComponentMk v = C)).card

/-- Gallai's component-floor objective for a separator `Z` in `F` with terminal set `A`:
`|Z| + ∑_{C ∈ C(F - Z)} ⌊|A ∩ C| / 2⌋`. -/
noncomputable def gallaiObjective {V : Type*} [Fintype V] (F : SimpleGraph V)
    (A Z : Finset V) : ℕ := by
  letI : Fintype (deleteVerts F Z).ConnectedComponent := Fintype.ofFinite _
  exact Z.card + ∑ C : (deleteVerts F Z).ConnectedComponent, compTerminalCard F A Z C / 2

/-- **Gallai's `A`-Path Theorem (1961), exact component-floor min-max form:**
In any finite simple graph `F` with terminal set `A`, if `k ≤ gallaiObjective F A Z` for every
vertex set `Z`, then `F` contains `k` pairwise vertex-disjoint `A`-paths. -/
def GallaiAPathHyp : Prop :=
  ∀ {V : Type u} [Fintype V] (F : SimpleGraph V) (A : Finset V) (k : ℕ),
    (∀ Z : Finset V, k ≤ gallaiObjective F A Z) →
    ∃ paths : Fin k → APath F A,
      Pairwise (fun i j => ∀ x : V, x ∈ (paths i).walk.support → x ∉ (paths j).walk.support)

/-- **Set-to-Set Menger Theorem (1927) for two disjoint pairs (`k = 2`):**
In a finite simple graph `G` with four pairwise distinct vertices `a₁, a₂, b₁, b₂`, if deleting
any single vertex leaves a connected graph, then there exist two vertex-disjoint simple paths
joining `{a₁, a₂}` to `{b₁, b₂}` in one of the two pairings. -/
def MengerTwoDisjointHyp : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (a₁ a₂ b₁ b₂ : V),
    a₁ ≠ a₂ → b₁ ≠ b₂ → a₁ ≠ b₁ → a₁ ≠ b₂ → a₂ ≠ b₁ → a₂ ≠ b₂ →
    (∀ z : V, (deleteVerts G {z}).Connected) →
    (∃ (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂),
      p₁.IsPath ∧ p₂.IsPath ∧ ∀ x : V, x ∈ p₁.support → x ∉ p₂.support) ∨
    (∃ (p₁ : G.Walk a₁ b₂) (p₂ : G.Walk a₂ b₁),
      p₁.IsPath ∧ p₂.IsPath ∧ ∀ x : V, x ∈ p₁.support → x ∉ p₂.support)

/-- **Thomas--Wollan Linear Linkage Theorem (2005, Corollary 1.3):**
For every integer `k ≥ 1`, every `10k`-connected finite graph is `k`-linked. -/
def ThomasWollanLinkedHyp : Prop :=
  ∀ {V : Type u} [Fintype V] (F : SimpleGraph V) (k : ℕ),
    1 ≤ k → IsKConnected F (10 * k) → IsKLinked F k

/-- **Vertex-Cut Strong-Diameter Low-Diameter Decomposition (Lemma 4.1, Miller--Peng--Xu 2013):**
For `n ≥ 5`, `1 ≤ |K| ≤ n`, nonempty `N' ⊆ V(K)`, and integer `D₁ ≥ 40 ln n`, there exists a vertex
cut `Z₁ ⊆ V(K)` whose deletion leaves connected components of intrinsic diameter at most `D₁`,
with `|Z₁| ≤ (60 ln n / D₁) |K|` and `|Z₁ ∩ N'| ≤ (60 ln n / D₁) |N'|`. -/
def MpxLddHyp : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (n D₁ : ℕ) (K : SimpleGraph V) (N' : Finset V),
    5 ≤ n → 1 ≤ Fintype.card V → Fintype.card V ≤ n →
    N'.Nonempty → (40 : ℝ) * Real.log (n : ℝ) ≤ (D₁ : ℝ) →
    ∃ Z₁ : Finset V,
      (∀ u v : {x : V // x ∉ Z₁},
        (deleteVerts K Z₁).Reachable u v →
        ∃ p : (deleteVerts K Z₁).Walk u v, p.IsPath ∧ p.length ≤ D₁) ∧
      (Z₁.card : ℝ) ≤ (60 * Real.log (n : ℝ) / (D₁ : ℝ)) * (Fintype.card V : ℝ) ∧
      ((Z₁ ∩ N').card : ℝ) ≤ (60 * Real.log (n : ℝ) / (D₁ : ℝ)) * (N'.card : ℝ)

end ExternalInterfaces

/-! ## 4. Basic Utility and Structural Lemmas -/

section BasicLemmas

lemma numComponents_eq_fintype_card {V : Type*} (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    numComponents G = Fintype.card G.ConnectedComponent :=
  Nat.card_eq_fintype_card

lemma numComponents_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) : numComponents G = numComponents H :=
  Nat.card_congr iso.connectedComponentEquiv

lemma numComponents_pos {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    0 < numComponents G :=
  Nat.card_pos

lemma subsingleton_connectedComponent_iff_preconnected {V : Type*} (G : SimpleGraph V) :
    Subsingleton G.ConnectedComponent ↔ G.Preconnected := by
  refine ⟨fun h u v => ?_, fun h => h.subsingleton_connectedComponent⟩
  exact ConnectedComponent.exact (Subsingleton.elim _ _)

lemma two_le_numComponents_iff_not_preconnected {V : Type*} [Finite V] (G : SimpleGraph V) :
    2 ≤ numComponents G ↔ ¬ G.Preconnected := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [← subsingleton_connectedComponent_iff_preconnected, numComponents,
    Nat.card_eq_fintype_card, ← Fintype.card_le_one_iff_subsingleton]
  omega

lemma numComponents_eq_one_iff_connected {V : Type*} [Finite V] (G : SimpleGraph V) :
    numComponents G = 1 ↔ G.Connected := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [numComponents, Nat.card_eq_fintype_card]
  constructor
  · intro h
    have hpos : 0 < Fintype.card G.ConnectedComponent := by omega
    obtain ⟨c⟩ := Fintype.card_pos_iff.mp hpos
    obtain ⟨v, _⟩ := c.exists_rep
    have : Nonempty V := ⟨v⟩
    have hsub : Subsingleton G.ConnectedComponent :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨(subsingleton_connectedComponent_iff_preconnected G).mp hsub⟩
  · intro h
    have : Nonempty V := h.nonempty
    have hpos : 0 < Fintype.card G.ConnectedComponent := Fintype.card_pos
    have hle : Fintype.card G.ConnectedComponent ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr h.preconnected.subsingleton_connectedComponent
    omega

/-- Deleting the empty set yields a graph isomorphic to `G`. -/
def deleteVertsEmptyIso {V : Type*} (G : SimpleGraph V) : deleteVerts G ∅ ≃g G where
  toFun v := v.1
  invFun v := ⟨v, Finset.notMem_empty v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

lemma isIndepSet_iff {V : Type*} {G : SimpleGraph V} {I : Finset V} :
    IsIndepSet G I ↔ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := by
  constructor
  · intro h u hu v hv hadj
    exact h hu hv hadj.ne hadj
  · intro h u hu v hv _
    exact h u hu v hv

lemma card_le_indepNum {V : Type*} [Finite V] {G : SimpleGraph V} {I : Finset V}
    (hI : IsIndepSet G I) : I.card ≤ indepNum G :=
  SimpleGraph.IsIndepSet.card_le_indepNum hI

lemma exists_max_indepSet {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ I : Finset V, IsIndepSet G I ∧ I.card = indepNum G := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  exact ⟨I, hI.isIndepSet, hI.card_eq⟩

lemma indepNum_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (s : Set V) :
    indepNum (G.induce s) ≤ indepNum G := by
  obtain ⟨I, hI, hcard⟩ := exists_max_indepSet (G.induce s)
  let I' : Finset V := I.map ⟨Subtype.val, Subtype.val_injective⟩
  have hI' : IsIndepSet G I' := by
    rw [isIndepSet_iff] at hI ⊢
    intro u hu v hv
    rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
    rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
    exact hI u' hu' v' hv'
  calc indepNum (G.induce s) = I.card := hcard.symm
    _ = I'.card := (Finset.card_map _).symm
    _ ≤ indepNum G := card_le_indepNum hI'

lemma indepNum_deleteVerts_le {V : Type*} [Finite V] (G : SimpleGraph V) (S : Finset V) :
    indepNum (deleteVerts G S) ≤ indepNum G :=
  indepNum_induce_le G {v : V | v ∉ S}

@[simp]
lemma mem_extNeighbors {V : Type*} [Fintype V] {G : SimpleGraph V} {X : Finset V} {v : V} :
    v ∈ extNeighbors G X ↔ v ∉ X ∧ ∃ x ∈ X, G.Adj x v := by
  classical
  simp [extNeighbors]

lemma disjoint_extNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    Disjoint X (extNeighbors G X) := by
  rw [Finset.disjoint_left]
  intro x hx hN
  exact (mem_extNeighbors.mp hN).1 hx

lemma extNeighbors_singleton {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] :
    extNeighbors G {v} = G.neighborFinset v := by
  ext w
  simp only [mem_extNeighbors, Finset.mem_singleton, exists_eq_left, mem_neighborFinset]
  exact ⟨fun h => h.2, fun h => ⟨h.ne.symm, h⟩⟩

lemma isHamiltonPath_iff_exists_isHamiltonian {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} :
    IsHamiltonPath G u v ↔ ∃ p : G.Walk u v, p.IsHamiltonian := by
  constructor
  · rintro ⟨p, hp, hmem⟩
    exact ⟨p, hp.isHamiltonian_of_mem hmem⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, hp.isPath, hp.mem_support⟩

lemma isHamiltonPath_iff_length_support {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v : V} :
    IsHamiltonPath G u v ↔ ∃ p : G.Walk u v, p.IsPath ∧ p.support.length = Fintype.card V := by
  classical
  rw [isHamiltonPath_iff_exists_isHamiltonian]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, hp.isPath, hp.length_support⟩
  · rintro ⟨p, hp, hlen⟩
    refine ⟨p, (Walk.isHamiltonian_iff_isPath_and_length_eq).mpr ⟨hp, ?_⟩⟩
    have hsup := p.length_support
    omega

lemma IsHamiltonPath.symm {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : IsHamiltonPath G u v) : IsHamiltonPath G v u := by
  rcases h with ⟨p, hp, hmem⟩
  refine ⟨p.reverse, hp.reverse, fun x => ?_⟩
  simpa [Walk.support_reverse] using hmem x

lemma IsHamiltonPath.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) {u v : V} (h : IsHamiltonPath G u v) :
    IsHamiltonPath H (iso u) (iso v) := by
  rcases h with ⟨p, hp, hmem⟩
  refine ⟨p.map iso.toHom, hp.map iso.injective, fun y => ?_⟩
  rw [Walk.support_map, List.mem_map]
  exact ⟨iso.symm y, hmem (iso.symm y), iso.apply_symm_apply y⟩

lemma IsHamiltonConnected.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) (h : IsHamiltonConnected G) : IsHamiltonConnected H := by
  refine ⟨?_, fun u v huv => ?_⟩
  · rw [← Nat.card_congr iso.toEquiv]
    exact h.1
  · have hne : iso.symm u ≠ iso.symm v := fun heq => huv (iso.symm.injective heq)
    simpa using (h.2 (iso.symm u) (iso.symm v) hne).of_iso iso

lemma absorber_iff_toFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : V} {S : Finset V} :
    Absorber G w S ↔
      w ∉ S ∧
        ∃ a b : V, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧
          (∃ P : G.Walk a b, P.IsPath ∧ P.support.toFinset = S) ∧
          (∃ Pw : G.Walk a b, Pw.IsPath ∧ Pw.support.toFinset = insert w S) := by
  simp only [Absorber, Finset.ext_iff, List.mem_toFinset, Finset.mem_insert]

lemma Absorber.two_le_card {V : Type*} {G : SimpleGraph V} {w : V} {S : Finset V}
    (h : Absorber G w S) : 2 ≤ S.card := by
  rcases h with ⟨_, a, b, ha, hb, hab, _, _⟩
  exact Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩

lemma Absorber.of_triangle {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w x y : V}
    (hwx : G.Adj w x) (hwy : G.Adj w y) (hxy : G.Adj x y) :
    Absorber G w {x, y} := by
  have hxne : w ≠ x := hwx.ne
  have hyne : w ≠ y := hwy.ne
  have hxyne : x ≠ y := hxy.ne
  refine ⟨by simp [hxne, hyne], x, y, by simp, by simp, hxyne, ?_, ?_⟩
  · refine ⟨Walk.cons hxy Walk.nil, ?_, fun z => by simp⟩
    exact Walk.IsPath.cons Walk.IsPath.nil (by simp [hxyne])
  · refine ⟨Walk.cons hwx.symm (Walk.cons hwy Walk.nil), ?_, fun z => by simp; tauto⟩
    refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hyne])) ?_
    simp [hxne.symm, hxyne]

lemma Absorber.map_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {w : V} {S : Finset V} (h : Absorber G w S) :
    Absorber H (f w) (S.map f.toEmbedding) := by
  rcases h with ⟨hw, a, b, ha, hb, hab, ⟨P, hP, hPsupp⟩, ⟨Pw, hPw, hPwsupp⟩⟩
  refine ⟨?_, f a, f b, Finset.mem_map_of_mem _ ha, Finset.mem_map_of_mem _ hb,
    f.injective.ne hab, ?_, ?_⟩
  · intro hmem
    rcases Finset.mem_map.mp hmem with ⟨x, hx, hfx⟩
    exact hw (f.injective hfx ▸ hx)
  · refine ⟨P.map f.toHom, hP.map f.injective, fun y => ?_⟩
    rw [Walk.support_map, List.mem_map, Finset.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (hPsupp x).mp hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (hPsupp x).mpr hx, rfl⟩
  · refine ⟨Pw.map f.toHom, hPw.map f.injective, fun y => ?_⟩
    rw [Walk.support_map, List.mem_map, Finset.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases (hPwsupp x).mp hx with rfl | hxS
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hxS, rfl⟩
    · rintro (rfl | ⟨x, hxS, rfl⟩)
      · exact ⟨w, (hPwsupp w).mpr (Or.inl rfl), rfl⟩
      · exact ⟨x, (hPwsupp x).mpr (Or.inr hxS), rfl⟩

/-- Monotonicity of `k`-connectivity in `k`. -/
lemma IsKConnected.mono {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : IsKConnected G k₂) (hle : k₁ ≤ k₂) : IsKConnected G k₁ :=
  ⟨by have := h.1; omega, fun S hS => h.2 S (by omega)⟩

/-- Every simple `Absorber` is a 1-path `MultiPathAbsorber`. -/
lemma Absorber.toMultiPathAbsorber {V : Type*} {G : SimpleGraph V} {w : V} {S : Finset V}
    (h : Absorber G w S) : MultiPathAbsorber G w S := by
  rcases h with ⟨hw, a, b, _, _, hab, ⟨P, hP, hPsupp⟩, ⟨Pw, hPw, hPwsupp⟩⟩
  refine ⟨hw, [⟨a, b, hab, P, Pw, hP, hPw⟩], List.pairwise_singleton _ _,
    List.pairwise_singleton _ _, ?_, ?_⟩
  · intro x
    simp [hPsupp x]
  · intro x
    simp [hPwsupp x]

lemma MultiPathAbsorber.two_le_card {V : Type*} {G : SimpleGraph V} {w : V} {S : Finset V}
    (h : MultiPathAbsorber G w S) : 2 ≤ S.card := by
  rcases h with ⟨_, parts, _, _, hbase, habs⟩
  obtain ⟨p, hp, _⟩ := (habs w).mp (Or.inl rfl)
  have hsrc : p.src ∈ S := (hbase p.src).mpr ⟨p, hp, p.base.start_mem_support⟩
  have hdst : p.dst ∈ S := (hbase p.dst).mpr ⟨p, hp, p.base.end_mem_support⟩
  exact Finset.one_lt_card.mpr ⟨p.src, hsrc, p.dst, hdst, p.ne⟩

lemma MultiPathAbsorber.map_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {w : V} {S : Finset V} (h : MultiPathAbsorber G w S) :
    MultiPathAbsorber H (f w) (S.map f.toEmbedding) := by
  rcases h with ⟨hw, parts, hbase_pw, habs_pw, hbase, habs⟩
  let mapPair : AbsorberPathPair G → AbsorberPathPair H := fun p =>
    { src := f p.src
      dst := f p.dst
      ne := f.injective.ne p.ne
      base := p.base.map f.toHom
      abs := p.abs.map f.toHom
      base_isPath := p.base_isPath.map f.injective
      abs_isPath := p.abs_isPath.map f.injective }
  refine ⟨?_, parts.map mapPair, ?_, ?_, ?_, ?_⟩
  · intro hmem
    rcases Finset.mem_map.mp hmem with ⟨x, hx, hfx⟩
    exact hw (f.injective hfx ▸ hx)
  · rw [List.pairwise_map]
    refine hbase_pw.imp fun {p q} hdisj y hy1 hy2 => ?_
    rw [Walk.support_map, List.mem_map] at hy1 hy2
    rcases hy1 with ⟨x1, hx1, rfl⟩
    rcases hy2 with ⟨x2, hx2, hxEq⟩
    exact hdisj x1 hx1 (f.injective hxEq ▸ hx2)
  · rw [List.pairwise_map]
    refine habs_pw.imp fun {p q} hdisj y hy1 hy2 => ?_
    rw [Walk.support_map, List.mem_map] at hy1 hy2
    rcases hy1 with ⟨x1, hx1, rfl⟩
    rcases hy2 with ⟨x2, hx2, hxEq⟩
    exact hdisj x1 hx1 (f.injective hxEq ▸ hx2)
  · intro y
    simp only [Finset.mem_map, List.mem_map, exists_exists_and_eq_and]
    constructor
    · rintro ⟨x, hxS, rfl⟩
      rcases (hbase x).mp hxS with ⟨p, hp, hxp⟩
      exact ⟨p, hp, by rw [Walk.support_map, List.mem_map]; exact ⟨x, hxp, rfl⟩⟩
    · rintro ⟨p, hp, hyp⟩
      rw [Walk.support_map, List.mem_map] at hyp
      rcases hyp with ⟨x, hxp, rfl⟩
      exact ⟨x, (hbase x).mpr ⟨p, hp, hxp⟩, rfl⟩
  · intro y
    simp only [Finset.mem_map, List.mem_map, exists_exists_and_eq_and]
    constructor
    · rintro (rfl | ⟨x, hxS, rfl⟩)
      · rcases (habs w).mp (Or.inl rfl) with ⟨p, hp, hwp⟩
        exact ⟨p, hp, by rw [Walk.support_map, List.mem_map]; exact ⟨w, hwp, rfl⟩⟩
      · rcases (habs x).mp (Or.inr hxS) with ⟨p, hp, hxp⟩
        exact ⟨p, hp, by rw [Walk.support_map, List.mem_map]; exact ⟨x, hxp, rfl⟩⟩
    · rintro ⟨p, hp, hyp⟩
      rw [Walk.support_map, List.mem_map] at hyp
      rcases hyp with ⟨x, hxp, rfl⟩
      rcases (habs x).mpr ⟨p, hp, hxp⟩ with rfl | hxS
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hxS, rfl⟩

lemma IsBipartite.induce {V : Type*} {G : SimpleGraph V} (h : IsBipartite G) (s : Set V) :
    IsBipartite (G.induce s) := by
  rcases h with ⟨c, hc⟩
  exact ⟨fun v => c v.1, fun u v hadj => hc u.1 v.1 hadj⟩

lemma IsBipartite.exists_indepSet_half {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : IsBipartite G) :
    ∃ I : Finset V, IsIndepSet G I ∧ Fintype.card V ≤ 2 * I.card := by
  classical
  rcases h with ⟨c, hc⟩
  let A : Finset V := Finset.univ.filter (fun v => c v = true)
  let B : Finset V := Finset.univ.filter (fun v => c v = false)
  have hA : IsIndepSet G A := by
    rw [isIndepSet_iff]
    intro u hu v hv hadj
    have hu' : c u = true := (Finset.mem_filter.mp hu).2
    have hv' : c v = true := (Finset.mem_filter.mp hv).2
    exact hc u v hadj (hu'.trans hv'.symm)
  have hB : IsIndepSet G B := by
    rw [isIndepSet_iff]
    intro u hu v hv hadj
    have hu' : c u = false := (Finset.mem_filter.mp hu).2
    have hv' : c v = false := (Finset.mem_filter.mp hv).2
    exact hc u v hadj (hu'.trans hv'.symm)
  have hsum : A.card + B.card = Fintype.card V := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      have h1 : c v = true := (Finset.mem_filter.mp hvA).2
      have h2 : c v = false := (Finset.mem_filter.mp hvB).2
      exact Bool.noConfusion (h1.symm.trans h2)
    have hunion : A ∪ B = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
      cases c v <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  by_cases hle : B.card ≤ A.card
  · exact ⟨A, hA, by omega⟩
  · exact ⟨B, hB, by omega⟩

lemma IsBipartite.card_le_two_mul_indepNum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : IsBipartite G) : Fintype.card V ≤ 2 * indepNum G := by
  obtain ⟨I, hI, hcard⟩ := h.exists_indepSet_half
  have := card_le_indepNum hI
  omega

lemma IsNearBipartite.card_le {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : IsNearBipartite G k) : Fintype.card V ≤ k + 2 * indepNum G := by
  classical
  rcases h with ⟨S, hSk, hbip⟩
  have h1 : Fintype.card {v : V // v ∉ S} ≤ 2 * indepNum (deleteVerts G S) :=
    hbip.card_le_two_mul_indepNum
  have h2 : indepNum (deleteVerts G S) ≤ indepNum G := indepNum_deleteVerts_le G S
  have h3 : Fintype.card {v : V // v ∉ S} + S.card = Fintype.card V := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Nat.sub_add_cancel (Finset.card_le_univ S)]
  omega

/-- Build a walk in `G` from a nonempty list of vertices forming an adjacency chain, preserving the
exact support list. -/
def walkOfChain {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) (hl : l ≠ []), l.IsChain G.Adj →
      {p : G.Walk (l.head hl) (l.getLast hl) // p.support = l}
  | [], hl, _ => (hl rfl).elim
  | [_], _, _ => ⟨Walk.nil, rfl⟩
  | a :: b :: t, _, hc => by
    have hab : G.Adj a b := (List.isChain_cons_cons.mp hc).1
    have hbt : (b :: t).IsChain G.Adj := (List.isChain_cons_cons.mp hc).2
    let recRes := walkOfChain (b :: t) (List.cons_ne_nil b t) hbt
    refine ⟨Walk.cons hab recRes.1, ?_⟩
    change a :: recRes.1.support = a :: b :: t
    rw [recRes.2]

lemma gallaiObjective_eq {V : Type*} [Fintype V] (F : SimpleGraph V) (A Z : Finset V)
    [Fintype (deleteVerts F Z).ConnectedComponent] :
    gallaiObjective F A Z =
      Z.card + ∑ C : (deleteVerts F Z).ConnectedComponent, compTerminalCard F A Z C / 2 := by
  unfold gallaiObjective
  congr 1
  exact Finset.sum_congr (by congr; exact Subsingleton.elim _ _) (fun _ _ => rfl)

lemma sum_compTerminalCard {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (A Z : Finset V)
    [Fintype (deleteVerts F Z).ConnectedComponent] :
    ∑ C : (deleteVerts F Z).ConnectedComponent, compTerminalCard F A Z C = (A \ Z).card := by
  classical
  let instV : Fintype {x : V // x ∉ Z} := Fintype.ofFinite _
  have hcomp : ∀ C : (deleteVerts F Z).ConnectedComponent,
      compTerminalCard F A Z C =
        ((@Finset.univ {x : V // x ∉ Z} instV).filter (fun v =>
          v.1 ∈ A ∧ (deleteVerts F Z).connectedComponentMk v = C)).card := by
    intro C
    unfold compTerminalCard
    congr 1
    ext v
    simp
  simp_rw [hcomp]
  let S : Finset {x : V // x ∉ Z} := (@Finset.univ {x : V // x ∉ Z} instV).filter (fun v => v.1 ∈ A)
  have hpart :
      ∑ C : (deleteVerts F Z).ConnectedComponent,
        ((@Finset.univ {x : V // x ∉ Z} instV).filter (fun v =>
          v.1 ∈ A ∧ (deleteVerts F Z).connectedComponentMk v = C)).card = S.card := by
    have hEq : ∀ C : (deleteVerts F Z).ConnectedComponent,
        (@Finset.univ {x : V // x ∉ Z} instV).filter (fun v =>
          v.1 ∈ A ∧ (deleteVerts F Z).connectedComponentMk v = C) =
        S.filter (fun v => (deleteVerts F Z).connectedComponentMk v = C) := by
      intro C
      ext v
      simp [S]
    simp_rw [hEq]
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp
    · intro C₁ _ C₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have h1 := (Finset.mem_filter.mp hv₁).2
      have h2 := (Finset.mem_filter.mp hv₂).2
      exact hne (h1.symm.trans h2)
  rw [hpart]
  refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
  · intro v hv
    have hvA : v.1 ∈ A := (Finset.mem_filter.mp hv).2
    exact Finset.mem_sdiff.mpr ⟨hvA, v.2⟩
  · intro v₁ _ v₂ _ heq
    exact Subtype.ext heq
  · intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxZ⟩
    exact ⟨⟨x, hxZ⟩, Finset.mem_filter.mpr ⟨@Finset.mem_univ _ instV _, hxA⟩, rfl⟩

lemma gallaiObjective_empty_of_connected {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hconn : F.Connected) (A : Finset V) :
    gallaiObjective F A ∅ = A.card / 2 := by
  classical
  let _ : Fintype (deleteVerts F ∅).ConnectedComponent := Fintype.ofFinite _
  have hconn' : (deleteVerts F ∅).Connected :=
    (deleteVertsEmptyIso F).connected_iff.mpr hconn
  have hsub : Subsingleton (deleteVerts F ∅).ConnectedComponent :=
    hconn'.preconnected.subsingleton_connectedComponent
  obtain ⟨v₀⟩ := hconn'.nonempty
  let c₀ : (deleteVerts F ∅).ConnectedComponent := (deleteVerts F ∅).connectedComponentMk v₀
  have huniv : (Finset.univ : Finset (deleteVerts F ∅).ConnectedComponent) = {c₀} := by
    ext c
    simp [Subsingleton.elim c c₀]
  rw [gallaiObjective_eq, Finset.card_empty, zero_add, huniv, Finset.sum_singleton]
  have hsum := sum_compTerminalCard F A ∅
  rw [huniv, Finset.sum_singleton, Finset.sdiff_empty] at hsum
  rw [hsum]

end BasicLemmas

/-! ## 5. Proved Basic Toughness Lemmas -/

section ToughnessLemmas

/-- Monotonicity of toughness in the parameter `t`. -/
lemma IsTough.mono {V : Type*} {G : SimpleGraph V} {t₁ t₂ : ℝ}
    (ht : IsTough G t₂) (hle : t₁ ≤ t₂) : IsTough G t₁ := by
  intro S hS
  have hc0 : (0 : ℝ) ≤ (numComponents (deleteVerts G S) : ℝ) := Nat.cast_nonneg _
  exact le_trans (mul_le_mul_of_nonneg_right hle hc0) (ht S hS)

/-- Toughness is preserved under graph isomorphism. -/
lemma IsTough.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {t : ℝ}
    (iso : G ≃g H) (ht : IsTough G t) : IsTough H t := by
  intro S hS
  let S' : Finset V := S.map iso.symm.toEquiv.toEmbedding
  have hcard : S'.card = S.card := Finset.card_map _
  let e : {v : V // v ∉ S'} ≃ {w : W // w ∉ S} :=
    { toFun := fun v => ⟨iso v.1, by
        intro hv
        exact v.2 (Finset.mem_map.mpr ⟨iso v.1, hv, iso.symm_apply_apply v.1⟩)⟩
      invFun := fun w => ⟨iso.symm w.1, by
        intro hw
        rcases Finset.mem_map.mp hw with ⟨y, hy, hyEq⟩
        exact w.2 (iso.symm.injective hyEq ▸ hy)⟩
      left_inv := fun v => Subtype.ext (iso.symm_apply_apply v.1)
      right_inv := fun w => Subtype.ext (iso.apply_symm_apply w.1) }
  let iso' : deleteVerts G S' ≃g deleteVerts H S :=
    { toEquiv := e
      map_rel_iff' := fun {x y} => iso.map_rel_iff }
  have hc : numComponents (deleteVerts G S') = numComponents (deleteVerts H S) :=
    numComponents_congr iso'
  rw [← hc, ← hcard]
  exact ht S' (hc.symm ▸ hS)

/-- Deleting a vertex set `S` from a `t`-tough graph yields a `(t - |S| / 2)`-tough graph. -/
lemma IsTough.of_deleteVerts {V : Type*} {G : SimpleGraph V} {t : ℝ}
    (ht : IsTough G t) (S : Finset V) :
    IsTough (deleteVerts G S) (t - (S.card : ℝ) / 2) := by
  classical
  intro U hU
  let U' : Finset V := U.image Subtype.val
  let T : Finset V := S ∪ U'
  have hdisj : Disjoint S U' := by
    rw [Finset.disjoint_left]
    intro v hvS hvU'
    rcases Finset.mem_image.mp hvU' with ⟨x, _, rfl⟩
    exact x.2 hvS
  have hTcard : T.card = S.card + U.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective U Subtype.val_injective]
  let e : {x : {v : V // v ∉ S} // x ∉ U} ≃ {v : V // v ∉ T} :=
    { toFun := fun y => ⟨y.1.1, by
        intro hmem
        rcases Finset.mem_union.mp hmem with hS | hU'
        · exact y.1.2 hS
        · rcases Finset.mem_image.mp hU' with ⟨z, hz, hzval⟩
          exact y.2 (Subtype.ext hzval ▸ hz)⟩
      invFun := fun y => ⟨⟨y.1, fun hS => y.2 (Finset.mem_union_left _ hS)⟩, fun hUmem =>
        y.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem Subtype.val hUmem))⟩
      left_inv := fun y => by ext; rfl
      right_inv := fun y => by ext; rfl }
  let iso : deleteVerts (deleteVerts G S) U ≃g deleteVerts G T :=
    { toEquiv := e
      map_rel_iff' := fun {_ _} => Iff.rfl }
  have hc : numComponents (deleteVerts (deleteVerts G S) U) = numComponents (deleteVerts G T) :=
    numComponents_congr iso
  rw [hc] at hU ⊢
  have hG := ht T hU
  rw [hTcard, Nat.cast_add] at hG
  have hc2 : (2 : ℝ) ≤ (numComponents (deleteVerts G T) : ℝ) := by exact_mod_cast hU
  have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Deleting at most `i` vertices lowers toughness by at most `i / 2`. -/
lemma IsTough.of_deleteVerts_le {V : Type*} {G : SimpleGraph V} {t : ℝ}
    (ht : IsTough G t) {S : Finset V} {i : ℕ} (hS : S.card ≤ i) :
    IsTough (deleteVerts G S) (t - (i : ℝ) / 2) := by
  refine (ht.of_deleteVerts S).mono ?_
  have hle : (S.card : ℝ) ≤ (i : ℝ) := by exact_mod_cast hS
  linarith

/-- Deleting `{u, v}` from a `(t + 1)`-tough graph yields a `t`-tough graph. -/
lemma IsTough.of_deletePair {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t : ℝ}
    (ht : IsTough G (t + 1)) (u v : V) :
    IsTough (deleteVerts G {u, v}) t := by
  have hcard : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
  refine (ht.of_deleteVerts_le hcard).mono ?_
  norm_num

/-- Deleting a single vertex `{w}` from a `t`-tough graph yields a `(t - 1/2)`-tough graph. -/
lemma IsTough.of_deleteOne {V : Type*} {G : SimpleGraph V} {t : ℝ}
    (ht : IsTough G t) (w : V) :
    IsTough (deleteVerts G {w}) (t - 1 / 2) := by
  have hcard : ({w} : Finset V).card = 1 := Finset.card_singleton w
  have h := ht.of_deleteVerts {w}
  rw [hcard, Nat.cast_one] at h
  exact h

/-- Deleting a single vertex `{w}` from a `t`-tough graph with `t ≥ 1` yields a `(t / 2)`-tough
graph. -/
lemma IsTough.of_deleteOne_half {V : Type*} {G : SimpleGraph V} {t : ℝ}
    (ht : IsTough G t) (ht1 : 1 ≤ t) (w : V) :
    IsTough (deleteVerts G {w}) (t / 2) :=
  (ht.of_deleteOne w).mono (by linarith)

/-- Every finite nonempty graph with positive toughness is connected. -/
lemma IsTough.connected_of_pos {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} {t : ℝ}
    (ht : IsTough G t) (hpos : 0 < t) : G.Connected := by
  refine ⟨?_⟩
  by_contra hnot
  have h2 : 2 ≤ numComponents G := (two_le_numComponents_iff_not_preconnected G).mpr hnot
  have hc : numComponents (deleteVerts G ∅) = numComponents G :=
    numComponents_congr (deleteVertsEmptyIso G)
  have h2' : 2 ≤ numComponents (deleteVerts G ∅) := hc.symm ▸ h2
  have hle := ht ∅ h2'
  have hc_ge : (2 : ℝ) ≤ (numComponents (deleteVerts G ∅) : ℝ) := by exact_mod_cast h2'
  simp only [Finset.card_empty, Nat.cast_zero] at hle
  nlinarith

/-- Deleting any single vertex from a nontrivial finite `t`-tough graph with `t > 1/2` leaves a
connected graph. -/
lemma IsTough.deleteOne_connected_of_half_lt {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} {t : ℝ} (ht : IsTough G t) (hthalf : (1 / 2 : ℝ) < t) (w : V) :
    (deleteVerts G {w}).Connected := by
  obtain ⟨u, hu⟩ := exists_ne w
  have : Nonempty {v : V // v ∉ ({w} : Finset V)} := ⟨⟨u, by simp [hu]⟩⟩
  exact (ht.of_deleteOne w).connected_of_pos (by linarith)

/-- A noncomplete `t`-tough graph on a finite vertex set has at least `2 * t + 2` vertices. -/
lemma IsTough.noncomplete_card_ge {V : Type*} [Fintype V] {G : SimpleGraph V} {t : ℝ}
    (ht : IsTough G t) (hnon : G ≠ ⊤) :
    2 * t + 2 ≤ (Fintype.card V : ℝ) := by
  classical
  have hnotall : ¬ ∀ u v : V, u ≠ v → G.Adj u v := by
    intro hall
    exact hnon (G.eq_top_iff_forall_ne_adj.mpr hall)
  push Not at hnotall
  rcases hnotall with ⟨u, v, huv, hnadj⟩
  let S : Finset V := Finset.univ \ {u, v}
  have hpair_sub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hpair_card : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
  have hScard : S.card + 2 = Fintype.card V := by
    have := Finset.card_sdiff_add_card_eq_card hpair_sub
    simpa [S, hpair_card, Finset.card_univ] using this
  have huS : u ∉ S := by simp [S]
  have hvS : v ∉ S := by simp [S]
  have hmem_pair : ∀ x : {z : V // z ∉ S}, x.1 = u ∨ x.1 = v := by
    intro x
    have hx := x.2
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_not] at hx
    exact hx
  have hbot : deleteVerts G S = ⊥ := by
    ext x y
    simp only [bot_adj, iff_false]
    intro hadj
    change G.Adj x.1 y.1 at hadj
    rcases hmem_pair x with hx | hx <;> rcases hmem_pair y with hy | hy
    · rw [hx, hy] at hadj; exact G.loopless.irrefl u hadj
    · rw [hx, hy] at hadj; exact hnadj hadj
    · rw [hx, hy] at hadj; exact hnadj hadj.symm
    · rw [hx, hy] at hadj; exact G.loopless.irrefl v hadj
  let eVert : {x : V // x ∉ S} ≃ Bool :=
    { toFun := fun x => decide (x.1 = u)
      invFun := fun b => if b then ⟨u, huS⟩ else ⟨v, hvS⟩
      left_inv := fun x => by
        rcases hmem_pair x with hxu | hxv
        · apply Subtype.ext; simp [hxu]
        · apply Subtype.ext; simp [hxv, huv.symm]
      right_inv := fun b => by
        cases b <;> simp [huv.symm] }
  let eComp : (deleteVerts G S).ConnectedComponent ≃ {x : V // x ∉ S} :=
    { toFun := Quot.lift id (fun a b hr => by
        rw [hbot, reachable_bot] at hr
        exact hr)
      invFun := (deleteVerts G S).connectedComponentMk
      left_inv := fun c => c.ind (fun _ => rfl)
      right_inv := fun _ => rfl }
  have hc : numComponents (deleteVerts G S) = 2 := by
    rw [numComponents, Nat.card_congr (eComp.trans eVert)]
    simp
  have hle := ht S (by omega)
  rw [hc] at hle
  norm_num at hle
  have hScast : (S.card : ℝ) + 2 = (Fintype.card V : ℝ) := by exact_mod_cast hScard
  linarith

/-- Every disconnecting vertex cut `S` in a `t`-tough graph (`t ≥ 0`) has size at least `2 * t`. -/
lemma IsTough.cut_card_ge {V : Type*} {G : SimpleGraph V} {t : ℝ}
    (ht : IsTough G t) (ht0 : 0 ≤ t) {S : Finset V}
    (hS : 2 ≤ numComponents (deleteVerts G S)) :
    2 * t ≤ (S.card : ℝ) := by
  have hle := ht S hS
  have hc2 : (2 : ℝ) ≤ (numComponents (deleteVerts G S) : ℝ) := by exact_mod_cast hS
  nlinarith

/-- Every noncomplete `t`-tough finite graph is `k`-connected for every `k ≤ 2 * t`
(Lemma 2.3 connectivity bound). -/
lemma IsTough.kConnected_of_noncomplete {V : Type*} [Fintype V] {G : SimpleGraph V} {t : ℝ}
    (ht : IsTough G t) (hnon : G ≠ ⊤) {k : ℕ} (hk : (k : ℝ) ≤ 2 * t) :
    IsKConnected G k := by
  classical
  have ht0 : 0 ≤ t := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hcardR := ht.noncomplete_card_ge hnon
  have hcard_ge : k + 2 ≤ Fintype.card V := by
    have hR : ((k + 2 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hR
  refine ⟨by rw [Nat.card_eq_fintype_card]; omega, fun S hSk => ?_⟩
  have hne : (Finset.univ \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset V) ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : Fintype.card V ≤ S.card := by
      simpa [Finset.card_univ] using Finset.card_le_card hsub
    omega
  obtain ⟨v₀, hv₀⟩ := hne
  have : Nonempty {x : V // x ∉ S} := ⟨⟨v₀, (Finset.mem_sdiff.mp hv₀).2⟩⟩
  refine ⟨?_⟩
  by_contra hnot
  have h2 : 2 ≤ numComponents (deleteVerts G S) :=
    (two_le_numComponents_iff_not_preconnected _).mpr hnot
  have hcut := ht.cut_card_ge ht0 h2
  have hSkR : (S.card : ℝ) < (k : ℝ) := by exact_mod_cast hSk
  linarith

/-- Every vertex in a noncomplete `t`-tough finite graph has degree at least `2 * t`. -/
lemma IsTough.min_degree_ge {V : Type*} [Fintype V] {G : SimpleGraph V} {t : ℝ}
    (ht : IsTough G t) (hnon : G ≠ ⊤) (v : V) [Fintype (G.neighborSet v)] :
    2 * t ≤ (G.degree v : ℝ) := by
  classical
  by_cases ht0 : t ≤ 0
  · have hd0 : (0 : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_nonneg _
    linarith
  · push Not at ht0
    by_cases huniv : ∀ w : V, w ≠ v → G.Adj v w
    · have hcard := ht.noncomplete_card_ge hnon
      have hdeg : G.degree v + 1 = Fintype.card V := by
        have hsub : G.neighborFinset v = Finset.univ.erase v := by
          ext w
          simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun hadj => hadj.ne.symm, fun hne => huniv w hne⟩
        rw [← card_neighborFinset_eq_degree, hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ]
        have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
        omega
      have hdegR : (G.degree v : ℝ) + 1 = (Fintype.card V : ℝ) := by exact_mod_cast hdeg
      linarith
    · push Not at huniv
      rcases huniv with ⟨w, hwne, hnadj⟩
      let S : Finset V := G.neighborFinset v
      have hvS : v ∉ S := by simp [S]
      have hwS : w ∉ S := by simp [S, hnadj]
      have hnotpre : ¬ (deleteVerts G S).Preconnected := by
        intro hpre
        have hreach := hpre ⟨v, hvS⟩ ⟨w, hwS⟩
        have hne : (⟨v, hvS⟩ : {x : V // x ∉ S}) ≠ ⟨w, hwS⟩ := fun heq =>
          hwne (congrArg Subtype.val heq).symm
        obtain ⟨z, hz⟩ := hreach.nonempty_neighborSet_left hne
        exact z.2 ((G.mem_neighborFinset v z.1).mpr hz)
      have h2 : 2 ≤ numComponents (deleteVerts G S) :=
        (two_le_numComponents_iff_not_preconnected _).mpr hnotpre
      have hle := ht S h2
      have hScard : S.card = G.degree v := card_neighborFinset_eq_degree G v
      rw [hScard] at hle
      have hc2 : (2 : ℝ) ≤ (numComponents (deleteVerts G S) : ℝ) := by exact_mod_cast h2
      nlinarith

/-- In a noncomplete `t`-tough finite graph, every nonempty independent set `I` satisfies
`t * |I| ≤ |N_G(I) \ I|`. -/
lemma IsTough.indep_extNeighbors_ge {V : Type*} [Fintype V] {G : SimpleGraph V} {t : ℝ}
    (ht : IsTough G t) (hnon : G ≠ ⊤) {I : Finset V} (hI : IsIndepSet G I) (hIne : I.Nonempty) :
    t * (I.card : ℝ) ≤ ((extNeighbors G I).card : ℝ) := by
  classical
  by_cases ht0 : t ≤ 0
  · have hI0 : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
    have hN0 : (0 : ℝ) ≤ ((extNeighbors G I).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  · push Not at ht0
    by_cases hcard1 : I.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hdeg := ht.min_degree_ge hnon v
      have hN : (extNeighbors G {v}).card = G.degree v := by
        rw [extNeighbors_singleton G v, card_neighborFinset_eq_degree]
      rw [Finset.card_singleton, Nat.cast_one, mul_one, hN]
      linarith
    · have hcard2 : 2 ≤ I.card := by
        have hpos : 0 < I.card := Finset.card_pos.mpr hIne
        omega
      let S : Finset V := extNeighbors G I
      have hdisj : Disjoint I S := disjoint_extNeighbors G I
      have hnotS : ∀ x ∈ I, x ∉ S := fun x hx => Finset.disjoint_left.mp hdisj hx
      let φ : {x : V // x ∈ I} → (deleteVerts G S).ConnectedComponent :=
        fun x => (deleteVerts G S).connectedComponentMk ⟨x.1, hnotS x.1 x.2⟩
      have hφ_inj : Function.Injective φ := by
        intro x y hxy
        have hreach : (deleteVerts G S).Reachable ⟨x.1, hnotS x.1 x.2⟩ ⟨y.1, hnotS y.1 y.2⟩ :=
          ConnectedComponent.exact hxy
        by_contra hne
        have hne' : (⟨x.1, hnotS x.1 x.2⟩ : {v : V // v ∉ S}) ≠ ⟨y.1, hnotS y.1 y.2⟩ :=
          fun heq => hne (Subtype.ext (congrArg (Subtype.val : {v : V // v ∉ S} → V) heq))
        obtain ⟨z, hz⟩ := hreach.nonempty_neighborSet_left hne'
        have hzI : z.1 ∉ I := fun hzI => (isIndepSet_iff.mp hI) x.1 x.2 z.1 hzI hz
        exact z.2 (mem_extNeighbors.mpr ⟨hzI, x.1, x.2, hz⟩)
      have hcomp_ge : I.card ≤ numComponents (deleteVerts G S) := by
        have hIcard : Fintype.card {x : V // x ∈ I} = I.card := Fintype.card_coe I
        rw [← hIcard, numComponents, ← Nat.card_eq_fintype_card]
        exact Nat.card_le_card_of_injective φ hφ_inj
      have h2 : 2 ≤ numComponents (deleteVerts G S) := le_trans hcard2 hcomp_ge
      have hle := ht S h2
      have hgeR : (I.card : ℝ) ≤ (numComponents (deleteVerts G S) : ℝ) := by
        exact_mod_cast hcomp_ge
      nlinarith

/-- In a noncomplete `t`-tough finite graph, `α(G) * (t + 1) ≤ |V|`. -/
lemma IsTough.indepNum_le {V : Type*} [Fintype V] {G : SimpleGraph V} {t : ℝ}
    (ht : IsTough G t) (hnon : G ≠ ⊤) :
    (indepNum G : ℝ) * (t + 1) ≤ (Fintype.card V : ℝ) := by
  classical
  obtain ⟨I, hI, hcard⟩ := exists_max_indepSet G
  rw [← hcard]
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · simp
  · have hN := ht.indep_extNeighbors_ge hnon hI hIne
    have hdisj : Disjoint I (extNeighbors G I) := disjoint_extNeighbors G I
    have hunion : I.card + (extNeighbors G I).card ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    have hunionR : (I.card : ℝ) + ((extNeighbors G I).card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hunion
    linarith

/-- Every complete finite graph has a Hamiltonian path between any two distinct vertices. -/
lemma complete_hamiltonPath {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G = ⊤)
    {u v : V} (huv : u ≠ v) :
    IsHamiltonPath G u v := by
  classical
  let rest : Finset V := (Finset.univ.erase u).erase v
  let L : List V := rest.toList
  have hLnodup : L.Nodup := Finset.nodup_toList rest
  have huL : u ∉ L := by simp [L, rest]
  have hvL : v ∉ L := by simp [L, rest]
  let seq : List V := u :: (L ++ [v])
  have hseq_ne : seq ≠ [] := List.cons_ne_nil _ _
  have hseq_nodup : seq.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp [huL, huv]
    · rw [List.nodup_append]
      refine ⟨hLnodup, List.nodup_singleton v, fun x hx y hy => ?_⟩
      rw [List.mem_singleton] at hy
      subst hy
      intro hEq
      exact hvL (hEq ▸ hx)
  have hseq_chain : seq.IsChain G.Adj := by
    subst hG
    have aux : ∀ l : List V, l.Nodup → l.IsChain (⊤ : SimpleGraph V).Adj := by
      intro l
      induction l with
      | nil => intro _; exact List.IsChain.nil
      | cons a t ih =>
        cases t with
        | nil => intro _; exact List.IsChain.singleton a
        | cons b s =>
          intro hnd
          rw [List.nodup_cons] at hnd
          rw [List.isChain_cons_cons]
          refine ⟨?_, ih hnd.2⟩
          change a ≠ b
          intro hEq
          exact hnd.1 (hEq ▸ List.mem_cons_self)
    exact aux seq hseq_nodup
  let res := walkOfChain seq hseq_ne hseq_chain
  have hhead : seq.head hseq_ne = u := rfl
  have hlast : seq.getLast hseq_ne = v := by
    simp [seq]
  let p : G.Walk u v := res.1.copy hhead hlast
  have hpsupp : p.support = seq := by
    rw [Walk.support_copy, res.2]
  refine ⟨p, Walk.IsPath.mk' (hpsupp ▸ hseq_nodup), fun x => ?_⟩
  rw [hpsupp]
  simp only [seq, List.mem_cons, List.mem_append, L, Finset.mem_toList,
    rest, Finset.mem_erase, Finset.mem_univ, and_true]
  by_cases hxu : x = u
  · exact Or.inl hxu
  · by_cases hxv : x = v
    · exact Or.inr (Or.inr (Or.inl hxv))
    · exact Or.inr (Or.inl ⟨hxv, hxu⟩)

/-- Every complete finite graph on at least `3` vertices is Hamilton-connected. -/
lemma complete_hamiltonConnected {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G = ⊤)
    (hcard : 3 ≤ Fintype.card V) :
    IsHamiltonConnected G :=
  ⟨by rw [Nat.card_eq_fintype_card]; exact hcard, fun _ _ huv => complete_hamiltonPath hG huv⟩

/-- Complete graphs on `≥ 3` vertices are Hamilton-connected. -/
lemma IsTough.complete_hamiltonConnected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G = ⊤) (hcard : 3 ≤ Fintype.card V) : IsHamiltonConnected G :=
  SubSqrtToughness.complete_hamiltonConnected hG hcard

/-- If `G` is a noncomplete `(t + 1)`-tough finite graph with `t ≥ 1/2` and `G - {u, v}` is
complete for distinct `u ≠ v`, then `G` has a Hamiltonian `u`-`v` path. -/
lemma IsTough.hamiltonPath_of_deletePair_complete {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : ℝ} (ht : IsTough G (t + 1)) (hnon : G ≠ ⊤)
    (hthalf : (1 / 2 : ℝ) ≤ t) {u v : V} (huv : u ≠ v)
    (hH : deleteVerts G {u, v} = ⊤) :
    IsHamiltonPath G u v := by
  classical
  have hdu : 3 ≤ G.degree u := by
    have h := ht.min_degree_ge hnon u
    have hR : (3 : ℝ) ≤ (G.degree u : ℝ) := by linarith
    exact_mod_cast hR
  have hdv : 3 ≤ G.degree v := by
    have h := ht.min_degree_ge hnon v
    have hR : (3 : ℝ) ≤ (G.degree v : ℝ) := by linarith
    exact_mod_cast hR
  let Nu : Finset V := (G.neighborFinset u).erase v
  let Nv : Finset V := (G.neighborFinset v).erase u
  have hNu : 2 ≤ Nu.card := by
    dsimp only [Nu]
    by_cases hv : v ∈ G.neighborFinset u
    · rw [Finset.card_erase_of_mem hv, card_neighborFinset_eq_degree]
      omega
    · rw [Finset.erase_eq_of_notMem hv, card_neighborFinset_eq_degree]
      omega
  have hNv : 2 ≤ Nv.card := by
    dsimp only [Nv]
    by_cases hu : u ∈ G.neighborFinset v
    · rw [Finset.card_erase_of_mem hu, card_neighborFinset_eq_degree]
      omega
    · rw [Finset.erase_eq_of_notMem hu, card_neighborFinset_eq_degree]
      omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < Nu.card)
  have hNv_sub : 1 ≤ (Nv.erase a).card := by
    by_cases haNv : a ∈ Nv
    · rw [Finset.card_erase_of_mem haNv]; omega
    · rw [Finset.erase_eq_of_notMem haNv]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (Nv.erase a).card)
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hbNv : b ∈ Nv := (Finset.mem_erase.mp hb).2
  have hau : G.Adj u a := (G.mem_neighborFinset u a).mp (Finset.mem_erase.mp ha).2
  have hav : a ≠ v := (Finset.mem_erase.mp ha).1
  have hau_ne : a ≠ u := hau.ne.symm
  have hbv : G.Adj b v := ((G.mem_neighborFinset v b).mp (Finset.mem_erase.mp hbNv).2).symm
  have hbu : b ≠ u := (Finset.mem_erase.mp hbNv).1
  have hbv_ne : b ≠ v := hbv.ne
  have haH : a ∉ ({u, v} : Finset V) := by simp [hau_ne, hav]
  have hbH : b ∉ ({u, v} : Finset V) := by simp [hbu, hbv_ne]
  have habH : (⟨a, haH⟩ : {x : V // x ∉ ({u, v} : Finset V)}) ≠ ⟨b, hbH⟩ :=
    fun heq => hba (congrArg Subtype.val heq).symm
  obtain ⟨pH, hpH_path, hpH_mem⟩ := complete_hamiltonPath hH habH
  let emb : deleteVerts G {u, v} ↪g G := Embedding.induce _
  have hemb_a : emb.toHom ⟨a, haH⟩ = a := rfl
  have hemb_b : emb.toHom ⟨b, hbH⟩ = b := rfl
  let pMid : G.Walk a b := (pH.map emb.toHom).copy hemb_a hemb_b
  have hpMid_supp : pMid.support = pH.support.map emb.toHom := by
    dsimp only [pMid]
    rw [Walk.support_copy, Walk.support_map]
  have hpMid_path : pMid.IsPath :=
    Walk.IsPath.mk' (hpMid_supp ▸ hpH_path.support_nodup.map emb.injective)
  have hu_not_mid : u ∉ pMid.support := by
    rw [hpMid_supp, List.mem_map]
    rintro ⟨x, _, hxu⟩
    change x.1 = u at hxu
    exact x.2 (by simp [hxu])
  have hv_not_mid : v ∉ pMid.support := by
    rw [hpMid_supp, List.mem_map]
    rintro ⟨x, _, hxv⟩
    change x.1 = v at hxv
    exact x.2 (by simp [hxv])
  let p1 : G.Walk u b := Walk.cons hau pMid
  have hp1_path : p1.IsPath := Walk.IsPath.cons hpMid_path hu_not_mid
  have hv_not_p1 : v ∉ p1.support := by
    simp [p1, Walk.support_cons, huv.symm, hv_not_mid]
  let pFull : G.Walk u v := p1.concat hbv
  have hpFull_path : pFull.IsPath := Walk.IsPath.concat hp1_path hv_not_p1 hbv
  refine ⟨pFull, hpFull_path, fun x => ?_⟩
  dsimp only [pFull]
  rw [Walk.support_concat, List.mem_append, List.mem_singleton]
  by_cases hxv : x = v
  · exact Or.inr hxv
  · left
    rw [show p1.support = u :: pMid.support from rfl, List.mem_cons]
    by_cases hxu : x = u
    · exact Or.inl hxu
    · right
      have hxH : x ∉ ({u, v} : Finset V) := by simp [hxu, hxv]
      rw [hpMid_supp, List.mem_map]
      exact ⟨⟨x, hxH⟩, hpH_mem ⟨x, hxH⟩, rfl⟩

end ToughnessLemmas

end SubSqrtToughness
