import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Find
import SubSqrtToughness.Defs
import SubSqrtToughness.Decomposition
import SubSqrtToughness.ReflectionSwitch
import SubSqrtToughness.ClosureAndGallai

/-!
# Local Peeling, Linear Multi-Path Absorbers, Load-Balancing Cascade, and Two-Stage Assembly

Final deterministic assembly module for the Lean 4 formalization of the
`1 + n^{4/11} (ln n)^2` general-graph Hamilton-connectedness theorem.

## Contents
1. Induced-subgraph, component, distance, and absorber utility lemmas (`IsLocalAbsorber`).
2. **Lemma 2.6** (`static_bad_vertex_bound`, `iterative_local_peeling_subset`,
   `iterative_local_peeling`): static bad-vertex bound and iterative local absorber peeling.
3. **Theorem 1.3** (`linear_multiPath_rooted_absorber`): optimal linear-in-`D` multi-path
   rooted absorber via Hall cloning, local peeling, one-shot diameter decomposition, and
   shortest-path locality.
4. **Lemma 3.1** (`greedy_load_balancing_cascade`, `cascade_on_subset`): `r_cas`-round greedy
   load-balancing cascade partitioning `V(H₁) = G_all ⊔ B_ex`.
5. **Theorem 1.1 Assembly** (`TwoStagePartitionCertificate`, `tier2_haxell_matching`,
   `tier1_haxell_matching`, `hamiltonPath_of_twoStageCertificate`,
   `hamiltonConnected_of_twoStageCertificate`, `jHamiltonConnected_of_twoStageCertificate`).
-/

namespace SubSqrtToughness

open SimpleGraph Finset

universe u

/-! ## 1. Induced-Subgraph, Component, Distance, and Absorber Utilities -/

section Utilities

/-- `A` is a local simple absorber for `w` inside `G[U]` with support size `2 ≤ |A| ≤ s_star`
and every `z ∈ A` at distance at most `D_star` from `w` in `G[U]`. -/
def IsLocalAbsorber {V : Type*} (G : SimpleGraph V) (U : Finset V)
    (D_star s_star : ℕ) (w : V) (A : Finset V) : Prop :=
  w ∈ U ∧ A ⊆ U ∧ 2 ≤ A.card ∧ A.card ≤ s_star ∧ Absorber G w A ∧
  ∀ (hw : w ∈ U) (z : V) (hzU : z ∈ U), z ∈ A →
    (G.induce (U : Set V)).dist ⟨w, hw⟩ ⟨z, hzU⟩ ≤ D_star

/-- Isomorphism between a connected component viewed as `C.toSimpleGraph` and `compGraph K Z C`. -/
private def compGraphIso {V : Type*} [Fintype V] (K : SimpleGraph V) (Z : Finset V)
    (C : (deleteVerts K Z).ConnectedComponent) :
    C.toSimpleGraph ≃g compGraph K Z C where
  toEquiv :=
    { toFun := fun x =>
        ⟨x.1.1, mem_compVerts.mpr ⟨x.1.2, (ConnectedComponent.mem_supp_iff _ _).mp x.2⟩⟩
      invFun := fun y =>
        let h := mem_compVerts.mp y.2
        ⟨⟨y.1, h.choose⟩, (ConnectedComponent.mem_supp_iff _ _).mpr h.choose_spec⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  map_rel_iff' := Iff.rfl

/-- Local wrapper transferring `IsRobust` across a graph isomorphism. -/
private lemma robust_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {D f : ℕ}
    (iso : G ≃g H) (h : IsRobust G D f) : IsRobust H D f := by
  intro F hF u v
  let F' : Finset V := F.map iso.symm.toEquiv.toEmbedding
  have hcard : F'.card = F.card := Finset.card_map _
  let e : {x : V // x ∉ F'} ≃ {y : W // y ∉ F} :=
    { toFun := fun x => ⟨iso x.1, by
        intro hy
        exact x.2 (Finset.mem_map.mpr ⟨iso x.1, hy, iso.symm_apply_apply x.1⟩)⟩
      invFun := fun y => ⟨iso.symm y.1, by
        intro hx
        rcases Finset.mem_map.mp hx with ⟨z, hz, hzEq⟩
        exact y.2 (iso.symm.injective hzEq ▸ hz)⟩
      left_inv := fun x => Subtype.ext (iso.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (iso.apply_symm_apply y.1) }
  let iso' : deleteVerts G F' ≃g deleteVerts H F :=
    { toEquiv := e
      map_rel_iff' := fun {_ _} => iso.map_rel_iff }
  obtain ⟨p, hp, hplen⟩ := h F' (hcard.symm ▸ hF) (iso'.symm u) (iso'.symm v)
  let q : (deleteVerts H F).Walk u v :=
    (p.map iso'.toHom).copy (iso'.apply_symm_apply u) (iso'.apply_symm_apply v)
  refine ⟨q, isPath_copy_of_isPath (hp.map iso'.injective) _ _, ?_⟩
  simpa [q] using hplen

/-- Every graph on at most `k` vertices is `k`-near-bipartite. -/
private lemma isNearBipartite_of_card_le {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hcard : Fintype.card V ≤ k) : IsNearBipartite G k := by
  refine ⟨Finset.univ, by simpa using hcard, ?_⟩
  refine ⟨fun _ => true, fun u _ _ => ?_⟩
  exact (u.2 (Finset.mem_univ u.1)).elim

/-- Selecting one representative from each connected component of `deleteVerts K Z` gives an
independent set in `K`, hence `numComponents (deleteVerts K Z) ≤ indepNum K`. -/
lemma numComponents_deleteVerts_le_indepNum {V : Type*} [Fintype V]
    (K : SimpleGraph V) (Z : Finset V) :
    numComponents (deleteVerts K Z) ≤ indepNum K := by
  classical
  let _ : Fintype (deleteVerts K Z).ConnectedComponent := Fintype.ofFinite _
  let rep : (deleteVerts K Z).ConnectedComponent → V := fun C => C.out.1
  have hrep_inj : Function.Injective rep := by
    intro C₁ C₂ hEq
    have hout : C₁.out = C₂.out := Subtype.ext hEq
    rw [← C₁.out_eq, ← C₂.out_eq, hout]
  let I : Finset V := Finset.univ.image rep
  have hI_indep : IsIndepSet K I := by
    rw [isIndepSet_iff]
    intro u hu v hv hadj
    rcases Finset.mem_image.mp hu with ⟨C₁, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨C₂, _, rfl⟩
    have hadj' : (deleteVerts K Z).Adj C₁.out C₂.out := hadj
    have hEq : C₁ = C₂ := by
      rw [← C₁.out_eq, ← C₂.out_eq]
      exact ConnectedComponent.sound hadj'.reachable
    subst hEq
    exact (deleteVerts K Z).loopless.irrefl C₁.out hadj'
  calc numComponents (deleteVerts K Z)
      = Fintype.card (deleteVerts K Z).ConnectedComponent := numComponents_eq_fintype_card _
    _ = I.card := by rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ]
    _ ≤ indepNum K := card_le_indepNum hI_indep

/-- Independence number is monotone with respect to induced subgraphs. -/
lemma indepNum_induce_mono {V : Type*} [Finite V] (G : SimpleGraph V) {S T : Set V}
    (hST : S ⊆ T) : indepNum (G.induce S) ≤ indepNum (G.induce T) := by
  obtain ⟨I, hI, hcard⟩ := exists_max_indepSet (G.induce S)
  let f : {v : V // v ∈ S} ↪ {v : V // v ∈ T} :=
    ⟨fun x => ⟨x.1, hST x.2⟩, fun _ _ hxy => Subtype.ext (Subtype.mk.inj hxy)⟩
  let I' : Finset {v : V // v ∈ T} := I.map f
  have hI' : IsIndepSet (G.induce T) I' := by
    rw [isIndepSet_iff] at hI ⊢
    intro u hu v hv
    rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
    rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
    exact hI u' hu' v' hv'
  calc indepNum (G.induce S) = I.card := hcard.symm
    _ = I'.card := (Finset.card_map _).symm
    _ ≤ indepNum (G.induce T) := card_le_indepNum hI'

/-- Lift a walk in `G` whose support lies in a set `U` into `G.induce U`, preserving support. -/
private def liftWalkToInduce {V : Type*} {G : SimpleGraph V} {U : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ U),
      {q : (G.induce U).Walk ⟨a, hp a p.start_mem_support⟩ ⟨b, hp b p.end_mem_support⟩ //
        q.support.map Subtype.val = p.support}
  | _, _, Walk.nil, _ => ⟨Walk.nil, rfl⟩
  | a, _, @Walk.cons _ _ _ c _ hadj p', hp =>
    let hp' : ∀ x ∈ p'.support, x ∈ U := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    let recRes := liftWalkToInduce p' hp'
    let hadj' : (G.induce U).Adj
        ⟨a, hp a (Walk.cons hadj p').start_mem_support⟩
        ⟨c, hp' c p'.start_mem_support⟩ := hadj
    ⟨Walk.cons hadj' recRes.1, by
      change a :: recRes.1.support.map Subtype.val = a :: p'.support
      rw [recRes.2]⟩

/-- An absorber in `G` whose root and support both lie inside `U` induces an absorber in
`G.induce U`. -/
lemma Absorber.to_induce {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {w : V} (hw : w ∈ U) {A : Finset V} (hAU : A ⊆ U)
    (habs : Absorber G w A) :
    Absorber (G.induce (U : Set V)) ⟨w, hw⟩
      (Finset.univ.filter (fun x : {v : V // v ∈ U} => x.1 ∈ A)) := by
  rcases habs with ⟨hwA, a, b, haA, hbA, hab, ⟨P, hP, hPsupp⟩, ⟨Pw, hPw, hPwsupp⟩⟩
  have hPU : ∀ x ∈ P.support, x ∈ (U : Set V) := fun x hx => hAU ((hPsupp x).mp hx)
  have hPwU : ∀ x ∈ Pw.support, x ∈ (U : Set V) := by
    intro x hx
    rcases (hPwsupp x).mp hx with rfl | hxA
    · exact hw
    · exact hAU hxA
  let resP := liftWalkToInduce P hPU
  let resPw := liftWalkToInduce Pw hPwU
  let a' : {v : V // v ∈ U} := ⟨a, hAU haA⟩
  let b' : {v : V // v ∈ U} := ⟨b, hAU hbA⟩
  let P' : (G.induce (U : Set V)).Walk a' b' := resP.1.copy (Subtype.ext rfl) (Subtype.ext rfl)
  let Pw' : (G.induce (U : Set V)).Walk a' b' := resPw.1.copy (Subtype.ext rfl) (Subtype.ext rfl)
  have hP'_map : P'.support.map Subtype.val = P.support := by
    dsimp only [P']; rw [Walk.support_copy, resP.2]
  have hPw'_map : Pw'.support.map Subtype.val = Pw.support := by
    dsimp only [Pw']; rw [Walk.support_copy, resPw.2]
  have hP'_path : P'.IsPath :=
    Walk.IsPath.mk' (List.Nodup.of_map Subtype.val (hP'_map.symm ▸ hP.support_nodup))
  have hPw'_path : Pw'.IsPath :=
    Walk.IsPath.mk' (List.Nodup.of_map Subtype.val (hPw'_map.symm ▸ hPw.support_nodup))
  refine ⟨by simp [hwA], a', b', by simp [a', haA], by simp [b', hbA],
    fun h => hab (congrArg Subtype.val h), ⟨P', hP'_path, ?_⟩, ⟨Pw', hPw'_path, ?_⟩⟩
  · intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hPsupp x.1, ← hP'_map, List.mem_map]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy⟩
  · intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Subtype.ext_iff, ← hPwsupp x.1, ← hPw'_map, List.mem_map]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy⟩

/-- Every vertex in an absorber support for `w` is reachable from `w`. -/
lemma Absorber.reachable_of_mem {V : Type*} {G : SimpleGraph V} {w : V} {A : Finset V}
    (h : Absorber G w A) {z : V} (hz : z ∈ A) : G.Reachable w z := by
  classical
  rcases h with ⟨_, a, b, _, _, _, _, ⟨Pw, _, hPwsupp⟩⟩
  have hwP : w ∈ Pw.support := (hPwsupp w).mpr (Or.inl rfl)
  have hzP : z ∈ Pw.support := (hPwsupp z).mpr (Or.inr hz)
  exact (Pw.takeUntil w hwP).reachable.symm.trans (Pw.takeUntil z hzP).reachable

/-- Triangle inequality for graph distance on reachable triples (without requiring global
connectivity). -/
lemma dist_triangle_of_reachable {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Reachable x y) (hyz : G.Reachable y z) :
    G.dist x z ≤ G.dist x y + G.dist y z := by
  obtain ⟨p₁, hp₁⟩ := hxy.exists_walk_length_eq_dist
  obtain ⟨p₂, hp₂⟩ := hyz.exists_walk_length_eq_dist
  calc G.dist x z ≤ (p₁.append p₂).length := SimpleGraph.dist_le _
    _ = p₁.length + p₂.length := Walk.length_append p₁ p₂
    _ = G.dist x y + G.dist y z := by rw [hp₁, hp₂]

/-- Graph embeddings preserve reachability and do not increase distances. -/
lemma reachable_and_dist_map_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {u v : V} (hreach : G.Reachable u v) :
    H.Reachable (f u) (f v) ∧ H.dist (f u) (f v) ≤ G.dist u v := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  let q : H.Walk (f u) (f v) := p.map f.toHom
  refine ⟨q.reachable, ?_⟩
  calc H.dist (f u) (f v) ≤ q.length := SimpleGraph.dist_le q
    _ = p.length := Walk.length_map _ _
    _ = G.dist u v := hp

/-- Subwalk between any two vertex positions `a ≤ b ≤ p.length` along a walk `p`. -/
private lemma exists_walk_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u w : V} (p : G.Walk u w) (a b : ℕ), a ≤ b → b ≤ p.length →
      ∃ q : G.Walk (p.getVert a) (p.getVert b), q.length = b - a
  | _, _, Walk.nil, a, b, hab, hblen => by
    have ha0 : a = 0 := by simp at hblen; omega
    have hb0 : b = 0 := by simp at hblen; omega
    subst ha0; subst hb0
    exact ⟨Walk.nil, rfl⟩
  | _, _, Walk.cons hadj p', a, b, hab, hblen => by
    cases a with
    | zero =>
      cases b with
      | zero => exact ⟨Walk.nil, rfl⟩
      | succ b' =>
        simp only [Walk.length_cons] at hblen
        obtain ⟨q, hqlen⟩ := exists_walk_getVert p' 0 b' (Nat.zero_le _) (by omega)
        let q' : G.Walk _ (p'.getVert b') := q.copy p'.getVert_zero rfl
        refine ⟨Walk.cons hadj q', ?_⟩
        change q'.length + 1 = b' + 1 - 0
        have hlen : q'.length = b' := by
          dsimp only [q']
          rw [Walk.length_copy, hqlen]
          omega
        omega
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [Walk.length_cons] at hblen
        obtain ⟨q, hqlen⟩ := exists_walk_getVert p' a' b' (by omega) (by omega)
        exact ⟨q, by simpa [Nat.succ_sub_succ] using hqlen⟩

/-- Geodesic distance formula along a shortest path: vertices at positions `i` and `j` have
exact graph distance `(i - j) + (j - i) = |i - j|`. -/
lemma shortest_walk_dist_getVert {V : Type*} {G : SimpleGraph V} {u w : V}
    (p : G.Walk u w) (hshort : p.length = G.dist u w)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.Reachable (p.getVert i) (p.getVert j) ∧
    G.dist (p.getVert i) (p.getVert j) = (i - j) + (j - i) := by
  have hle_case : ∀ a b : ℕ, a ≤ b → b ≤ p.length →
      G.Reachable (p.getVert a) (p.getVert b) ∧ G.dist (p.getVert a) (p.getVert b) = b - a := by
    intro a b hab hblen
    obtain ⟨q0a, hq0a⟩ := exists_walk_getVert p 0 a (Nat.zero_le _) (le_trans hab hblen)
    obtain ⟨qab, hqab⟩ := exists_walk_getVert p a b hab hblen
    obtain ⟨qbl, hqbl⟩ := exists_walk_getVert p b p.length hblen le_rfl
    have hd0a : G.dist (p.getVert 0) (p.getVert a) ≤ a := by
      calc G.dist (p.getVert 0) (p.getVert a) ≤ q0a.length := SimpleGraph.dist_le q0a
        _ = a := by simpa using hq0a
    have hdab : G.dist (p.getVert a) (p.getVert b) ≤ b - a := by
      calc G.dist (p.getVert a) (p.getVert b) ≤ qab.length := SimpleGraph.dist_le qab
        _ = b - a := hqab
    have hdbl : G.dist (p.getVert b) (p.getVert p.length) ≤ p.length - b := by
      calc G.dist (p.getVert b) (p.getVert p.length) ≤ qbl.length := SimpleGraph.dist_le qbl
        _ = p.length - b := hqbl
    have htri1 := dist_triangle_of_reachable q0a.reachable qab.reachable
    have htri2 := dist_triangle_of_reachable (q0a.reachable.trans qab.reachable) qbl.reachable
    have hfull : G.dist (p.getVert 0) (p.getVert p.length) = p.length := by
      rw [p.getVert_zero, p.getVert_length, hshort]
    refine ⟨qab.reachable, by omega⟩
  rcases le_total i j with hij | hji
  · obtain ⟨hr, hd⟩ := hle_case i j hij hj
    exact ⟨hr, by omega⟩
  · obtain ⟨hr, hd⟩ := hle_case j i hji hi
    refine ⟨hr.symm, ?_⟩
    rw [SimpleGraph.dist_comm]
    omega

/-- Elementary logarithm inequalities for `n ≥ 5` and `D_* ≥ 36 ln n ln ln n`. -/
private lemma log_bounds_of_thirtySix {n D_star : ℕ} (hn : 5 ≤ n)
    (hD : 36 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (D_star : ℝ)) :
    (3 / 2 : ℝ) < Real.log (n : ℝ) ∧
    (1 / 3 : ℝ) ≤ Real.log (Real.log (n : ℝ)) ∧
    30 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (D_star : ℝ) ∧
    12 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / (D_star : ℝ) ≤ 1 / 3 ∧
    18 ≤ D_star := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hpow : Real.exp (3 : ℝ) < (25 : ℝ) := by
    have h3 : Real.exp (3 : ℝ) = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have hcub : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he he_pos.le (by decide)
    linarith [show (2.7182818286 : ℝ) ^ 3 < 25 by norm_num]
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt : Real.exp (3 : ℝ) < (n : ℝ) ^ 2 := lt_of_lt_of_le hpow (by nlinarith)
  have hlogn : (3 / 2 : ℝ) < Real.log (n : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 3) hlt
    rw [Real.log_exp, Real.log_pow] at h
    push_cast at h
    linarith
  have hloglog : (1 / 3 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
    have hneg : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
    have hexp_pos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
    have hmul : (2 / 3 : ℝ) * Real.exp (1 / 3 : ℝ) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hneg hexp_pos.le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    have hle : Real.exp (1 / 3 : ℝ) ≤ Real.log (n : ℝ) := by linarith
    have h := Real.log_le_log hexp_pos hle
    rwa [Real.log_exp] at h
  have hprod_pos : 0 < Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by nlinarith
  have hD18R : (18 : ℝ) < (D_star : ℝ) := by nlinarith
  have hD18 : 18 ≤ D_star := by
    have : 18 < D_star := by exact_mod_cast hD18R
    omega
  have hDpos : (0 : ℝ) < (D_star : ℝ) := by exact_mod_cast (show 0 < D_star by omega)
  refine ⟨hlogn, hloglog, by nlinarith, ?_, hD18⟩
  rw [div_le_iff₀ hDpos]
  linarith

end Utilities

/-! ## 2. Lemma 2.6 — Static Bad-Vertex Bound and Iterative Local Peeling -/

section Peeling

/-- Unified core bound for Lemma 2.6(1) and Lemma 2.6(2)(a): if every nonempty subset `T ⊆ S`
contains a vertex `w ∈ T` and a superset `U_now ⊇ T` with a forbidden set `F_w` (`w ∉ F_w`,
`|F_w| ≤ f₀`) preventing any local simple absorber for `w` of size `≤ s_*` within distance `D_*`
in `G[U_now \ F_w]`, then `|S| ≤ 5 * f₀ * indepNum (G[S])`. -/
private lemma peeling_core_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (n D_star f₀ : ℕ)
    (hn : 5 ≤ n) (hScard : S.card ≤ n)
    (hD_star : 36 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (D_star : ℝ))
    (hf₀ : 100 * (D_star + 2) ^ 2 ≤ f₀)
    (hbad : ∀ T : Finset V, T ⊆ S → T.Nonempty →
      ∃ (w : V) (U_now F_w : Finset V),
        w ∈ T ∧ T ⊆ U_now ∧ w ∉ F_w ∧ F_w.card ≤ f₀ ∧
        ∀ A : Finset V, ¬ IsLocalAbsorber G (U_now \ F_w) D_star (100 * (D_star + 2) ^ 2) w A) :
    S.card ≤ 5 * f₀ * indepNum (G.induce (S : Set V)) := by
  classical
  set s_star : ℕ := 100 * (D_star + 2) ^ 2
  have hs_star_ge : 400 ≤ s_star := by
    have := expand_absorber_budget D_star
    omega
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · obtain ⟨_, _, hD30, hlayer_third, hD18⟩ := log_bounds_of_thirtySix hn hD_star
    let H_S : SimpleGraph {v : V // v ∈ S} := G.induce (S : Set V)
    have hHS_card : Fintype.card {v : V // v ∈ S} ≤ n := by
      simpa [Fintype.card_coe] using hScard
    obtain ⟨v₀, hv₀⟩ := hSne
    have hne : Nonempty {x : {v : V // v ∈ S} // x ∉ (∅ : Finset _)} :=
      ⟨⟨⟨v₀, hv₀⟩, Finset.notMem_empty _⟩⟩
    obtain ⟨Z, _, hZrob, hM1, hZcost⟩ :=
      exists_robust_decomp_potential H_S ∅ n D_star (f₀ + s_star) hn hHS_card hne hD30
    let _ : Fintype (deleteVerts H_S Z).ConnectedComponent := Fintype.ofFinite _
    -- Claim: every component of `H_S - Z` is `(f₀ + 3)`-near-bipartite
    have hall_near : ∀ C : (deleteVerts H_S Z).ConnectedComponent,
        IsNearBipartite (compGraph H_S Z C) (f₀ + 3) := by
      intro C
      by_contra hnotnear
      let J := compGraph H_S Z C
      have hJrob : IsRobust J D_star (f₀ + s_star) :=
        robust_of_iso (compGraphIso H_S Z C) (hZrob C)
      have hJcard_ge : f₀ + 4 ≤ (compVerts H_S Z C).card := by
        by_contra hlt
        apply hnotnear
        exact isNearBipartite_of_card_le
          (by simpa [Fintype.card_coe] using (show (compVerts H_S Z C).card ≤ f₀ + 3 by omega))
      -- Lift component vertex set to `T ⊆ S`
      let embS : {v : V // v ∈ S} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      let T : Finset V := (compVerts H_S Z C).map embS
      have hTsub : T ⊆ S := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
        exact y.2
      have hTne : T.Nonempty := by
        have hpos : 0 < T.card := by rw [Finset.card_map]; omega
        exact Finset.card_pos.mp hpos
      obtain ⟨w, U_now, F_w, hwT, hTU, hwF, hFw_card, hno_abs⟩ := hbad T hTsub hTne
      rcases Finset.mem_map.mp hwT with ⟨wS, hwC, rfl⟩
      let wJ : {x : {v : V // v ∈ S} // x ∈ compVerts H_S Z C} := ⟨wS, hwC⟩
      -- Restrict `F_w` to `J`
      let F' : Finset {x : {v : V // v ∈ S} // x ∈ compVerts H_S Z C} :=
        Finset.univ.filter (fun x => x.1.1 ∈ F_w)
      have hF'_card : F'.card ≤ f₀ := by
        have hsub_img : F'.image (fun x => x.1.1) ⊆ F_w := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
          exact (Finset.mem_filter.mp hx).2
        have hinj : Function.Injective
            (fun x : {y : {v : V // v ∈ S} // y ∈ compVerts H_S Z C} => x.1.1) :=
          fun _ _ hxy => Subtype.ext (Subtype.ext hxy)
        calc F'.card = (F'.image (fun x => x.1.1)).card :=
              (Finset.card_image_of_injective F' hinj).symm
          _ ≤ F_w.card := Finset.card_le_card hsub_img
          _ ≤ f₀ := hFw_card
      have hwF' : wJ ∉ F' := by
        simp only [F', Finset.mem_filter, Finset.mem_univ, true_and]
        exact hwF
      let J' := deleteVerts J F'
      let w' : {x : {y : {v : V // v ∈ S} // y ∈ compVerts H_S Z C} // x ∉ F'} := ⟨wJ, hwF'⟩
      have hJ'rob : IsRobust J' D_star s_star := by
        have h1 := hJrob.of_deleteVerts F' (by omega : F'.card ≤ f₀ + s_star)
        exact h1.mono_f (by omega)
      -- Show `w'` has at least 2 distinct neighbors in `J'`
      have hdeg2 : 2 ≤ (J'.neighborFinset w').card := by
        by_contra hlt2
        let F_deg : Finset {x : {v : V // v ∈ S} // x ∈ compVerts H_S Z C} :=
          F' ∪ (J'.neighborFinset w').image Subtype.val
        have hFdeg_le : F_deg.card ≤ f₀ + 1 := by
          have h1 : F_deg.card ≤ F'.card + ((J'.neighborFinset w').image Subtype.val).card :=
            Finset.card_union_le F' _
          have h2 : ((J'.neighborFinset w').image Subtype.val).card ≤ (J'.neighborFinset w').card :=
            Finset.card_image_le
          omega
        have hFdeg_card : F_deg.card ≤ f₀ + s_star := by omega
        have hw_not_Fdeg : wJ ∉ F_deg := by
          simp only [F_deg, Finset.mem_union, Finset.mem_image, mem_neighborFinset]
          rintro (h1 | ⟨u, hu, huEq⟩)
          · exact hwF' h1
          · have huw : u = w' := Subtype.ext huEq
            exact J'.loopless.irrefl w' (huw ▸ hu)
        have hcard_ins : (insert wJ F_deg).card <
            Fintype.card {x : {v : V // v ∈ S} // x ∈ compVerts H_S Z C} := by
          have h1 := Finset.card_insert_le wJ F_deg
          rw [Fintype.card_coe]
          omega
        have hex_other : ∃ z : {x : {v : V // v ∈ S} // x ∈ compVerts H_S Z C},
            z ∉ insert wJ F_deg := by
          by_contra hall
          push Not at hall
          have huniv : Finset.univ ⊆ insert wJ F_deg := fun z _ => hall z
          have hle := Finset.card_le_card huniv
          rw [Finset.card_univ] at hle
          omega
        rcases hex_other with ⟨zJ, hz_not⟩
        have hzw : zJ ≠ wJ := fun h => hz_not (h ▸ Finset.mem_insert_self _ _)
        have hzFdeg : zJ ∉ F_deg := fun h => hz_not (Finset.mem_insert_of_mem h)
        obtain ⟨p, _, _⟩ := hJrob F_deg hFdeg_card ⟨wJ, hw_not_Fdeg⟩ ⟨zJ, hzFdeg⟩
        cases p with
        | nil => exact hzw rfl
        | @cons _ y _ hadj _ =>
          have hyF' : y.1 ∉ F' := fun h => y.2 (Finset.mem_union_left _ h)
          have hadj' : J'.Adj w' ⟨y.1, hyF'⟩ := hadj
          exact y.2 (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨y.1, hyF'⟩, (J'.mem_neighborFinset w' _).mpr hadj', rfl⟩))
      obtain ⟨x', hx', y', hy', hxy'⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (J'.neighborFinset w').card)
      have hwx' : J'.Adj w' x' := (J'.mem_neighborFinset w' x').mp hx'
      have hwy' : J'.Adj w' y' := (J'.mem_neighborFinset w' y').mp hy'
      -- Show `J' - {w', x', y'}` is nonbipartite
      have hnb : ¬ IsBipartite (deleteVerts J' {w', x', y'}) := by
        intro hbip
        apply hnotnear
        let U_J : Finset {x : {v : V // v ∈ S} // x ∈ compVerts H_S Z C} :=
          F' ∪ ({w', x', y'} : Finset _).image Subtype.val
        have hUJ_card : U_J.card ≤ f₀ + 3 := by
          have h1 : U_J.card ≤ F'.card + (({w', x', y'} : Finset _).image Subtype.val).card :=
            Finset.card_union_le F' _
          have h2 : (({w', x', y'} : Finset _).image Subtype.val).card ≤
              ({w', x', y'} : Finset _).card := Finset.card_image_le
          have h3 := Finset.card_insert_le w' ({x', y'} : Finset _)
          have h4 := Finset.card_insert_le x' ({y'} : Finset _)
          simp only [Finset.card_singleton] at h4
          omega
        let e : {a : {b // b ∉ F'} // a ∉ ({w', x', y'} : Finset _)} ≃ {b // b ∉ U_J} :=
          { toFun := fun a => ⟨a.1.1, by
              intro hmem
              rcases Finset.mem_union.mp hmem with h1 | h2
              · exact a.1.2 h1
              · rcases Finset.mem_image.mp h2 with ⟨z, hz, hzEq⟩
                exact a.2 (Subtype.ext hzEq ▸ hz)⟩
            invFun := fun b =>
              ⟨⟨b.1, fun h1 => b.2 (Finset.mem_union_left _ h1)⟩,
                fun h2 => b.2 (Finset.mem_union_right _
                  (Finset.mem_image_of_mem Subtype.val h2))⟩
            left_inv := fun _ => by ext; rfl
            right_inv := fun _ => by ext; rfl }
        let iso : deleteVerts J' {w', x', y'} ≃g deleteVerts J U_J :=
          { toEquiv := e, map_rel_iff' := Iff.rfl }
        exact ⟨U_J, hUJ_card, hbip.of_iso iso⟩
      -- Apply local reflection-switch absorber inside `J'`
      obtain ⟨A', hA'_ge2, hA'_card, hA'_abs, hA'_dist⟩ :=
        local_reflection_absorber (by omega : 1 ≤ D_star) hJ'rob hwx' hwy' hxy' hnb
      -- Embed `J'` into `G.induce ((U_now \ F_w : Finset V) : Set V)` and `G`
      let UF : Finset V := U_now \ F_w
      have hmem_UF : ∀ u : {x : {y : {v : V // v ∈ S} // y ∈ compVerts H_S Z C} // x ∉ F'},
          u.1.1.1 ∈ UF := by
        intro u
        refine Finset.mem_sdiff.mpr ⟨hTU (Finset.mem_map_of_mem embS u.1.2), ?_⟩
        intro huF
        exact u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huF⟩)
      let embUF : J' ↪g G.induce (UF : Set V) :=
        { toFun := fun u => ⟨u.1.1.1, hmem_UF u⟩
          inj' := fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
          map_rel_iff' := Iff.rfl }
      let embG : J' ↪g G :=
        { toFun := fun u => u.1.1.1
          inj' := fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h))
          map_rel_iff' := Iff.rfl }
      let A : Finset V := A'.map embG.toEmbedding
      have hA_local : IsLocalAbsorber G UF D_star s_star wS.1 A := by
        refine ⟨hmem_UF w', ?_, by simpa [A] using hA'_ge2, by simpa [A] using hA'_card,
          hA'_abs.map_embedding embG, ?_⟩
        · intro z hz
          rcases Finset.mem_map.mp hz with ⟨u, _, rfl⟩
          exact hmem_UF u
        · intro hwUF z hzUF hzA
          rcases Finset.mem_map.mp hzA with ⟨u, huA', rfl⟩
          have hreach := hA'_abs.reachable_of_mem huA'
          have hd := (reachable_and_dist_map_le embUF hreach).2
          exact le_trans hd (hA'_dist u huA')
      exact hno_abs A hA_local
    -- Sum sizes of `Z` and all `(f₀ + 3)`-near-bipartite components
    have hnear_sum :
        ((Finset.univ : Finset (deleteVerts H_S Z).ConnectedComponent).biUnion
          (compVerts H_S Z)).card ≤
          (f₀ + 3) * numComponents (deleteVerts H_S Z) + 2 * indepNum H_S := by
      have h := card_nearBipartite_comps_le H_S Z (f₀ + 3) Finset.univ (fun C _ => hall_near C)
      rwa [Finset.card_univ, ← numComponents_eq_fintype_card] at h
    have hcover : (Finset.univ : Finset {v : V // v ∈ S}) ⊆
        Z ∪ (Finset.univ : Finset (deleteVerts H_S Z).ConnectedComponent).biUnion
          (compVerts H_S Z) := by
      intro x _
      by_cases hxZ : x ∈ Z
      · exact Finset.mem_union_left _ hxZ
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨(deleteVerts H_S Z).connectedComponentMk ⟨x, hxZ⟩,
            Finset.mem_univ _, mem_compVerts.mpr ⟨hxZ, rfl⟩⟩)
    have hScard_le : S.card ≤ Z.card +
        ((Finset.univ : Finset (deleteVerts H_S Z).ConnectedComponent).biUnion
          (compVerts H_S Z)).card := by
      have h1 := Finset.card_le_card hcover
      have h2 := Finset.card_union_le Z
        ((Finset.univ : Finset (deleteVerts H_S Z).ConnectedComponent).biUnion (compVerts H_S Z))
      rw [Finset.card_univ, Fintype.card_coe] at h1
      omega
    have hM_le_alpha : numComponents (deleteVerts H_S Z) ≤ indepNum H_S :=
      numComponents_deleteVerts_le_indepNum H_S Z
    have hZcost' : (Z.card : ℝ) ≤
        ((f₀ : ℝ) + (s_star : ℝ)) * (numComponents (deleteVerts H_S Z) : ℝ) +
          (1 / 3 : ℝ) * (S.card : ℝ) := by
      simp only [Finset.card_empty, Nat.cast_zero, zero_add, Fintype.card_coe] at hZcost
      have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      have hlayer : 12 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / (D_star : ℝ) *
          (S.card : ℝ) ≤ (1 / 3 : ℝ) * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_right hlayer_third hS0
      have hf0 : (0 : ℝ) ≤ (f₀ : ℝ) + (s_star : ℝ) := by positivity
      have hstep : ((f₀ : ℝ) + (s_star : ℝ)) * ((numComponents (deleteVerts H_S Z) : ℝ) - 1) ≤
          ((f₀ : ℝ) + (s_star : ℝ)) * (numComponents (deleteVerts H_S Z) : ℝ) := by
        linarith only [hf0]
      push_cast at hZcost
      linarith only [hZcost, hlayer, hstep]
    have hScard_leR : (S.card : ℝ) ≤ (Z.card : ℝ) +
        ((f₀ : ℝ) + 3) * (numComponents (deleteVerts H_S Z) : ℝ) + 2 * (indepNum H_S : ℝ) := by
      have hnat : S.card ≤
          Z.card + ((f₀ + 3) * numComponents (deleteVerts H_S Z) + 2 * indepNum H_S) :=
        le_trans hScard_le (Nat.add_le_add_left hnear_sum Z.card)
      have hR : (S.card : ℝ) ≤
          ((Z.card + ((f₀ + 3) * numComponents (deleteVerts H_S Z) + 2 * indepNum H_S) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hR
      linarith only [hR]
    have hM_leR : (numComponents (deleteVerts H_S Z) : ℝ) ≤ (indepNum H_S : ℝ) := by
      exact_mod_cast hM_le_alpha
    have hs_le_f0 : (s_star : ℝ) ≤ (f₀ : ℝ) := by exact_mod_cast hf₀
    have hf0_ge15 : (15 : ℝ) ≤ (f₀ : ℝ) := by exact_mod_cast (show 15 ≤ f₀ by omega)
    have halpha0 : (0 : ℝ) ≤ (indepNum H_S : ℝ) := Nat.cast_nonneg _
    have hM0 : (0 : ℝ) ≤ (numComponents (deleteVerts H_S Z) : ℝ) := Nat.cast_nonneg _
    have hstep1 : ((f₀ : ℝ) + (s_star : ℝ) + ((f₀ : ℝ) + 3)) *
        (numComponents (deleteVerts H_S Z) : ℝ) ≤ (3 * (f₀ : ℝ) + 3) * (indepNum H_S : ℝ) := by
      calc ((f₀ : ℝ) + (s_star : ℝ) + ((f₀ : ℝ) + 3)) * (numComponents (deleteVerts H_S Z) : ℝ)
          ≤ (3 * (f₀ : ℝ) + 3) * (numComponents (deleteVerts H_S Z) : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hs_le_f0]) hM0
        _ ≤ (3 * (f₀ : ℝ) + 3) * (indepNum H_S : ℝ) :=
            mul_le_mul_of_nonneg_left hM_leR (by linarith only [hf0_ge15])
    have hstep2 : (2 / 3 : ℝ) * (S.card : ℝ) ≤ (3 * (f₀ : ℝ) + 5) * (indepNum H_S : ℝ) := by
      linarith only [hZcost', hScard_leR, hstep1]
    have hstep3 : (9 / 2 * (f₀ : ℝ) + 15 / 2) * (indepNum H_S : ℝ) ≤
        5 * (f₀ : ℝ) * (indepNum H_S : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hf0_ge15]) halpha0
    have hfinalR : (S.card : ℝ) ≤ ((5 * f₀ * indepNum H_S : ℕ) : ℝ) := by
      push_cast
      linarith only [hstep2, hstep3]
    exact_mod_cast hfinalR

/-- **Lemma 2.6(1) — Static Bad-Vertex Bound:**
If every `w ∈ S` has a forbidden set `F_w ⊆ S.erase w` of size at most `f₀` (`f₀ ≥ s_*`)
such that `G[S] - F_w` contains no simple absorber for `w` of size at most `s_*`, then
`|S| ≤ 5 * f₀ * α(G[S])`. -/
theorem static_bad_vertex_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (n D_star f₀ : ℕ)
    (hn : 5 ≤ n) (hScard : S.card ≤ n)
    (hD_star : 36 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (D_star : ℝ))
    (hf₀ : 100 * (D_star + 2) ^ 2 ≤ f₀)
    (hbad : ∀ w ∈ S, ∃ F_w : Finset V, F_w ⊆ S.erase w ∧ F_w.card ≤ f₀ ∧
      ∀ A : Finset V, A ⊆ S \ F_w → A.card ≤ 100 * (D_star + 2) ^ 2 → ¬ Absorber G w A) :
    S.card ≤ 5 * f₀ * indepNum (G.induce (S : Set V)) := by
  refine peeling_core_bound G S n D_star f₀ hn hScard hD_star hf₀ ?_
  intro T hTS hTne
  obtain ⟨w, hwT⟩ := hTne
  obtain ⟨F_w, hFw_sub, hFw_card, hno⟩ := hbad w (hTS hwT)
  refine ⟨w, S, F_w, hwT, hTS, fun hwF => (Finset.mem_erase.mp (hFw_sub hwF)).1 rfl, hFw_card, ?_⟩
  intro A hloc
  exact hno A hloc.2.1 hloc.2.2.2.1 hloc.2.2.2.2.1

/-- Helper: inductive local peeling on an arbitrary subset `U ⊆ univ`, recording the removal
order as a duplicate-free list. -/
private lemma iterative_local_peeling_list {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D_star f₀ : ℕ) :
    ∀ (k : ℕ) (U : Finset V), U.card = k →
      ∃ L : List V,
        L.Nodup ∧
        (∀ x ∈ L, x ∈ U) ∧
        (let U_good := U \ L.toFinset
         ∀ w ∈ U_good, ∀ F : Finset V, F ⊆ U_good.erase w → F.card ≤ f₀ →
           ∃ A : Finset V, IsLocalAbsorber G (U_good \ F) D_star (100 * (D_star + 2) ^ 2) w A) ∧
        (∀ (i : ℕ) (hi : i < L.length),
          let U_i := U \ (L.take i).toFinset
          ∃ F_w : Finset V,
            F_w ⊆ U_i.erase L[i] ∧ F_w.card ≤ f₀ ∧
            ∀ A : Finset V,
              ¬ IsLocalAbsorber G (U_i \ F_w) D_star (100 * (D_star + 2) ^ 2) L[i] A) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U hk
    by_cases hgood : ∀ w ∈ U, ∀ F : Finset V, F ⊆ U.erase w → F.card ≤ f₀ →
        ∃ A : Finset V, IsLocalAbsorber G (U \ F) D_star (100 * (D_star + 2) ^ 2) w A
    · refine ⟨[], List.nodup_nil, by simp, ?_, fun i hi => by simp at hi⟩
      simpa only [List.toFinset_nil, Finset.sdiff_empty] using hgood
    · push Not at hgood
      rcases hgood with ⟨w, hwU, F_w, hFw_sub, hFw_card, hno⟩
      let U' := U.erase w
      have hU'lt : U'.card < k := by
        rw [← hk]; exact Finset.card_erase_lt_of_mem hwU
      obtain ⟨L', hL'_nd, hL'_mem, hL'_good, hL'_peel⟩ := ih U'.card hU'lt U' rfl
      have hw_not_L' : w ∉ L' := fun h => (Finset.mem_erase.mp (hL'_mem w h)).1 rfl
      have hnd : (w :: L').Nodup := List.nodup_cons.mpr ⟨hw_not_L', hL'_nd⟩
      have hmem : ∀ x ∈ w :: L', x ∈ U := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hwU
        · exact (Finset.mem_erase.mp (hL'_mem x hx')).2
      have hsdiff_eq : U \ (w :: L').toFinset = U' \ L'.toFinset := by
        ext x
        simp only [U', List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_erase, not_or]
        tauto
      refine ⟨w :: L', hnd, hmem, ?_, ?_⟩
      · simpa only [hsdiff_eq] using hL'_good
      · intro i hi
        cases i with
        | zero =>
          simp only [List.take_zero, List.toFinset_nil, Finset.sdiff_empty, List.getElem_cons_zero]
          exact ⟨F_w, hFw_sub, hFw_card, hno⟩
        | succ j =>
          simp only [List.length_cons] at hi
          have hj : j < L'.length := by omega
          have htake_eq : U \ ((w :: L').take (j + 1)).toFinset = U' \ (L'.take j).toFinset := by
            ext x
            simp only [U', List.take_succ_cons, List.toFinset_cons, Finset.mem_sdiff,
              Finset.mem_insert, Finset.mem_erase, not_or]
            tauto
          simpa only [List.getElem_cons_succ, htake_eq] using hL'_peel j hj

/-- **Lemma 2.6(2) — Subset Iterative Local Peeling:**
Peels a subset `U₀` down to `U_good := U₀ \ B_loc` (`B_loc ⊆ U₀`) with
`|B_loc| ≤ 5 * f₀ * α(G[U₀])`, such that every `w ∈ U_good` and every forbidden set
`F ⊆ U_good.erase w` (`|F| ≤ f₀`) admits a local simple absorber `A` for `w` inside
`G[U_good \ F]` of size `2 ≤ |A| ≤ s_*` lying within distance `D_*` of `w`. -/
theorem iterative_local_peeling_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U₀ : Finset V) (n D_star f₀ : ℕ)
    (hn : 5 ≤ n) (hU₀card : U₀.card ≤ n)
    (hD_star : 36 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (D_star : ℝ))
    (hf₀ : 100 * (D_star + 2) ^ 2 ≤ f₀) :
    ∃ B_loc : Finset V,
      B_loc ⊆ U₀ ∧
      B_loc.card ≤ 5 * f₀ * indepNum (G.induce (U₀ : Set V)) ∧
      let U_good := U₀ \ B_loc
      ∀ w ∈ U_good, ∀ F : Finset V, F ⊆ U_good.erase w → F.card ≤ f₀ →
        ∃ A : Finset V, IsLocalAbsorber G (U_good \ F) D_star (100 * (D_star + 2) ^ 2) w A := by
  classical
  obtain ⟨L, _, hL_mem, hL_good, hL_peel⟩ :=
    iterative_local_peeling_list G D_star f₀ U₀.card U₀ rfl
  let B_loc : Finset V := L.toFinset
  have hB_sub : B_loc ⊆ U₀ := fun x hx => hL_mem x (List.mem_toFinset.mp hx)
  have hB_card_le_n : B_loc.card ≤ n := le_trans (Finset.card_le_card hB_sub) hU₀card
  have hB_bound : B_loc.card ≤ 5 * f₀ * indepNum (G.induce (B_loc : Set V)) := by
    refine peeling_core_bound G B_loc n D_star f₀ hn hB_card_le_n hD_star hf₀ ?_
    intro T hTB hTne
    have hex : ∃ i : ℕ, ∃ hi : i < L.length, L[i] ∈ T := by
      obtain ⟨x, hxT⟩ := hTne
      have hxL : x ∈ L := List.mem_toFinset.mp (hTB hxT)
      rcases List.mem_iff_getElem.mp hxL with ⟨i, hi, rfl⟩
      exact ⟨i, hi, hxT⟩
    let i₀ : ℕ := Nat.find hex
    obtain ⟨hi₀, hLi₀T⟩ := Nat.find_spec hex
    let U_i := U₀ \ (L.take i₀).toFinset
    have hT_sub_Ui : T ⊆ U_i := by
      intro x hxT
      have hxL : x ∈ L := List.mem_toFinset.mp (hTB hxT)
      refine Finset.mem_sdiff.mpr ⟨hL_mem x hxL, ?_⟩
      intro hxTake
      rw [List.mem_toFinset] at hxTake
      rcases List.mem_iff_getElem.mp hxTake with ⟨j, hj, rfl⟩
      have hj_lt_i₀ : j < i₀ := by simp only [List.length_take] at hj; omega
      have hget : (L.take i₀)[j] = L[j] := List.getElem_take
      rw [hget] at hxT
      exact Nat.find_min hex hj_lt_i₀ ⟨by omega, hxT⟩
    obtain ⟨F_w, hFw_sub, hFw_card, hno⟩ := hL_peel i₀ hi₀
    exact ⟨L[i₀], U_i, F_w, hLi₀T, hT_sub_Ui,
      fun hmem => (Finset.mem_erase.mp (hFw_sub hmem)).1 rfl, hFw_card, hno⟩
  have hmono : indepNum (G.induce (B_loc : Set V)) ≤ indepNum (G.induce (U₀ : Set V)) :=
    indepNum_induce_mono G (Finset.coe_subset.mpr hB_sub)
  refine ⟨B_loc, hB_sub, le_trans hB_bound (Nat.mul_le_mul_left _ hmono), hL_good⟩

/-- **Lemma 2.6(2) — Full-Graph Iterative Local Peeling:**
Specialization of `iterative_local_peeling_subset` to `U₀ = Finset.univ`. -/
theorem iterative_local_peeling {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n D_star f₀ : ℕ)
    (hn : 5 ≤ n) (hcard : Fintype.card V ≤ n)
    (hD_star : 36 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (D_star : ℝ))
    (hf₀ : 100 * (D_star + 2) ^ 2 ≤ f₀) :
    ∃ B_loc : Finset V,
      B_loc.card ≤ 5 * f₀ * indepNum G ∧
      let U_good := Finset.univ \ B_loc
      ∀ w ∈ U_good, ∀ F : Finset V, F ⊆ U_good.erase w → F.card ≤ f₀ →
        ∃ A : Finset V, IsLocalAbsorber G (U_good \ F) D_star (100 * (D_star + 2) ^ 2) w A := by
  obtain ⟨B_loc, _, hBcard, hgood⟩ :=
    iterative_local_peeling_subset G Finset.univ n D_star f₀ hn (by simpa using hcard) hD_star hf₀
  have hind : indepNum (G.induce ((Finset.univ : Finset V) : Set V)) ≤ indepNum G :=
    indepNum_induce_le G _
  exact ⟨B_loc, le_trans hBcard (Nat.mul_le_mul_left _ hind), hgood⟩

end Peeling

/-! ## 3. Theorem 1.3 — Optimal Linear-in-`D` Multi-Path Rooted Absorber -/

section LinearMultiPathAbsorber

/-- Sequential construction of pairwise disjoint local absorbers along a shortest path `P'`
using shortest-path locality (`|F_j| ≤ 2 * D_* + 2 * D_* * s_* ≤ 10 * D_* * s_*`). -/
private lemma exists_disjoint_local_absorbers_along_geodesic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U_good : Finset V) (D_star : ℕ)
    (hpeel : ∀ w ∈ U_good, ∀ F : Finset V, F ⊆ U_good.erase w →
      F.card ≤ 10 * D_star * (100 * (D_star + 2) ^ 2) →
      ∃ A : Finset V, IsLocalAbsorber G (U_good \ F) D_star (100 * (D_star + 2) ^ 2) w A)
    {a₀ b₀ : {v : V // v ∈ U_good}}
    (P' : (G.induce (U_good : Set V)).Walk a₀ b₀)
    (hP'_short : P'.length = (G.induce (U_good : Set V)).dist a₀ b₀) :
    let L : ℕ := P'.length + 1
    let v : Fin L → {x : V // x ∈ U_good} := fun i => P'.getVert i.val
    let P'_verts : Finset V := Finset.univ.image (fun i : Fin L => (v i).1)
    ∀ (m : ℕ) (hm : m ≤ L),
      ∃ A : Fin m → Finset V,
        (∀ r : Fin m, A r ⊆ U_good) ∧
        (∀ r : Fin m, 2 ≤ (A r).card ∧ (A r).card ≤ 100 * (D_star + 2) ^ 2) ∧
        (∀ r : Fin m, Absorber G (v ⟨r.val, by omega⟩).1 (A r)) ∧
        (∀ r : Fin m, Disjoint (A r) P'_verts) ∧
        (∀ (r : Fin m) (z : V) (hzU : z ∈ U_good), z ∈ A r →
          (G.induce (U_good : Set V)).Reachable (v ⟨r.val, by omega⟩) ⟨z, hzU⟩ ∧
          (G.induce (U_good : Set V)).dist (v ⟨r.val, by omega⟩) ⟨z, hzU⟩ ≤ D_star) ∧
        Pairwise (fun r₁ r₂ => Disjoint (A r₁) (A r₂)) := by
  classical
  set s_star : ℕ := 100 * (D_star + 2) ^ 2
  have hs_pos : 1 ≤ s_star := by have := expand_absorber_budget D_star; omega
  let H := G.induce (U_good : Set V)
  intro L v P'_verts m
  induction m with
  | zero =>
    intro _
    exact ⟨fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun r => Fin.elim0 r,
      fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
  | succ m ih =>
    intro hm
    obtain ⟨A_prev, hprev_sub, hprev_card, hprev_abs, hprev_disjP, hprev_dist, hprev_pw⟩ :=
      ih (by omega)
    let vm : {x : V // x ∈ U_good} := v ⟨m, by omega⟩
    let F_all : Finset V := (P'_verts.erase vm.1) ∪ Finset.univ.biUnion A_prev
    let B_ball : Finset V :=
      U_good.filter (fun z => ∃ hz : z ∈ U_good, H.Reachable vm ⟨z, hz⟩ ∧ H.dist vm ⟨z, hz⟩ ≤ D_star)
    let F_m : Finset V := F_all ∩ B_ball
    have hvm_in_P : vm.1 ∈ P'_verts :=
      Finset.mem_image.mpr ⟨⟨m, by omega⟩, Finset.mem_univ _, rfl⟩
    have hvm_not_Fall : vm.1 ∉ F_all := by
      simp only [F_all, Finset.mem_union, Finset.mem_erase, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      rintro (⟨hne, _⟩ | ⟨r, hr⟩)
      · exact hne rfl
      · exact Finset.disjoint_left.mp (hprev_disjP r) hr hvm_in_P
    have hFm_sub : F_m ⊆ U_good.erase vm.1 := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzFall, hzB⟩
      refine Finset.mem_erase.mpr ⟨fun hEq => hvm_not_Fall (hEq ▸ hzFall),
        (Finset.mem_filter.mp hzB).1⟩
    -- Part 1: at most `2 * D_star` other vertices of `P'` lie in `B_ball`
    have hpart1 : ((P'_verts.erase vm.1) ∩ B_ball).card ≤ 2 * D_star := by
      let idxSet : Finset ℕ := (Finset.Icc (m - D_star) (m + D_star)).erase m
      have hidx_card : idxSet.card ≤ 2 * D_star := by
        have hm_in : m ∈ Finset.Icc (m - D_star) (m + D_star) :=
          Finset.mem_Icc.mpr ⟨Nat.sub_le _ _, Nat.le_add_right _ _⟩
        dsimp only [idxSet]
        rw [Finset.card_erase_of_mem hm_in, Nat.card_Icc]
        omega
      let φ : ℕ → V := fun i => if h : i < L then (v ⟨i, h⟩).1 else vm.1
      have hsub_img : (P'_verts.erase vm.1) ∩ B_ball ⊆ idxSet.image φ := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzP, hzB⟩
        rcases Finset.mem_erase.mp hzP with ⟨hzne, hzP'⟩
        rcases Finset.mem_image.mp hzP' with ⟨i, _, rfl⟩
        rcases (Finset.mem_filter.mp hzB).2 with ⟨hzU, _, hdist⟩
        have hgeo := (shortest_walk_dist_getVert P' hP'_short (by omega : m ≤ P'.length)
          (by omega : i.val ≤ P'.length)).2
        have hEq_sub : (⟨(v i).1, hzU⟩ : {x : V // x ∈ U_good}) = v i := Subtype.ext rfl
        rw [hEq_sub] at hdist
        change H.dist vm (v i) = (m - i.val) + (i.val - m) at hgeo
        have hne_i : i.val ≠ m := fun h => hzne (by
          have : i = ⟨m, by omega⟩ := Fin.ext h
          rw [this])
        have hdist_le : (m - i.val) + (i.val - m) ≤ D_star := hgeo ▸ hdist
        have hi_mem : i.val ∈ idxSet :=
          Finset.mem_erase.mpr ⟨hne_i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        exact Finset.mem_image.mpr ⟨i.val, hi_mem, by simp [φ, i.isLt]⟩
      exact le_trans (Finset.card_le_card hsub_img) (le_trans Finset.card_image_le hidx_card)
    -- Part 2: at most `2 * D_star` earlier supports `A_prev r` meet `B_ball`
    have hpart2 : ((Finset.univ.biUnion A_prev) ∩ B_ball).card ≤ 2 * D_star * s_star := by
      let hitIdx : Finset (Fin m) :=
        Finset.univ.filter (fun r : Fin m => (A_prev r ∩ B_ball).Nonempty)
      have hsub_union : (Finset.univ.biUnion A_prev) ∩ B_ball ⊆ hitIdx.biUnion A_prev := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzA, hzB⟩
        rcases Finset.mem_biUnion.mp hzA with ⟨r, _, hzr⟩
        refine Finset.mem_biUnion.mpr ⟨r, ?_, hzr⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, Finset.mem_inter.mpr ⟨hzr, hzB⟩⟩⟩
      have hhit_card : hitIdx.card ≤ 2 * D_star := by
        have hsub_Ico : hitIdx.image Fin.val ⊆ Finset.Ico (m - 2 * D_star) m := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
          obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hr).2
          rcases Finset.mem_inter.mp hz with ⟨hzr, hzB⟩
          rcases (Finset.mem_filter.mp hzB).2 with ⟨hzU, hrm_z, hdm_z⟩
          obtain ⟨hrr_z, hdr_z⟩ := hprev_dist r z hzU hzr
          have hdm_z' : (G.induce (U_good : Set V)).dist vm ⟨z, hzU⟩ ≤ D_star := hdm_z
          have htri := dist_triangle_of_reachable hrr_z hrm_z.symm
          rw [SimpleGraph.dist_comm (u := ⟨z, hzU⟩) (v := vm)] at htri
          have hgeo := (shortest_walk_dist_getVert P' hP'_short (by omega : r.val ≤ P'.length)
            (by omega : m ≤ P'.length)).2
          change (G.induce (U_good : Set V)).dist (v ⟨r.val, by omega⟩) vm =
            (r.val - m) + (m - r.val) at hgeo
          have hdist_le : (r.val - m) + (m - r.val) ≤ 2 * D_star := by omega
          exact Finset.mem_Ico.mpr ⟨by omega, r.isLt⟩
        calc hitIdx.card = (hitIdx.image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.Ico (m - 2 * D_star) m).card := Finset.card_le_card hsub_Ico
          _ = m - (m - 2 * D_star) := Nat.card_Ico _ _
          _ ≤ 2 * D_star := by omega
      calc ((Finset.univ.biUnion A_prev) ∩ B_ball).card
          ≤ (hitIdx.biUnion A_prev).card := Finset.card_le_card hsub_union
        _ ≤ ∑ r ∈ hitIdx, (A_prev r).card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ hitIdx, s_star := Finset.sum_le_sum fun r _ => (hprev_card r).2
        _ = hitIdx.card * s_star := by simp
        _ ≤ 2 * D_star * s_star := Nat.mul_le_mul_right s_star hhit_card
    have hFm_card : F_m.card ≤ 10 * D_star * s_star := by
      have hsplit : F_m = ((P'_verts.erase vm.1) ∩ B_ball) ∪ ((Finset.univ.biUnion A_prev) ∩ B_ball) :=
        Finset.union_inter_distrib_right _ _ _
      have hu := Finset.card_union_le ((P'_verts.erase vm.1) ∩ B_ball)
        ((Finset.univ.biUnion A_prev) ∩ B_ball)
      rw [← hsplit] at hu
      have h1 : 2 * D_star ≤ 2 * D_star * s_star := Nat.le_mul_of_pos_right _ hs_pos
      have h2 : 4 * (D_star * s_star) ≤ 10 * (D_star * s_star) :=
        Nat.mul_le_mul_right _ (by omega)
      have hmul1 : 2 * D_star * s_star = 2 * (D_star * s_star) := Nat.mul_assoc _ _ _
      have hmul2 : 10 * D_star * s_star = 10 * (D_star * s_star) := Nat.mul_assoc _ _ _
      omega
    obtain ⟨A_m, hAm_loc⟩ := hpeel vm.1 vm.2 F_m hFm_sub hFm_card
    rcases hAm_loc with ⟨hwUF, hAm_sub_UF, hAm_ge2, hAm_le, hAm_abs, hAm_dist⟩
    have hAm_Ugood : A_m ⊆ U_good := hAm_sub_UF.trans Finset.sdiff_subset
    have hAm_dist_H : ∀ (z : V) (hzU : z ∈ U_good), z ∈ A_m →
        H.Reachable vm ⟨z, hzU⟩ ∧ H.dist vm ⟨z, hzU⟩ ≤ D_star := by
      intro z hzU hz
      let UF : Finset V := U_good \ F_m
      have hUF_sub : UF ⊆ U_good := Finset.sdiff_subset
      let emb : G.induce (UF : Set V) ↪g H :=
        { toFun := fun x => ⟨x.1, hUF_sub x.2⟩
          inj' := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
          map_rel_iff' := Iff.rfl }
      have hAm_ind := hAm_abs.to_induce hwUF hAm_sub_UF
      have hz_in_sub : (⟨z, hAm_sub_UF hz⟩ : {x : V // x ∈ UF}) ∈
          Finset.univ.filter (fun x : {x : V // x ∈ UF} => x.1 ∈ A_m) := by
        simp [hz]
      have hreach_UF := hAm_ind.reachable_of_mem hz_in_sub
      obtain ⟨hrH, hdH⟩ := reachable_and_dist_map_le emb hreach_UF
      exact ⟨hrH, le_trans hdH (hAm_dist hwUF z (hAm_sub_UF hz) hz)⟩
    have hAm_in_B : A_m ⊆ B_ball := fun z hz =>
      Finset.mem_filter.mpr ⟨hAm_Ugood hz, hAm_Ugood hz, hAm_dist_H z (hAm_Ugood hz) hz⟩
    have hAm_disj_Fall : Disjoint A_m F_all := by
      rw [Finset.disjoint_left]
      intro z hzA hzF
      have hzFm : z ∈ F_m := Finset.mem_inter.mpr ⟨hzF, hAm_in_B hzA⟩
      exact (Finset.mem_sdiff.mp (hAm_sub_UF hzA)).2 hzFm
    have hAm_disj_P : Disjoint A_m P'_verts := by
      rw [Finset.disjoint_left]
      intro z hzA hzP
      by_cases hEq : z = vm.1
      · exact hAm_abs.1 (hEq ▸ hzA)
      · exact Finset.disjoint_left.mp hAm_disj_Fall hzA
          (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hEq, hzP⟩))
    let A : Fin (m + 1) → Finset V := Fin.lastCases A_m A_prev
    refine ⟨A, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r
      induction r using Fin.lastCases with
      | last => simpa [A] using hAm_Ugood
      | cast j => simpa [A] using hprev_sub j
    · intro r
      induction r using Fin.lastCases with
      | last => simpa [A] using And.intro hAm_ge2 hAm_le
      | cast j => simpa [A] using hprev_card j
    · intro r
      induction r using Fin.lastCases with
      | last => simpa [A, vm] using hAm_abs
      | cast j => simpa [A] using hprev_abs j
    · intro r
      induction r using Fin.lastCases with
      | last => simpa [A] using hAm_disj_P
      | cast j => simpa [A] using hprev_disjP j
    · intro r z hzU hz
      induction r using Fin.lastCases with
      | last =>
        simp only [A, Fin.lastCases_last] at hz
        simpa [vm] using hAm_dist_H z hzU hz
      | cast j =>
        simp only [A, Fin.lastCases_castSucc] at hz
        simpa using hprev_dist j z hzU hz
    · intro r₁ r₂ hne
      induction r₁ using Fin.lastCases with
      | last =>
        induction r₂ using Fin.lastCases with
        | last => exact (hne rfl).elim
        | cast j₂ =>
          simp only [A, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact hAm_disj_Fall.mono_right (Finset.subset_union_right.trans'
            (Finset.subset_biUnion_of_mem A_prev (Finset.mem_univ j₂)))
      | cast j₁ =>
        induction r₂ using Fin.lastCases with
        | last =>
          simp only [A, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact (hAm_disj_Fall.mono_right (Finset.subset_union_right.trans'
            (Finset.subset_biUnion_of_mem A_prev (Finset.mem_univ j₁)))).symm
        | cast j₂ =>
          simp only [A, Fin.lastCases_castSucc]
          exact hprev_pw (fun h => hne (congrArg Fin.castSucc h))

/-- Helper for Theorem 1.3: in the independent-`X` branch, produces `U_good ⊆ K \ (W ∪ X)`,
the peeling guarantee on `U_good`, distinct `x, y ∈ X`, distinct `a₀, b₀ ∈ U_good` adjacent to
`x, y`, and a shortest path `P'` from `a₀` to `b₀` in `G[U_good]` of length `1 ≤ P'.length ≤ D`. -/
private lemma exists_geodesic_in_peeled_host {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (K W X : Finset V) (T : ℝ)
    (n D D_star r₀ : ℕ)
    (hWK : W ⊆ K)
    (hXsub : X ⊆ K \ W)
    (hXindep : IsIndepSet G X)
    (hX2 : 2 ≤ X.card)
    (hTough : IsTough (G.induce (K : Set V)) T)
    (hr₀ : (r₀ : ℝ) ≤ T)
    (hn : 5 ≤ n)
    (hKcard : K.card ≤ n)
    (hD_star : 36 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (D_star : ℝ))
    (hD : 8 * Real.log (n : ℝ) ≤ (D : ℝ))
    (hbudget :
      2 * ((W.card : ℝ) + (X.card : ℝ) +
        (5 * (10 * D_star * (100 * (D_star + 2) ^ 2)) : ℝ) *
          (indepNum (G.induce (K : Set V)) : ℝ) +
        6 * Real.log (n : ℝ) / (D : ℝ) * (K.card : ℝ)) <
      (X.card : ℝ) * (r₀ : ℝ)) :
    ∃ (U_good : Finset V),
      U_good ⊆ K \ (W ∪ X) ∧
      (∀ v ∈ U_good, ∀ F : Finset V, F ⊆ U_good.erase v →
        F.card ≤ 10 * D_star * (100 * (D_star + 2) ^ 2) →
        ∃ A : Finset V, IsLocalAbsorber G (U_good \ F) D_star (100 * (D_star + 2) ^ 2) v A) ∧
      ∃ (x y : V) (a₀ b₀ : {v : V // v ∈ U_good})
        (P' : (G.induce (U_good : Set V)).Walk a₀ b₀),
        x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ G.Adj x a₀.1 ∧ G.Adj y b₀.1 ∧
        P'.IsPath ∧ P'.length = (G.induce (U_good : Set V)).dist a₀ b₀ ∧
        1 ≤ P'.length ∧ P'.length ≤ D := by
  classical
  set s_star : ℕ := 100 * (D_star + 2) ^ 2
  set f_loc : ℕ := 10 * D_star * s_star
  obtain ⟨_, _, _, _, hD18⟩ := log_bounds_of_thirtySix hn hD_star
  have hfloc_R : (5 * f_loc : ℝ) = 5 * (10 * (D_star : ℝ) * (100 * ((D_star : ℝ) + 2) ^ 2)) := by
    dsimp only [f_loc, s_star]; push_cast; ring
  have hbudget_floc :
      2 * ((W.card : ℝ) + (X.card : ℝ) +
        (5 * f_loc : ℝ) * (indepNum (G.induce (K : Set V)) : ℝ) +
        6 * Real.log (n : ℝ) / (D : ℝ) * (K.card : ℝ)) <
      (X.card : ℝ) * (r₀ : ℝ) := by
    rw [hfloc_R]; exact hbudget
  let K_graph := G.induce (K : Set V)
  let X_K : Finset {v : V // v ∈ K} := Finset.univ.filter (fun x => x.1 ∈ X)
  have hXK_card : X_K.card = X.card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro x hx
      exact ⟨⟨x, (Finset.mem_sdiff.mp (hXsub hx)).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hXK_indep : IsIndepSet K_graph X_K := by
    rw [isIndepSet_iff] at hXindep ⊢
    intro x hx y hy
    exact hXindep x.1 (Finset.mem_filter.mp hx).2 y.1 (Finset.mem_filter.mp hy).2
  -- Hall cloning in `K_graph`
  obtain ⟨B_K, hBK_card, hBK_adj, hBK_disj⟩ :=
    exists_disjoint_neighborSets_of_isTough hTough hXK_indep (by omega : 2 ≤ X_K.card) hr₀
  let B : V → Finset V := fun x =>
    if hx : x ∈ K then (B_K ⟨x, hx⟩).image Subtype.val else ∅
  have hB_card : ∀ x ∈ X, (B x).card = r₀ := by
    intro x hx
    have hxK : x ∈ K := (Finset.mem_sdiff.mp (hXsub hx)).1
    simp only [B, hxK, ↓reduceDIte]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact hBK_card ⟨x, hxK⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  have hB_sub_K : ∀ x ∈ X, B x ⊆ K := by
    intro x hx v hv
    have hxK : x ∈ K := (Finset.mem_sdiff.mp (hXsub hx)).1
    simp only [B, hxK, ↓reduceDIte, Finset.mem_image] at hv
    rcases hv with ⟨u, _, rfl⟩
    exact u.2
  have hB_adj : ∀ x ∈ X, ∀ v ∈ B x, G.Adj x v := by
    intro x hx v hv
    have hxK : x ∈ K := (Finset.mem_sdiff.mp (hXsub hx)).1
    simp only [B, hxK, ↓reduceDIte, Finset.mem_image] at hv
    rcases hv with ⟨u, hu, rfl⟩
    exact hBK_adj ⟨x, hxK⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩) u hu
  have hB_disj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (B x) (B y) := by
    intro x hx y hy hxy
    have hxK : x ∈ K := (Finset.mem_sdiff.mp (hXsub hx)).1
    have hyK : y ∈ K := (Finset.mem_sdiff.mp (hXsub hy)).1
    simp only [B, hxK, hyK, ↓reduceDIte]
    rw [Finset.disjoint_left]
    intro v hvx hvy
    rcases Finset.mem_image.mp hvx with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hvy with ⟨u₂, hu₂, huEq⟩
    have hu : u₂ = u₁ := Subtype.ext huEq
    have hneK : (⟨x, hxK⟩ : {v : V // v ∈ K}) ≠ ⟨y, hyK⟩ :=
      fun h => hxy (congrArg Subtype.val h)
    exact Finset.disjoint_left.mp
      (hBK_disj _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
        _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩) hneK) hu₁ (hu ▸ hu₂)
  let B_all : Finset V := X.biUnion B
  have hBall_card : B_all.card = X.card * r₀ := by
    rw [Finset.card_biUnion (fun x hx y hy hne => hB_disj x hx y hy hne)]
    calc ∑ x ∈ X, (B x).card = ∑ _x ∈ X, r₀ := Finset.sum_congr rfl hB_card
      _ = X.card * r₀ := by simp
  have hBall_sub_K : B_all ⊆ K := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨x, hx, hvx⟩
    exact hB_sub_K x hx hvx
  -- Iterative local peeling on `U₀ = K \ (W ∪ X)`
  let U₀ : Finset V := K \ (W ∪ X)
  have hU₀_sub_K : U₀ ⊆ K := Finset.sdiff_subset
  have hU₀_card : U₀.card ≤ n := le_trans (Finset.card_le_card hU₀_sub_K) hKcard
  have hfloc_ge : s_star ≤ f_loc := by
    dsimp only [f_loc]
    exact Nat.le_mul_of_pos_left s_star (by omega : 0 < 10 * D_star)
  obtain ⟨B_loc, hBloc_sub, hBloc_card, hpeel_good⟩ :=
    iterative_local_peeling_subset G U₀ n D_star f_loc hn hU₀_card hD_star hfloc_ge
  have hBloc_le_K : B_loc.card ≤ 5 * f_loc * indepNum (G.induce (K : Set V)) :=
    le_trans hBloc_card
      (Nat.mul_le_mul_left _ (indepNum_induce_mono G (Finset.coe_subset.mpr hU₀_sub_K)))
  let U_good : Finset V := U₀ \ B_loc
  -- 1-shot plain-diameter decomposition on `K` with `Z₀ = W ∪ X ∪ B_loc`
  let Z₀ : Finset V := W ∪ X ∪ B_loc
  have hZ₀_sub_K : Z₀ ⊆ K := by
    intro v hv
    rcases Finset.mem_union.mp hv with hWX | hBl
    · rcases Finset.mem_union.mp hWX with hW | hX
      · exact hWK hW
      · exact (Finset.mem_sdiff.mp (hXsub hX)).1
    · exact hU₀_sub_K (hBloc_sub hBl)
  have hZ₀_card_le : Z₀.card ≤ W.card + X.card + 5 * f_loc * indepNum (G.induce (K : Set V)) := by
    have h1 : Z₀.card ≤ (W ∪ X).card + B_loc.card := Finset.card_union_le (W ∪ X) B_loc
    have h2 : (W ∪ X).card ≤ W.card + X.card := Finset.card_union_le W X
    omega
  have hZ₀R : (Z₀.card : ℝ) ≤
      (W.card : ℝ) + (X.card : ℝ) +
        (5 * f_loc : ℝ) * (indepNum (G.induce (K : Set V)) : ℝ) := by
    have hR : (Z₀.card : ℝ) ≤
        ((W.card + X.card + 5 * f_loc * indepNum (G.induce (K : Set V)) : ℕ) : ℝ) := by
      exact_mod_cast hZ₀_card_le
    push_cast at hR
    linarith only [hR]
  have hZ₀_lt_Ball : Z₀.card < B_all.card := by
    have hlayer0 : 0 ≤ 6 * Real.log (n : ℝ) / (D : ℝ) * (K.card : ℝ) := by positivity
    have hZ₀_nonneg : (0 : ℝ) ≤ (Z₀.card : ℝ) := Nat.cast_nonneg _
    have hltR : (Z₀.card : ℝ) < ((X.card * r₀ : ℕ) : ℝ) := by
      push_cast; linarith only [hZ₀R, hbudget_floc, hlayer0, hZ₀_nonneg]
    rw [hBall_card]
    exact_mod_cast hltR
  let Z₀_K : Finset {v : V // v ∈ K} := Finset.univ.filter (fun x => x.1 ∈ Z₀)
  have hZ₀K_card : Z₀_K.card = Z₀.card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro v hv; exact ⟨⟨v, hZ₀_sub_K hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hne_Z₀ : Nonempty {x : {v : V // v ∈ K} // x ∉ Z₀_K} := by
    have hex : (B_all \ Z₀).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hEmpty
      have hsub : B_all ⊆ Z₀ := Finset.sdiff_eq_empty_iff_subset.mp hEmpty
      have := Finset.card_le_card hsub
      omega
    obtain ⟨v, hv⟩ := hex
    rcases Finset.mem_sdiff.mp hv with ⟨hvB, hvZ⟩
    exact ⟨⟨⟨v, hBall_sub_K hvB⟩, by simp [Z₀_K, hvZ]⟩⟩
  have hK_fintype : Fintype.card {v : V // v ∈ (K : Set V)} = K.card := Fintype.card_coe K
  obtain ⟨Z_K, hZ₀_sub_ZK, hne_ZK, hZK_rob, hZK_cost⟩ :=
    exists_plain_diam_decomp K_graph Z₀_K n D (by omega)
      (hK_fintype.symm ▸ hKcard) hne_Z₀ hD
  let Z : Finset V := Z_K.image Subtype.val
  have hZ_card : Z.card = Z_K.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hZ_bound : 2 * (Z.card : ℝ) < (X.card : ℝ) * (r₀ : ℝ) := by
    rw [hZ_card]
    rw [hZ₀K_card, hK_fintype] at hZK_cost
    linarith only [hZK_cost, hZ₀R, hbudget_floc]
  -- Find a component `C` of `K_graph - Z_K` meeting two distinct `B x`, `B y`
  let _ : Fintype (deleteVerts K_graph Z_K).ConnectedComponent := Fintype.ofFinite _
  have hM_ge1 : 1 ≤ numComponents (deleteVerts K_graph Z_K) :=
    (one_le_numComponents_iff_nonempty _).mpr hne_ZK
  have hex_pair : ∃ (C : (deleteVerts K_graph Z_K).ConnectedComponent) (x y : V)
      (a₀ b₀ : {v : V // v ∈ K}),
      x ∈ X ∧ y ∈ X ∧ x ≠ y ∧
      a₀ ∈ compVerts K_graph Z_K C ∧ b₀ ∈ compVerts K_graph Z_K C ∧
      a₀.1 ∈ B x ∧ b₀.1 ∈ B y := by
    by_contra hno
    push Not at hno
    let compMarks : (deleteVerts K_graph Z_K).ConnectedComponent → Finset V := fun C =>
      B_all ∩ (compVerts K_graph Z_K C).image Subtype.val
    have hcomp_marks : ∀ C : (deleteVerts K_graph Z_K).ConnectedComponent,
        (compMarks C).card ≤ r₀ := by
      intro C
      by_cases hex1 : ∃ x ∈ X, (B x ∩ (compVerts K_graph Z_K C).image Subtype.val).Nonempty
      · rcases hex1 with ⟨x, hxX, a, ha⟩
        rcases Finset.mem_inter.mp ha with ⟨haBx, haC⟩
        rcases Finset.mem_image.mp haC with ⟨aK, haKC, rfl⟩
        have hsub_Bx : compMarks C ⊆ B x := by
          intro v hv
          rcases Finset.mem_inter.mp hv with ⟨hvBall, hvC⟩
          rcases Finset.mem_biUnion.mp hvBall with ⟨y, hyX, hvBy⟩
          rcases Finset.mem_image.mp hvC with ⟨vK, hvKC, rfl⟩
          by_cases hxy : x = y
          · exact hxy ▸ hvBy
          · exact (hno C x y aK vK hxX hyX hxy haKC hvKC haBx hvBy).elim
        calc (compMarks C).card ≤ (B x).card := Finset.card_le_card hsub_Bx
          _ = r₀ := hB_card x hxX
      · push Not at hex1
        have hempty : compMarks C = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          rcases Finset.mem_inter.mp hv with ⟨hvBall, hvC⟩
          rcases Finset.mem_biUnion.mp hvBall with ⟨x, hxX, hvBx⟩
          have := hex1 x hxX
          rw [Finset.eq_empty_iff_forall_notMem] at this
          exact this v (Finset.mem_inter.mpr ⟨hvBx, hvC⟩)
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
    have hBall_cover : B_all ⊆ Z ∪ Finset.univ.biUnion compMarks := by
      intro v hv
      have hvK : v ∈ K := hBall_sub_K hv
      by_cases hvZ : (⟨v, hvK⟩ : {u : V // u ∈ K}) ∈ Z_K
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨v, hvK⟩, hvZ, rfl⟩)
      · refine Finset.mem_union_right _ ?_
        let C := (deleteVerts K_graph Z_K).connectedComponentMk ⟨⟨v, hvK⟩, hvZ⟩
        refine Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hv, ?_⟩⟩
        exact Finset.mem_image.mpr ⟨⟨v, hvK⟩, mem_compVerts.mpr ⟨hvZ, rfl⟩, rfl⟩
    have hBall_le : B_all.card ≤ Z.card + numComponents (deleteVerts K_graph Z_K) * r₀ := by
      have h1 := Finset.card_le_card hBall_cover
      have h2 := Finset.card_union_le Z (Finset.univ.biUnion compMarks)
      have h3 : (Finset.univ.biUnion compMarks).card ≤
          numComponents (deleteVerts K_graph Z_K) * r₀ := by
        calc (Finset.univ.biUnion compMarks).card
            ≤ ∑ C : (deleteVerts K_graph Z_K).ConnectedComponent, (compMarks C).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _C : (deleteVerts K_graph Z_K).ConnectedComponent, r₀ :=
              Finset.sum_le_sum fun C _ => hcomp_marks C
          _ = Fintype.card (deleteVerts K_graph Z_K).ConnectedComponent * r₀ := by simp
          _ = numComponents (deleteVerts K_graph Z_K) * r₀ := by
              rw [numComponents_eq_fintype_card]
      omega
    by_cases hM2 : 2 ≤ numComponents (deleteVerts K_graph Z_K)
    · have htough := hTough Z_K hM2
      have hM0 : (0 : ℝ) ≤ (numComponents (deleteVerts K_graph Z_K) : ℝ) := Nat.cast_nonneg _
      have hMr : (numComponents (deleteVerts K_graph Z_K) : ℝ) * (r₀ : ℝ) ≤ (Z.card : ℝ) := by
        rw [hZ_card]
        have h1 : (numComponents (deleteVerts K_graph Z_K) : ℝ) * (r₀ : ℝ) ≤
            (numComponents (deleteVerts K_graph Z_K) : ℝ) * T :=
          mul_le_mul_of_nonneg_left hr₀ hM0
        linarith only [htough, h1, mul_comm T (numComponents (deleteVerts K_graph Z_K) : ℝ)]
      have hBall_le' : X.card * r₀ ≤ Z.card + numComponents (deleteVerts K_graph Z_K) * r₀ :=
        hBall_card ▸ hBall_le
      have hBall_leR : (X.card : ℝ) * (r₀ : ℝ) ≤
          (Z.card : ℝ) + (numComponents (deleteVerts K_graph Z_K) : ℝ) * (r₀ : ℝ) := by
        exact_mod_cast hBall_le'
      linarith only [hBall_leR, hMr, hZ_bound]
    · have hM1 : numComponents (deleteVerts K_graph Z_K) = 1 := by omega
      rw [hM1, one_mul, hBall_card] at hBall_le
      have hleR : (X.card : ℝ) * (r₀ : ℝ) ≤ (Z.card : ℝ) + (r₀ : ℝ) := by exact_mod_cast hBall_le
      have hX2R : (2 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hX2
      have hr0 : (0 : ℝ) ≤ (r₀ : ℝ) := Nat.cast_nonneg _
      have h2r : 2 * (r₀ : ℝ) ≤ (X.card : ℝ) * (r₀ : ℝ) :=
        mul_le_mul_of_nonneg_right hX2R hr0
      linarith only [hleR, h2r, hZ_bound]
  rcases hex_pair with ⟨C, x, y, a₀K, b₀K, hxX, hyX, hxy_ne, ha₀C, hb₀C, ha₀Bx, hb₀By⟩
  have hcomp_in_Ugood : ∀ u : {v : V // v ∈ K}, u ∈ compVerts K_graph Z_K C → u.1 ∈ U_good := by
    intro u huC
    rcases mem_compVerts.mp huC with ⟨huZK, _⟩
    have huZ₀ : u ∉ Z₀_K := fun h => huZK (hZ₀_sub_ZK h)
    have huZ₀V : u.1 ∉ Z₀ := fun h => huZ₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨u.2, ?_⟩, ?_⟩
    · intro hWX; exact huZ₀V (Finset.mem_union_left _ hWX)
    · intro hBl; exact huZ₀V (Finset.mem_union_right _ hBl)
  let a₀ : {v : V // v ∈ U_good} := ⟨a₀K.1, hcomp_in_Ugood a₀K ha₀C⟩
  let b₀ : {v : V // v ∈ U_good} := ⟨b₀K.1, hcomp_in_Ugood b₀K hb₀C⟩
  have hab_ne : a₀ ≠ b₀ := by
    intro hEq
    have hval : a₀K.1 = b₀K.1 := Subtype.mk.inj hEq
    exact Finset.disjoint_left.mp (hB_disj x hxX y hyX hxy_ne) ha₀Bx (hval ▸ hb₀By)
  let embCU : compGraph K_graph Z_K C ↪g G.induce (U_good : Set V) :=
    { toFun := fun u => ⟨u.1.1, hcomp_in_Ugood u.1 u.2⟩
      inj' := fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h))
      map_rel_iff' := Iff.rfl }
  have hC_rob : IsRobust (compGraph K_graph Z_K C) D 0 :=
    robust_of_iso (compGraphIso K_graph Z_K C) (hZK_rob C)
  obtain ⟨hreach_C, hdist_C⟩ := hC_rob.reachable_and_dist_le ⟨a₀K, ha₀C⟩ ⟨b₀K, hb₀C⟩
  obtain ⟨hreach_U', hdist_U'⟩ := reachable_and_dist_map_le embCU hreach_C
  have hreach_U : (G.induce (U_good : Set V)).Reachable a₀ b₀ := hreach_U'
  have hdist_le_D : (G.induce (U_good : Set V)).dist a₀ b₀ ≤ D := le_trans hdist_U' hdist_C
  obtain ⟨P', hP'_path, hP'_short⟩ := hreach_U.exists_path_of_dist
  exact ⟨U_good, Finset.sdiff_subset, hpeel_good, x, y, a₀, b₀, P',
    hxX, hyX, hxy_ne, hB_adj x hxX a₀K.1 ha₀Bx, hB_adj y hyX b₀K.1 hb₀By,
    hP'_path, hP'_short, one_le_length_of_ne P' hab_ne, by omega⟩

/-- Helper for Theorem 1.3: assembles the `MultiPathAbsorber` from the geodesic `P'` in `U_good`
and the pairwise disjoint local absorbers `A` along `P'`. -/
private lemma multiPathAbsorber_of_geodesic_and_absorbers {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (K W U_good : Finset V) (w x y : V) (D D_star : ℕ)
    (hwK : w ∉ K) (hUgood_sub : U_good ⊆ K \ W)
    (hxK : x ∈ K \ W) (hyK : y ∈ K \ W)
    (hx_not_U : x ∉ U_good) (hy_not_U : y ∉ U_good) (hxy_ne : x ≠ y)
    (hwx : G.Adj w x) (hwy : G.Adj w y)
    {a₀ b₀ : {v : V // v ∈ U_good}}
    (hxa₀ : G.Adj x a₀.1) (hyb₀ : G.Adj y b₀.1)
    (P' : (G.induce (U_good : Set V)).Walk a₀ b₀)
    (hP'_path : P'.IsPath) (hP'_len : P'.length ≤ D) (hD_ge2 : 2 ≤ D)
    (A : Fin (P'.length + 1) → Finset V)
    (hA_sub : ∀ r, A r ⊆ U_good)
    (hA_card : ∀ r, 2 ≤ (A r).card ∧ (A r).card ≤ 100 * (D_star + 2) ^ 2)
    (hA_abs : ∀ r, Absorber G (P'.getVert r.val).1 (A r))
    (hA_disjP : ∀ r, Disjoint (A r)
      (Finset.univ.image (fun i : Fin (P'.length + 1) => (P'.getVert i.val).1)))
    (hA_pw : Pairwise (fun r₁ r₂ => Disjoint (A r₁) (A r₂))) :
    ∃ S : Finset V,
      S ⊆ K ∧ Disjoint S W ∧ 2 ≤ S.card ∧
      S.card ≤ 2 * D * (100 * (D_star + 2) ^ 2) ∧
      MultiPathAbsorber G w S := by
  classical
  set s_star : ℕ := 100 * (D_star + 2) ^ 2
  have hs_ge400 : 400 ≤ s_star := by have := expand_absorber_budget D_star; omega
  let L : ℕ := P'.length + 1
  let v : Fin L → {u : V // u ∈ U_good} := fun i => P'.getVert i.val
  let P'_verts : Finset V := Finset.univ.image (fun i : Fin L => (v i).1)
  have hUgood_sub_K : U_good ⊆ K := hUgood_sub.trans Finset.sdiff_subset
  have hw_not_Ugood : w ∉ U_good := fun h => hwK (hUgood_sub_K h)
  let embUG : G.induce (U_good : Set V) ↪g G := Embedding.induce (U_good : Set V)
  have hemb_a₀ : embUG.toHom a₀ = a₀.1 := rfl
  have hemb_b₀ : embUG.toHom b₀ = b₀.1 := rfl
  let P'_G : G.Walk a₀.1 b₀.1 := (P'.map embUG.toHom).copy hemb_a₀ hemb_b₀
  have hP'_G_path : P'_G.IsPath :=
    isPath_copy_of_isPath (hP'_path.map embUG.injective) hemb_a₀ hemb_b₀
  have hP'_G_supp : ∀ z : V, z ∈ P'_G.support ↔ z ∈ P'_verts := by
    intro z
    dsimp only [P'_G, P'_verts, v]
    rw [Walk.support_copy, Walk.support_map, List.mem_map]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Walk.mem_support_iff_exists_getVert] at hu
      rcases hu with ⟨i, rfl, hi⟩
      exact ⟨⟨i, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨P'.getVert i.val, P'.getVert_mem_support i.val, rfl⟩
  have hP'_verts_sub : P'_verts ⊆ U_good := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    exact (v i).2
  have hy_not_P' : y ∉ P'_G.support := fun h => hy_not_U (hP'_verts_sub ((hP'_G_supp y).mp h))
  have hx_not_P' : x ∉ P'_G.support := fun h => hx_not_U (hP'_verts_sub ((hP'_G_supp x).mp h))
  let P_base : G.Walk x y := Walk.cons hxa₀ (P'_G.concat hyb₀.symm)
  have hPbase_path : P_base.IsPath := by
    refine Walk.IsPath.cons (Walk.IsPath.concat hP'_G_path hy_not_P' hyb₀.symm) ?_
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (h1 | h2)
    · exact hx_not_P' h1
    · exact hxy_ne h2
  have hPbase_supp : ∀ z : V, z ∈ P_base.support ↔ z = x ∨ z = y ∨ z ∈ P'_verts := by
    intro z
    dsimp only [P_base]
    rw [Walk.support_cons, List.mem_cons, Walk.support_concat, List.mem_append,
      List.mem_singleton, hP'_G_supp]
    tauto
  let P_abs : G.Walk x y := Walk.cons hwx.symm (Walk.cons hwy Walk.nil)
  have hPabs_path : P_abs.IsPath := by
    refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hwy.ne])) ?_
    simp [hwx.ne.symm, hxy_ne]
  have hPabs_supp : ∀ z : V, z ∈ P_abs.support ↔ z = x ∨ z = w ∨ z = y := by
    intro z
    simp [P_abs]
  let mainPair : AbsorberPathPair G :=
    { src := x, dst := y, ne := hxy_ne, base := P_base, abs := P_abs,
      base_isPath := hPbase_path, abs_isPath := hPabs_path }
  let absPair : Fin L → AbsorberPathPair G := fun j =>
    let h := (hA_abs j).2
    let a := h.choose
    let b := h.choose_spec.choose
    let hspec := h.choose_spec.choose_spec
    let hP := hspec.2.2.2.1
    let hPw := hspec.2.2.2.2
    { src := a, dst := b, ne := hspec.2.2.1,
      base := hP.choose, abs := hPw.choose,
      base_isPath := hP.choose_spec.1, abs_isPath := hPw.choose_spec.1 }
  have habsPair_base : ∀ (j : Fin L) (z : V), z ∈ (absPair j).base.support ↔ z ∈ A j := fun j z =>
    ((hA_abs j).2.choose_spec.choose_spec.2.2.2.1.choose_spec.2 z)
  have habsPair_abs : ∀ (j : Fin L) (z : V),
      z ∈ (absPair j).abs.support ↔ z = (v j).1 ∨ z ∈ A j := fun j z =>
    ((hA_abs j).2.choose_spec.choose_spec.2.2.2.2.choose_spec.2 z)
  let parts : List (AbsorberPathPair G) := mainPair :: (List.finRange L).map absPair
  let S : Finset V := insert x (insert y P'_verts) ∪ Finset.univ.biUnion A
  have hS_sub_K : S ⊆ K := by
    intro z hz
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hz
    rcases hz with (rfl | rfl | hzP) | ⟨j, hzj⟩
    · exact (Finset.mem_sdiff.mp hxK).1
    · exact (Finset.mem_sdiff.mp hyK).1
    · exact hUgood_sub_K (hP'_verts_sub hzP)
    · exact hUgood_sub_K (hA_sub j hzj)
  have hS_disj_W : Disjoint S W := by
    rw [Finset.disjoint_left]
    intro z hzS hzW
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hzS
    rcases hzS with (rfl | rfl | hzP) | ⟨j, hzj⟩
    · exact (Finset.mem_sdiff.mp hxK).2 hzW
    · exact (Finset.mem_sdiff.mp hyK).2 hzW
    · exact (Finset.mem_sdiff.mp (hUgood_sub (hP'_verts_sub hzP))).2 hzW
    · exact (Finset.mem_sdiff.mp (hUgood_sub (hA_sub j hzj))).2 hzW
  have hv_inj : Function.Injective (fun j : Fin L => (v j).1) := by
    intro i j hij
    apply Fin.ext
    exact hP'_path.getVert_injOn (by omega : i.val ≤ P'.length)
      (by omega : j.val ≤ P'.length) (Subtype.ext hij)
  have hMPA : MultiPathAbsorber G w S := by
    refine ⟨fun hwS => hwK (hS_sub_K hwS), parts, ?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro q hq z hz1 hz2
        rcases List.mem_map.mp hq with ⟨j, _, rfl⟩
        rw [habsPair_base j z] at hz2
        rcases (hPbase_supp z).mp hz1 with rfl | rfl | hzP
        · exact hx_not_U (hA_sub j hz2)
        · exact hy_not_U (hA_sub j hz2)
        · exact Finset.disjoint_left.mp (hA_disjP j) hz2 hzP
      · rw [List.pairwise_map]
        refine (List.nodup_finRange L).imp fun {i j} hij z hzi hzj => ?_
        rw [habsPair_base i z] at hzi
        rw [habsPair_base j z] at hzj
        exact Finset.disjoint_left.mp (hA_pw hij) hzi hzj
    · rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro q hq z hz1 hz2
        rcases List.mem_map.mp hq with ⟨j, _, rfl⟩
        rw [habsPair_abs j z] at hz2
        have hzU : z ∈ U_good := by
          rcases hz2 with rfl | hzA
          · exact (v j).2
          · exact hA_sub j hzA
        rcases (hPabs_supp z).mp hz1 with rfl | rfl | rfl
        · exact hx_not_U hzU
        · exact hw_not_Ugood hzU
        · exact hy_not_U hzU
      · rw [List.pairwise_map]
        refine (List.nodup_finRange L).imp fun {i j} hij z hzi hzj => ?_
        rw [habsPair_abs i z] at hzi
        rw [habsPair_abs j z] at hzj
        rcases hzi with rfl | hziA
        · rcases hzj with hveq | hzjA
          · exact hij (hv_inj hveq)
          · exact Finset.disjoint_left.mp (hA_disjP j) hzjA
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        · rcases hzj with rfl | hzjA
          · exact Finset.disjoint_left.mp (hA_disjP i) hziA
              (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
          · exact Finset.disjoint_left.mp (hA_pw hij) hziA hzjA
    · intro z
      simp only [S, parts, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion,
        Finset.mem_univ, true_and, List.mem_cons, List.mem_map, List.mem_finRange]
      constructor
      · rintro ((rfl | rfl | hzP) | ⟨j, hzj⟩)
        · exact ⟨mainPair, Or.inl rfl, (hPbase_supp _).mpr (Or.inl rfl)⟩
        · exact ⟨mainPair, Or.inl rfl, (hPbase_supp _).mpr (Or.inr (Or.inl rfl))⟩
        · exact ⟨mainPair, Or.inl rfl, (hPbase_supp _).mpr (Or.inr (Or.inr hzP))⟩
        · exact ⟨absPair j, Or.inr ⟨j, rfl⟩, (habsPair_base j z).mpr hzj⟩
      · rintro ⟨p, rfl | ⟨j, rfl⟩, hzp⟩
        · exact Or.inl ((hPbase_supp z).mp hzp)
        · exact Or.inr ⟨j, (habsPair_base j z).mp hzp⟩
    · intro z
      simp only [S, parts, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion,
        Finset.mem_univ, true_and, List.mem_cons, List.mem_map, List.mem_finRange]
      constructor
      · rintro (rfl | (rfl | rfl | hzP) | ⟨j, hzj⟩)
        · exact ⟨mainPair, Or.inl rfl, (hPabs_supp _).mpr (Or.inr (Or.inl rfl))⟩
        · exact ⟨mainPair, Or.inl rfl, (hPabs_supp _).mpr (Or.inl rfl)⟩
        · exact ⟨mainPair, Or.inl rfl, (hPabs_supp _).mpr (Or.inr (Or.inr rfl))⟩
        · rcases Finset.mem_image.mp hzP with ⟨j, _, rfl⟩
          exact ⟨absPair j, Or.inr ⟨j, rfl⟩, (habsPair_abs j _).mpr (Or.inl rfl)⟩
        · exact ⟨absPair j, Or.inr ⟨j, rfl⟩, (habsPair_abs j z).mpr (Or.inr hzj)⟩
      · rintro ⟨p, rfl | ⟨j, rfl⟩, hzp⟩
        · rcases (hPabs_supp z).mp hzp with rfl | rfl | rfl
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
        · rcases (habsPair_abs j z).mp hzp with rfl | hzj
          · exact Or.inr (Or.inl (Or.inr (Or.inr
              (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))))
          · exact Or.inr (Or.inr ⟨j, hzj⟩)
  have hS_card : S.card ≤ 2 * D * s_star := by
    have h1 : S.card ≤ (insert x (insert y P'_verts)).card + (Finset.univ.biUnion A).card :=
      Finset.card_union_le _ _
    have h2 := Finset.card_insert_le x (insert y P'_verts)
    have h3 := Finset.card_insert_le y P'_verts
    have h4 : P'_verts.card ≤ L := by
      calc P'_verts.card ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_image_le
        _ = L := by simp
    have h5 : (Finset.univ.biUnion A).card ≤ L * s_star := by
      calc (Finset.univ.biUnion A).card ≤ ∑ j : Fin L, (A j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin L, s_star := Finset.sum_le_sum fun j _ => (hA_card j).2
        _ = L * s_star := by simp
    have hL_le : L ≤ D + 1 := by omega
    have hmul_L : L * s_star ≤ (D + 1) * s_star := Nat.mul_le_mul_right s_star hL_le
    have hD_step : D + 3 ≤ (D - 1) * s_star := by
      calc D + 3 ≤ (D - 1) * 5 := by omega
        _ ≤ (D - 1) * s_star := Nat.mul_le_mul_left _ (by omega)
    have hmul_expand : (D + 1) * s_star + (D - 1) * s_star = 2 * D * s_star := by
      rw [← Nat.add_mul]
      have : D + 1 + (D - 1) = 2 * D := by omega
      rw [this]
    omega
  exact ⟨S, hS_sub_K, hS_disj_W, hMPA.two_le_card, hS_card, hMPA⟩

/-- **Theorem 1.3 — Optimal Linear-in-`D` Multi-Path Rooted Absorber:**
Given an ambient graph `G`, a `T`-tough host `K ⊆ V`, an external root `w ∉ K`, a forbidden set
`W ⊆ K`, and a subset `X ⊆ K \ W` of `h ≥ 2` neighbors of `w` in `K \ W`, if either `X` contains
an edge (yielding a `2`-vertex simple absorber) or `X` is independent and the finite peeling +
diameter-decomposition budget holds with `(r₀ : ℝ) ≤ T`, then `G` contains a `MultiPathAbsorber`
for `w` supported on `S ⊆ K \ W` with `2 ≤ |S| ≤ 2 * D * s_*`. -/
theorem linear_multiPath_rooted_absorber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (K W X : Finset V) (w : V) (T : ℝ)
    (n D D_star r₀ : ℕ)
    (hwK : w ∉ K)
    (hWK : W ⊆ K)
    (hXsub : X ⊆ K \ W)
    (hXadj : ∀ x ∈ X, G.Adj w x)
    (hX2 : 2 ≤ X.card)
    (hTough : IsTough (G.induce (K : Set V)) T)
    (hr₀ : (r₀ : ℝ) ≤ T)
    (hn : 5 ≤ n)
    (hKcard : K.card ≤ n)
    (hD_star : 36 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (D_star : ℝ))
    (hD : 8 * Real.log (n : ℝ) ≤ (D : ℝ))
    (hbudget : IsIndepSet G X →
      2 * ((W.card : ℝ) + (X.card : ℝ) +
        (5 * (10 * D_star * (100 * (D_star + 2) ^ 2)) : ℝ) *
          (indepNum (G.induce (K : Set V)) : ℝ) +
        6 * Real.log (n : ℝ) / (D : ℝ) * (K.card : ℝ)) <
      (X.card : ℝ) * (r₀ : ℝ)) :
    ∃ S : Finset V,
      S ⊆ K ∧ Disjoint S W ∧ 2 ≤ S.card ∧
      S.card ≤ 2 * D * (100 * (D_star + 2) ^ 2) ∧
      MultiPathAbsorber G w S := by
  classical
  set s_star : ℕ := 100 * (D_star + 2) ^ 2
  obtain ⟨hlogn, _, _, _, _⟩ := log_bounds_of_thirtySix hn hD_star
  have hs_ge400 : 400 ≤ s_star := by have := expand_absorber_budget D_star; omega
  have hD_ge2 : 2 ≤ D := by
    have : (12 : ℝ) < (D : ℝ) := by linarith only [hlogn, hD]
    have : 12 < D := by exact_mod_cast this
    omega
  by_cases hXindep : IsIndepSet G X
  · obtain ⟨U_good, hUgood_sub, hpeel_good, x, y, a₀, b₀, P',
        hxX, hyX, hxy_ne, hxa₀, hyb₀, hP'_path, hP'_short, _, hP'_len_le⟩ :=
      exists_geodesic_in_peeled_host G K W X T n D D_star r₀ hWK hXsub hXindep hX2 hTough hr₀
        hn hKcard hD_star hD (hbudget hXindep)
    obtain ⟨A, hA_sub, hA_card, hA_abs, hA_disjP, _, hA_pw⟩ :=
      exists_disjoint_local_absorbers_along_geodesic G U_good D_star hpeel_good P' hP'_short
        (P'.length + 1) le_rfl
    have hUgood_KW : U_good ⊆ K \ W := fun z hz => by
      rcases Finset.mem_sdiff.mp (hUgood_sub hz) with ⟨hzK, hzWX⟩
      exact Finset.mem_sdiff.mpr ⟨hzK, fun hzW => hzWX (Finset.mem_union_left _ hzW)⟩
    have hx_not_U : x ∉ U_good := fun h =>
      (Finset.mem_sdiff.mp (hUgood_sub h)).2 (Finset.mem_union_right _ hxX)
    have hy_not_U : y ∉ U_good := fun h =>
      (Finset.mem_sdiff.mp (hUgood_sub h)).2 (Finset.mem_union_right _ hyX)
    exact multiPathAbsorber_of_geodesic_and_absorbers G K W U_good w x y D D_star
      hwK hUgood_KW (hXsub hxX) (hXsub hyX) hx_not_U hy_not_U hxy_ne
      (hXadj x hxX) (hXadj y hyX) hxa₀ hyb₀ P' hP'_path hP'_len_le hD_ge2
      A hA_sub hA_card hA_abs hA_disjP hA_pw
  · -- Edge-in-`X` branch: immediate 2-vertex triangle absorber
    rw [isIndepSet_iff] at hXindep
    push Not at hXindep
    rcases hXindep with ⟨x, hxX, y, hyX, hxy_adj⟩
    have habs : Absorber G w {x, y} := Absorber.of_triangle (hXadj x hxX) (hXadj y hyX) hxy_adj
    have hsub : ({x, y} : Finset V) ⊆ K := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (Finset.mem_sdiff.mp (hXsub hxX)).1
      · exact (Finset.mem_sdiff.mp (hXsub hyX)).1
    have hdisj : Disjoint ({x, y} : Finset V) W := by
      rw [Finset.disjoint_left]
      intro z hz hzW
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (Finset.mem_sdiff.mp (hXsub hxX)).2 hzW
      · exact (Finset.mem_sdiff.mp (hXsub hyX)).2 hzW
    have hcard : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy_adj.ne
    have hbound : 2 ≤ 2 * D * s_star := by
      calc 2 = 2 * 1 * 1 := by norm_num
        _ ≤ 2 * D * s_star := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
    exact ⟨{x, y}, hsub, hdisj, by omega, by omega, habs.toMultiPathAbsorber⟩

end LinearMultiPathAbsorber

/-! ## 4. Lemma 3.1 — `r_cas`-Round Greedy Load-Balancing Cascade -/

section GreedyCascade

/-- Single round of the greedy load-balancing cascade on a duplicate-free list `L` of roots. -/
private lemma greedy_single_round_list {V₁ : Type*} [Fintype V₁] [DecidableEq V₁]
    (H₁ : SimpleGraph V₁) (L_max m_abs s_star : ℕ) (hL_max : 1 ≤ L_max) :
    ∀ L : List V₁, L.Nodup →
      ∃ (G_r B_raw F_end : Finset V₁) (fam_r : V₁ → Fin m_abs → Finset V₁),
        Disjoint G_r B_raw ∧
        G_r ∪ B_raw = L.toFinset ∧
        (∀ w ∈ G_r, Pairwise (fun i j => Disjoint (fam_r w i) (fam_r w j)) ∧
          ∀ j : Fin m_abs,
            2 ≤ (fam_r w j).card ∧ (fam_r w j).card ≤ s_star ∧ Absorber H₁ w (fam_r w j)) ∧
        (∀ z : V₁, (G_r.filter (fun w => ∃ j : Fin m_abs, z ∈ fam_r w j)).card ≤ L_max) ∧
        (F_end = Finset.univ.filter
          (fun z : V₁ =>
            (G_r.filter (fun w => ∃ j : Fin m_abs, z ∈ fam_r w j)).card = L_max)) ∧
        (∀ w ∈ B_raw, ¬ ∃ g : Fin m_abs → Finset V₁,
          Pairwise (fun i j => Disjoint (g i) (g j)) ∧
          ∀ j : Fin m_abs, Disjoint (g j) F_end ∧ (g j).card ≤ s_star ∧ Absorber H₁ w (g j)) := by
  classical
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨∅, ∅, ∅, fun _ _ => ∅, Finset.disjoint_empty_left _, by simp,
      by simp, fun _ => by simp, ?_, by simp⟩
    ext z
    simp only [Finset.notMem_empty, Finset.mem_filter, Finset.mem_univ, Finset.filter_empty,
      Finset.card_empty, true_and, false_iff]
    omega
  | cons w rest ih =>
    intro hnd
    rcases List.nodup_cons.mp hnd with ⟨hw_not_rest, hrest_nd⟩
    obtain ⟨G₁, B₁, F₁, fam₁, hdisj₁, hunion₁, hfam₁, hload₁, hF₁_eq, hB₁⟩ := ih hrest_nd
    have hw_not_G₁ : w ∉ G₁ := by
      intro h
      have : w ∈ rest.toFinset := hunion₁ ▸ Finset.mem_union_left _ h
      exact hw_not_rest (List.mem_toFinset.mp this)
    have hw_not_B₁ : w ∉ B₁ := by
      intro h
      have : w ∈ rest.toFinset := hunion₁ ▸ Finset.mem_union_right _ h
      exact hw_not_rest (List.mem_toFinset.mp this)
    by_cases hex : ∃ g : Fin m_abs → Finset V₁,
        Pairwise (fun i j => Disjoint (g i) (g j)) ∧
        ∀ j : Fin m_abs, Disjoint (g j) F₁ ∧ (g j).card ≤ s_star ∧ Absorber H₁ w (g j)
    · rcases hex with ⟨g, hg_pw, hg_spec⟩
      let G₂ : Finset V₁ := insert w G₁
      let fam₂ : V₁ → Fin m_abs → Finset V₁ := fun u => if u = w then g else fam₁ u
      let F₂ : Finset V₁ := Finset.univ.filter
        (fun z : V₁ => (G₂.filter (fun u => ∃ j : Fin m_abs, z ∈ fam₂ u j)).card = L_max)
      have hfilter_eq : ∀ z : V₁,
          G₂.filter (fun u => ∃ j : Fin m_abs, z ∈ fam₂ u j) =
            if (∃ j : Fin m_abs, z ∈ g j) then
              insert w (G₁.filter (fun u => ∃ j : Fin m_abs, z ∈ fam₁ u j))
            else
              G₁.filter (fun u => ∃ j : Fin m_abs, z ∈ fam₁ u j) := by
        intro z
        split_ifs with hzg
        · ext u
          simp only [G₂, fam₂, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | huG, hexj⟩
            · exact Or.inl rfl
            · have huw : u ≠ w := fun h => hw_not_G₁ (h ▸ huG)
              simp only [huw, ↓reduceIte] at hexj
              exact Or.inr ⟨huG, hexj⟩
          · rintro (rfl | ⟨huG, hexj⟩)
            · exact ⟨Or.inl rfl, by simpa using hzg⟩
            · have huw : u ≠ w := fun h => hw_not_G₁ (h ▸ huG)
              exact ⟨Or.inr huG, by simpa [huw] using hexj⟩
        · ext u
          simp only [G₂, fam₂, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | huG, hexj⟩
            · simp only [↓reduceIte] at hexj
              exact (hzg hexj).elim
            · have huw : u ≠ w := fun h => hw_not_G₁ (h ▸ huG)
              simp only [huw, ↓reduceIte] at hexj
              exact ⟨huG, hexj⟩
          · rintro ⟨huG, hexj⟩
            have huw : u ≠ w := fun h => hw_not_G₁ (h ▸ huG)
            exact ⟨Or.inr huG, by simpa [huw] using hexj⟩
      have hload₂ : ∀ z : V₁,
          (G₂.filter (fun u => ∃ j : Fin m_abs, z ∈ fam₂ u j)).card ≤ L_max := by
        intro z
        rw [hfilter_eq z]
        split_ifs with hzg
        · rcases hzg with ⟨j, hzj⟩
          have hz_not_F₁ : z ∉ F₁ := fun hF => Finset.disjoint_left.mp (hg_spec j).1 hzj hF
          have hne_Lmax : (G₁.filter (fun u => ∃ j : Fin m_abs, z ∈ fam₁ u j)).card ≠ L_max := by
            intro heq
            exact hz_not_F₁ (hF₁_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, heq⟩)
          have hle := hload₁ z
          have hcard_ins := Finset.card_insert_le w (G₁.filter (fun u => ∃ j, z ∈ fam₁ u j))
          omega
        · exact hload₁ z
      have hF₁_sub_F₂ : F₁ ⊆ F₂ := by
        intro z hzF₁
        rw [hF₁_eq] at hzF₁
        have heq₁ : (G₁.filter (fun u => ∃ j : Fin m_abs, z ∈ fam₁ u j)).card = L_max :=
          (Finset.mem_filter.mp hzF₁).2
        have hnotg : ¬ ∃ j : Fin m_abs, z ∈ g j := by
          rintro ⟨j, hzj⟩
          exact Finset.disjoint_left.mp (hg_spec j).1 hzj (hF₁_eq ▸ hzF₁)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
        rw [hfilter_eq z, if_neg hnotg, heq₁]
      refine ⟨G₂, B₁, F₂, fam₂, ?_, ?_, ?_, hload₂, rfl, ?_⟩
      · exact Finset.disjoint_insert_left.mpr ⟨hw_not_B₁, hdisj₁⟩
      · ext x
        simp only [G₂, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
        have hx := Finset.ext_iff.mp hunion₁ x
        simp only [Finset.mem_union] at hx
        tauto
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huG₁
        · refine ⟨by simpa [fam₂] using hg_pw, fun j => ?_⟩
          simp only [fam₂, ↓reduceIte]
          exact ⟨(hg_spec j).2.2.two_le_card, (hg_spec j).2.1, (hg_spec j).2.2⟩
        · have huw : u ≠ w := fun h => hw_not_G₁ (h ▸ huG₁)
          simpa [fam₂, huw] using hfam₁ u huG₁
      · intro u huB ⟨g', hg'_pw, hg'_spec⟩
        exact hB₁ u huB ⟨g', hg'_pw, fun j =>
          ⟨(hg'_spec j).1.mono_right hF₁_sub_F₂, (hg'_spec j).2.1, (hg'_spec j).2.2⟩⟩
    · refine ⟨G₁, insert w B₁, F₁, fam₁, Finset.disjoint_insert_right.mpr ⟨hw_not_G₁, hdisj₁⟩,
        ?_, hfam₁, hload₁, hF₁_eq, ?_⟩
      · ext x
        simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
        have hx := Finset.ext_iff.mp hunion₁ x
        simp only [Finset.mem_union] at hx
        tauto
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huB₁
        · exact hex
        · exact hB₁ u huB₁

/-- Double-counting step for one greedy round: the saturated overflow `A_r := B_raw ∩ F_end`
shrinks by at least `(m_abs * s_star) / L_max`. -/
private lemma greedy_single_round_shrink {V₁ : Type*} [Fintype V₁] [DecidableEq V₁]
    (H₁ : SimpleGraph V₁) (A_prev : Finset V₁) (L_max m_abs s_star : ℕ) (hL_max : 1 ≤ L_max) :
    ∃ (G_r B_r F_end A_next : Finset V₁) (fam_r : V₁ → Fin m_abs → Finset V₁),
      Disjoint G_r B_r ∧ Disjoint G_r A_next ∧ Disjoint B_r A_next ∧
      G_r ∪ B_r ∪ A_next = A_prev ∧
      Disjoint B_r F_end ∧
      (∀ w ∈ G_r, Pairwise (fun i j => Disjoint (fam_r w i) (fam_r w j)) ∧
        ∀ j : Fin m_abs,
          2 ≤ (fam_r w j).card ∧ (fam_r w j).card ≤ s_star ∧ Absorber H₁ w (fam_r w j)) ∧
      (∀ z : V₁, (G_r.filter (fun w => ∃ j : Fin m_abs, z ∈ fam_r w j)).card ≤ L_max) ∧
      (∀ w ∈ B_r, ¬ ∃ g : Fin m_abs → Finset V₁,
        Pairwise (fun i j => Disjoint (g i) (g j)) ∧
        ∀ j : Fin m_abs, Disjoint (g j) F_end ∧ (g j).card ≤ s_star ∧ Absorber H₁ w (g j)) ∧
      (A_next.card : ℝ) ≤ ((m_abs * s_star : ℝ) / (L_max : ℝ)) * (A_prev.card : ℝ) := by
  classical
  obtain ⟨G_r, B_raw, F_end, fam_r, hGB_disj, hGB_union, hfam_r, hload_r, hF_eq, hBraw⟩ :=
    greedy_single_round_list H₁ L_max m_abs s_star hL_max A_prev.toList (Finset.nodup_toList A_prev)
  rw [Finset.toList_toFinset] at hGB_union
  let B_r : Finset V₁ := B_raw \ F_end
  let A_next : Finset V₁ := B_raw ∩ F_end
  have hdisj_GB : Disjoint G_r B_r := hGB_disj.mono_right Finset.sdiff_subset
  have hdisj_GA : Disjoint G_r A_next := hGB_disj.mono_right Finset.inter_subset_left
  have hdisj_BA : Disjoint B_r A_next := by
    rw [Finset.disjoint_left]
    intro x hxB hxA
    exact (Finset.mem_sdiff.mp hxB).2 (Finset.mem_inter.mp hxA).2
  have hunion : G_r ∪ B_r ∪ A_next = A_prev := by
    rw [← hGB_union]
    ext x
    simp only [B_r, A_next, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hdisj_BF : Disjoint B_r F_end := Finset.sdiff_disjoint
  -- Double counting: `A_next.card * L_max ≤ F_end.card * L_max ≤ A_prev.card * (m_abs * s_star)`
  have hAnext_le_F : A_next.card ≤ F_end.card := Finset.card_le_card Finset.inter_subset_right
  have hF_sum : F_end.card * L_max ≤
      ∑ z : V₁, (G_r.filter (fun w => ∃ j : Fin m_abs, z ∈ fam_r w j)).card := by
    calc F_end.card * L_max
        = ∑ _z ∈ F_end, L_max := by simp
      _ = ∑ z ∈ F_end, (G_r.filter (fun w => ∃ j : Fin m_abs, z ∈ fam_r w j)).card := by
          refine Finset.sum_congr rfl fun z hz => ?_
          exact ((Finset.mem_filter.mp (hF_eq ▸ hz)).2).symm
      _ ≤ ∑ z : V₁, (G_r.filter (fun w => ∃ j : Fin m_abs, z ∈ fam_r w j)).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hswap :
      (∑ z : V₁, (G_r.filter (fun w => ∃ j : Fin m_abs, z ∈ fam_r w j)).card) =
      ∑ w ∈ G_r, (Finset.univ.biUnion (fam_r w)).card := by
    have h1 : ∀ z : V₁,
        (G_r.filter (fun w => ∃ j : Fin m_abs, z ∈ fam_r w j)).card =
          ∑ w ∈ G_r, if (∃ j : Fin m_abs, z ∈ fam_r w j) then 1 else 0 := fun z => by
      rw [Finset.card_filter]
    have h2 : ∀ w ∈ G_r,
        (Finset.univ.biUnion (fam_r w)).card =
          ∑ z : V₁, if (∃ j : Fin m_abs, z ∈ fam_r w j) then 1 else 0 := fun w _ => by
      rw [← Finset.card_filter]
      congr 1
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw => (h2 w hw).symm
  have hsum_le :
      (∑ w ∈ G_r, (Finset.univ.biUnion (fam_r w)).card) ≤ A_prev.card * (m_abs * s_star) := by
    have hG_le : G_r.card ≤ A_prev.card := by
      rw [← hGB_union]; exact Finset.card_le_card Finset.subset_union_left
    calc ∑ w ∈ G_r, (Finset.univ.biUnion (fam_r w)).card
        ≤ ∑ w ∈ G_r, ∑ j : Fin m_abs, (fam_r w j).card :=
          Finset.sum_le_sum fun w _ => Finset.card_biUnion_le
      _ ≤ ∑ w ∈ G_r, ∑ _j : Fin m_abs, s_star :=
          Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun j _ => ((hfam_r w hw).2 j).2.1
      _ = G_r.card * (m_abs * s_star) := by simp
      _ ≤ A_prev.card * (m_abs * s_star) := Nat.mul_le_mul_right _ hG_le
  have hnat_bound : A_next.card * L_max ≤ A_prev.card * (m_abs * s_star) := by
    have h1 : A_next.card * L_max ≤ F_end.card * L_max := Nat.mul_le_mul_right L_max hAnext_le_F
    omega
  have hreal_bound : (A_next.card : ℝ) ≤ ((m_abs * s_star : ℝ) / (L_max : ℝ)) * (A_prev.card : ℝ) := by
    have hLpos : (0 : ℝ) < (L_max : ℝ) := by exact_mod_cast (show 0 < L_max by omega)
    have hR : (A_next.card : ℝ) * (L_max : ℝ) ≤ (A_prev.card : ℝ) * ((m_abs : ℝ) * (s_star : ℝ)) := by
      exact_mod_cast hnat_bound
    rw [div_mul_eq_mul_div, le_div_iff₀ hLpos]
    linarith only [hR, mul_comm (A_prev.card : ℝ) ((m_abs : ℝ) * (s_star : ℝ))]
  exact ⟨G_r, B_r, F_end, A_next, fam_r, hdisj_GB, hdisj_GA, hdisj_BA, hunion, hdisj_BF,
    hfam_r, hload_r, fun w hw => hBraw w (Finset.mem_sdiff.mp hw).1, hreal_bound⟩

/-- Multi-round iteration of `greedy_single_round_shrink` for `k` rounds. -/
private lemma greedy_cascade_iterate {V₁ : Type*} [Fintype V₁] [DecidableEq V₁]
    (H₁ : SimpleGraph V₁) (L_max m_abs s_star : ℕ) (hL_max : 1 ≤ L_max) :
    ∀ k : ℕ,
      ∃ (G_acc A_cur : Finset V₁) (B_rd F_rd : Fin k → Finset V₁)
        (fam : V₁ → Fin m_abs → Finset V₁),
        Disjoint G_acc A_cur ∧
        (∀ i : Fin k, Disjoint G_acc (B_rd i)) ∧
        (∀ i : Fin k, Disjoint A_cur (B_rd i)) ∧
        Pairwise (fun i j => Disjoint (B_rd i) (B_rd j)) ∧
        G_acc ∪ Finset.univ.biUnion B_rd ∪ A_cur = Finset.univ ∧
        (∀ w ∈ G_acc, Pairwise (fun i j => Disjoint (fam w i) (fam w j)) ∧
          ∀ j : Fin m_abs,
            2 ≤ (fam w j).card ∧ (fam w j).card ≤ s_star ∧ Absorber H₁ w (fam w j)) ∧
        (∀ z : V₁, (G_acc.filter (fun w => ∃ j : Fin m_abs, z ∈ fam w j)).card ≤ k * L_max) ∧
        (∀ i : Fin k, Disjoint (B_rd i) (F_rd i) ∧
          ∀ w ∈ B_rd i, ¬ ∃ g : Fin m_abs → Finset V₁,
            Pairwise (fun a b => Disjoint (g a) (g b)) ∧
            ∀ a : Fin m_abs, Disjoint (g a) (F_rd i) ∧ (g a).card ≤ s_star ∧ Absorber H₁ w (g a)) ∧
        (A_cur.card : ℝ) ≤
          ((m_abs * s_star : ℝ) / (L_max : ℝ)) ^ k * (Fintype.card V₁ : ℝ) := by
  classical
  intro k
  induction k with
  | zero =>
    refine ⟨∅, Finset.univ, Fin.elim0, Fin.elim0, fun _ _ => ∅,
      Finset.disjoint_empty_left _, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, by simp, by simp, fun _ => by simp, fun i => Fin.elim0 i, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨G_acc, A_cur, B_rd, F_rd, fam, hGA, hGB, hAB, hBpw, hunion, hfam, hload, hBrd, hAcard⟩ := ih
    obtain ⟨G_r, B_r, F_end, A_next, fam_r, hGrBr, hGrAn, hBrAn, hstep_union, hBrF,
        hfam_r, hload_r, hBr_fail, hAn_bound⟩ :=
      greedy_single_round_shrink H₁ A_cur L_max m_abs s_star hL_max
    have hGr_sub : G_r ⊆ A_cur := hstep_union ▸ Finset.subset_union_left.trans Finset.subset_union_left
    have hBr_sub : B_r ⊆ A_cur := hstep_union ▸ Finset.subset_union_right.trans Finset.subset_union_left
    have hAn_sub : A_next ⊆ A_cur := hstep_union ▸ Finset.subset_union_right
    have hGacc_Gr : Disjoint G_acc G_r := hGA.mono_right hGr_sub
    let G_new : Finset V₁ := G_acc ∪ G_r
    let B_new : Fin (k + 1) → Finset V₁ := Fin.lastCases B_r B_rd
    let F_new : Fin (k + 1) → Finset V₁ := Fin.lastCases F_end F_rd
    let fam_new : V₁ → Fin m_abs → Finset V₁ := fun w => if w ∈ G_r then fam_r w else fam w
    refine ⟨G_new, A_next, B_new, F_new, fam_new, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_union_left.mpr ⟨hGA.mono_right hAn_sub, hGrAn⟩
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [B_new, Fin.lastCases_last, G_new]
        exact Finset.disjoint_union_left.mpr ⟨hGA.mono_right hBr_sub, hGrBr⟩
      | cast j =>
        simp only [B_new, Fin.lastCases_castSucc, G_new]
        exact Finset.disjoint_union_left.mpr ⟨hGB j, (hAB j).mono_left hGr_sub⟩
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [B_new, Fin.lastCases_last]
        exact hBrAn.symm
      | cast j =>
        simp only [B_new, Fin.lastCases_castSucc]
        exact (hAB j).mono_left hAn_sub
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact (hij rfl).elim
        | cast j' =>
          simp only [B_new, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact (hAB j').mono_left hBr_sub
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          simp only [B_new, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact ((hAB i').mono_left hBr_sub).symm
        | cast j' =>
          simp only [B_new, Fin.lastCases_castSucc]
          exact hBpw (fun h => hij (congrArg Fin.castSucc h))
    · ext x
      simp only [G_new, B_new, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        iff_true]
      have hx := Finset.ext_iff.mp hunion x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true] at hx
      rcases hx with (hG | ⟨j, hj⟩) | hA
      · exact Or.inl (Or.inl (Or.inl hG))
      · exact Or.inl (Or.inr ⟨j.castSucc, by simpa using hj⟩)
      · rw [← hstep_union] at hA
        simp only [Finset.mem_union] at hA
        rcases hA with (hGr | hBr) | hAn
        · exact Or.inl (Or.inl (Or.inr hGr))
        · exact Or.inl (Or.inr ⟨Fin.last k, by simpa using hBr⟩)
        · exact Or.inr hAn
    · intro w hw
      rcases Finset.mem_union.mp hw with hw_acc | hw_r
      · have hnot : w ∉ G_r := Finset.disjoint_left.mp hGacc_Gr hw_acc
        simpa [fam_new, hnot] using hfam w hw_acc
      · simpa [fam_new, hw_r] using hfam_r w hw_r
    · intro z
      have hsub : G_new.filter (fun w => ∃ j : Fin m_abs, z ∈ fam_new w j) ⊆
          G_acc.filter (fun w => ∃ j : Fin m_abs, z ∈ fam w j) ∪
          G_r.filter (fun w => ∃ j : Fin m_abs, z ∈ fam_r w j) := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwG, hexj⟩
        rcases Finset.mem_union.mp hwG with hw_acc | hw_r
        · have hnot : w ∉ G_r := Finset.disjoint_left.mp hGacc_Gr hw_acc
          simp only [fam_new, hnot, ↓reduceIte] at hexj
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw_acc, hexj⟩)
        · simp only [fam_new, hw_r, ↓reduceIte] at hexj
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw_r, hexj⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le
        (G_acc.filter (fun w => ∃ j : Fin m_abs, z ∈ fam w j))
        (G_r.filter (fun w => ∃ j : Fin m_abs, z ∈ fam_r w j))
      have h3 := hload z
      have h4 := hload_r z
      have hmul : (k + 1) * L_max = k * L_max + L_max := Nat.succ_mul k L_max
      omega
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [B_new, F_new, Fin.lastCases_last]
        exact ⟨hBrF, hBr_fail⟩
      | cast j =>
        simp only [B_new, F_new, Fin.lastCases_castSucc]
        exact hBrd j
    · have hratio_nonneg : (0 : ℝ) ≤ (m_abs * s_star : ℝ) / (L_max : ℝ) := by positivity
      calc (A_next.card : ℝ)
          ≤ ((m_abs * s_star : ℝ) / (L_max : ℝ)) * (A_cur.card : ℝ) := hAn_bound
        _ ≤ ((m_abs * s_star : ℝ) / (L_max : ℝ)) *
              (((m_abs * s_star : ℝ) / (L_max : ℝ)) ^ k * (Fintype.card V₁ : ℝ)) :=
            mul_le_mul_of_nonneg_left hAcard hratio_nonneg
        _ = ((m_abs * s_star : ℝ) / (L_max : ℝ)) ^ (k + 1) * (Fintype.card V₁ : ℝ) := by
            rw [pow_succ']; ring

/-- **Lemma 3.1 — `r_cas`-Round Greedy Load-Balancing Cascade:**
For any finite graph `H₁` on at most `n ≥ 5` vertices and parameters `D_* ≥ 36 ln n ln ln n`,
`s_* = 100 (D_* + 2)^2`, `r_cas, L_max, m_abs ≥ 1` satisfying
`((m_abs * s_*) / L_max) ^ r_cas * |V₁| < 1`, constructs a partition `G_all ⊔ B_ex = univ`
and `m_abs` pairwise disjoint absorbers of size `2 ≤ |·| ≤ s_*` for every `w ∈ G_all` such that:
1. every `z : V₁` is used by at most `r_cas * L_max` roots `w ∈ G_all`;
2. every `U ⊆ B_ex` satisfies `|U| ≤ 5 * r_cas * m_abs * s_* * α(H₁[U])`. -/
theorem greedy_load_balancing_cascade {V₁ : Type*} [Fintype V₁] [DecidableEq V₁]
    (H₁ : SimpleGraph V₁) (n D_star r_cas L_max m_abs : ℕ)
    (hn : 5 ≤ n) (hcard : Fintype.card V₁ ≤ n)
    (hD_star : 36 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (D_star : ℝ))
    (hr_cas : 1 ≤ r_cas) (hL_max : 1 ≤ L_max) (hm_abs : 1 ≤ m_abs)
    (hshrink : ((m_abs * (100 * (D_star + 2) ^ 2) : ℝ) / (L_max : ℝ)) ^ r_cas *
      (Fintype.card V₁ : ℝ) < 1) :
    ∃ (G_all B_ex : Finset V₁) (fam : V₁ → Fin m_abs → Finset V₁),
      Disjoint G_all B_ex ∧
      G_all ∪ B_ex = Finset.univ ∧
      (∀ w ∈ G_all, Pairwise (fun i j => Disjoint (fam w i) (fam w j)) ∧
        ∀ j : Fin m_abs,
          2 ≤ (fam w j).card ∧ (fam w j).card ≤ 100 * (D_star + 2) ^ 2 ∧ Absorber H₁ w (fam w j)) ∧
      (∀ z : V₁, (G_all.filter (fun w => ∃ j : Fin m_abs, z ∈ fam w j)).card ≤ r_cas * L_max) ∧
      (∀ U : Finset V₁, U ⊆ B_ex →
        U.card ≤ 5 * r_cas * m_abs * (100 * (D_star + 2) ^ 2) *
          indepNum (H₁.induce (U : Set V₁))) := by
  classical
  set s_star : ℕ := 100 * (D_star + 2) ^ 2
  obtain ⟨G_all, A_cur, B_rd, F_rd, fam, _, hGB, _, _, hunion, hfam, hload, hBrd, hAcard⟩ :=
    greedy_cascade_iterate H₁ L_max m_abs s_star hL_max r_cas
  have hA_empty : A_cur = ∅ := by
    have hs_cast : (s_star : ℝ) = 100 * ((D_star : ℝ) + 2) ^ 2 := by
      dsimp only [s_star]; push_cast; ring
    rw [hs_cast] at hAcard
    have hlt1 : (A_cur.card : ℝ) < 1 := lt_of_le_of_lt hAcard hshrink
    have hlt1N : A_cur.card < 1 := by exact_mod_cast hlt1
    exact Finset.card_eq_zero.mp (by omega)
  let B_ex : Finset V₁ := Finset.univ.biUnion B_rd
  refine ⟨G_all, B_ex, fam, ?_, ?_, hfam, hload, ?_⟩
  · rw [Finset.disjoint_biUnion_right]
    intro i _
    exact hGB i
  · rw [hA_empty, Finset.union_empty] at hunion
    exact hunion
  · intro U hU_sub
    -- Pigeonhole: some round `i : Fin r_cas` captures at least `|U| / r_cas` vertices of `U`
    have hU_cover : U ⊆ Finset.univ.biUnion (fun i : Fin r_cas => U ∩ B_rd i) := by
      intro x hx
      rcases Finset.mem_biUnion.mp (hU_sub hx) with ⟨i, _, hxi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_inter.mpr ⟨hx, hxi⟩⟩
    have hU_sum : U.card ≤ ∑ i : Fin r_cas, (U ∩ B_rd i).card :=
      le_trans (Finset.card_le_card hU_cover) Finset.card_biUnion_le
    have hex_i : ∃ i : Fin r_cas, U.card ≤ r_cas * (U ∩ B_rd i).card := by
      by_contra hno
      push Not at hno
      have hsum_lt : ∑ i : Fin r_cas, r_cas * (U ∩ B_rd i).card < ∑ _i : Fin r_cas, U.card :=
        Finset.sum_lt_sum_of_nonempty
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun i _ => hno i)
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
      have hmul : r_cas * U.card ≤ r_cas * ∑ i : Fin r_cas, (U ∩ B_rd i).card :=
        Nat.mul_le_mul_left r_cas hU_sum
      omega
    rcases hex_i with ⟨i, hi_card⟩
    let U_i : Finset V₁ := U ∩ B_rd i
    have hUi_sub_U : U_i ⊆ U := Finset.inter_subset_left
    have hUi_sub_B : U_i ⊆ B_rd i := Finset.inter_subset_right
    have hUi_card_n : U_i.card ≤ n := le_trans (Finset.card_le_univ _) hcard
    -- Static bad-vertex condition on `U_i` with `f₀ = m_abs * s_star`
    have hf₀_ge : s_star ≤ m_abs * s_star := Nat.le_mul_of_pos_left s_star (by omega)
    have hUi_bad : ∀ w ∈ U_i, ∃ F_w : Finset V₁, F_w ⊆ U_i.erase w ∧
        F_w.card ≤ m_abs * s_star ∧
        ∀ A : Finset V₁, A ⊆ U_i \ F_w → A.card ≤ s_star → ¬ Absorber H₁ w A := by
      intro w hwUi
      let P : ℕ → Prop := fun k =>
        ∃ g : Fin k → Finset V₁,
          Pairwise (fun a b => Disjoint (g a) (g b)) ∧
          ∀ a : Fin k, Disjoint (g a) (F_rd i) ∧ (g a).card ≤ s_star ∧ Absorber H₁ w (g a)
      have hP0 : P 0 := ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
      have hnotPm : ¬ P m_abs := (hBrd i).2 w (hUi_sub_B hwUi)
      let k' : ℕ := Nat.findGreatest P m_abs
      have hk'_le : k' ≤ m_abs := Nat.findGreatest_le m_abs
      have hPk' : P k' := Nat.findGreatest_spec (Nat.zero_le m_abs) hP0
      have hk'_lt : k' < m_abs := by
        rcases eq_or_lt_of_le hk'_le with hEq | hlt
        · exact (hnotPm (hEq ▸ hPk')).elim
        · exact hlt
      have hnotPsucc : ¬ P (k' + 1) := fun h =>
        have hle := Nat.le_findGreatest (by omega : k' + 1 ≤ m_abs) h
        by omega
      rcases hPk' with ⟨g, hg_pw, hg_spec⟩
      let F_w : Finset V₁ := (Finset.univ.biUnion g) ∩ U_i
      have hFw_sub : F_w ⊆ U_i.erase w := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzg, hzUi⟩
        refine Finset.mem_erase.mpr ⟨?_, hzUi⟩
        rintro rfl
        rcases Finset.mem_biUnion.mp hzg with ⟨a, _, hwa⟩
        exact (hg_spec a).2.2.1 hwa
      have hFw_card : F_w.card ≤ m_abs * s_star := by
        calc F_w.card ≤ (Finset.univ.biUnion g).card := Finset.card_le_card Finset.inter_subset_left
          _ ≤ ∑ a : Fin k', (g a).card := Finset.card_biUnion_le
          _ ≤ ∑ _a : Fin k', s_star := Finset.sum_le_sum fun a _ => (hg_spec a).2.1
          _ = k' * s_star := by simp
          _ ≤ m_abs * s_star := Nat.mul_le_mul_right s_star (by omega)
      refine ⟨F_w, hFw_sub, hFw_card, fun A hA_sub hA_card hA_abs => ?_⟩
      apply hnotPsucc
      have hA_sub_Ui : A ⊆ U_i := hA_sub.trans Finset.sdiff_subset
      have hA_disj_F : Disjoint A (F_rd i) :=
        (hBrd i).1.mono_left (hA_sub_Ui.trans hUi_sub_B)
      have hA_disj_g : ∀ a : Fin k', Disjoint A (g a) := by
        intro a
        rw [Finset.disjoint_left]
        intro z hzA hzg
        have hzFw : z ∈ F_w := Finset.mem_inter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hzg⟩, hA_sub_Ui hzA⟩
        exact (Finset.mem_sdiff.mp (hA_sub hzA)).2 hzFw
      refine ⟨Fin.lastCases A g, ?_, ?_⟩
      · intro a b hab
        induction a using Fin.lastCases with
        | last =>
          induction b using Fin.lastCases with
          | last => exact (hab rfl).elim
          | cast b' => simpa using hA_disj_g b'
        | cast a' =>
          induction b using Fin.lastCases with
          | last => simpa using (hA_disj_g a').symm
          | cast b' =>
            simpa using hg_pw (fun h => hab (congrArg Fin.castSucc h))
      · intro a
        induction a using Fin.lastCases with
        | last => simpa using And.intro hA_disj_F (And.intro hA_card hA_abs)
        | cast a' => simpa using hg_spec a'
    have hUi_bound : U_i.card ≤ 5 * (m_abs * s_star) * indepNum (H₁.induce (U_i : Set V₁)) :=
      static_bad_vertex_bound H₁ U_i n D_star (m_abs * s_star) hn hUi_card_n hD_star hf₀_ge hUi_bad
    have hmono : indepNum (H₁.induce (U_i : Set V₁)) ≤ indepNum (H₁.induce (U : Set V₁)) :=
      indepNum_induce_mono H₁ (Finset.coe_subset.mpr hUi_sub_U)
    calc U.card ≤ r_cas * U_i.card := hi_card
      _ ≤ r_cas * (5 * (m_abs * s_star) * indepNum (H₁.induce (U_i : Set V₁))) :=
          Nat.mul_le_mul_left r_cas hUi_bound
      _ ≤ r_cas * (5 * (m_abs * s_star) * indepNum (H₁.induce (U : Set V₁))) :=
          Nat.mul_le_mul_left r_cas (Nat.mul_le_mul_left _ hmono)
      _ = 5 * r_cas * m_abs * s_star * indepNum (H₁.induce (U : Set V₁)) := by ring

/-- Subset wrapper for Lemma 3.1: runs `greedy_load_balancing_cascade` on an induced subgraph
`H[V_rest]` and lifts the partition `G_all ⊔ B_ex = V_rest`, absorber families, load bound,
and exceptional-set independence bound directly back to `H`. -/
theorem cascade_on_subset {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (V_rest : Finset V) (n D_star r_cas L_max m_abs : ℕ)
    (hn : 5 ≤ n) (hcard : V_rest.card ≤ n)
    (hD_star : 36 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (D_star : ℝ))
    (hr_cas : 1 ≤ r_cas) (hL_max : 1 ≤ L_max) (hm_abs : 1 ≤ m_abs)
    (hshrink : ((m_abs * (100 * (D_star + 2) ^ 2) : ℝ) / (L_max : ℝ)) ^ r_cas *
      (V_rest.card : ℝ) < 1) :
    ∃ (G_all B_ex : Finset V) (fam : V → Fin m_abs → Finset V),
      Disjoint G_all B_ex ∧
      G_all ∪ B_ex = V_rest ∧
      (∀ w ∈ G_all, ∀ j : Fin m_abs, fam w j ⊆ V_rest) ∧
      (∀ w ∈ G_all, Pairwise (fun i j => Disjoint (fam w i) (fam w j))) ∧
      (∀ w ∈ G_all, ∀ j : Fin m_abs,
        2 ≤ (fam w j).card ∧ (fam w j).card ≤ 100 * (D_star + 2) ^ 2 ∧ Absorber H w (fam w j)) ∧
      (∀ z ∈ V_rest, (G_all.filter (fun w => ∃ j : Fin m_abs, z ∈ fam w j)).card ≤ r_cas * L_max) ∧
      (∀ U : Finset V, U ⊆ B_ex →
        U.card ≤ 5 * r_cas * m_abs * (100 * (D_star + 2) ^ 2) *
          indepNum (H.induce (U : Set V))) := by
  classical
  have hcard_coe : Fintype.card {v : V // v ∈ (V_rest : Set V)} = V_rest.card := Fintype.card_coe V_rest
  obtain ⟨G_sub, B_sub, fam_sub, hdisj_sub, hunion_sub, hfam_sub, hload_sub, hBex_sub⟩ :=
    greedy_load_balancing_cascade (H.induce (V_rest : Set V)) n D_star r_cas L_max m_abs
      hn (hcard_coe.symm ▸ hcard) hD_star hr_cas hL_max hm_abs (hcard_coe.symm ▸ hshrink)
  let emb : H.induce (V_rest : Set V) ↪g H := Embedding.induce (V_rest : Set V)
  let G_all : Finset V := G_sub.map emb.toEmbedding
  let B_ex : Finset V := B_sub.map emb.toEmbedding
  let fam : V → Fin m_abs → Finset V := fun w j =>
    if hw : w ∈ V_rest then (fam_sub ⟨w, hw⟩ j).map emb.toEmbedding else ∅
  have hfam_apply : ∀ (w' : {v : V // v ∈ (V_rest : Set V)}) (j : Fin m_abs),
      fam (emb.toEmbedding w') j = (fam_sub w' j).map emb.toEmbedding := by
    intro w' j
    change (if hw : w'.1 ∈ V_rest then (fam_sub ⟨w'.1, hw⟩ j).map emb.toEmbedding else ∅) = _
    have hwV : w'.1 ∈ V_rest := Finset.mem_coe.mp w'.2
    rw [dif_pos hwV]
  refine ⟨G_all, B_ex, fam, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxG hxB
    rcases Finset.mem_map.mp hxG with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hxB with ⟨b, hb, hba⟩
    exact Finset.disjoint_left.mp hdisj_sub ha (emb.injective hba ▸ hb)
  · ext x
    simp only [G_all, B_ex, Finset.mem_union, Finset.mem_map]
    constructor
    · rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) <;> exact a.2
    · intro hx
      have hmem : (⟨x, hx⟩ : {v : V // v ∈ (V_rest : Set V)}) ∈ G_sub ∪ B_sub := by
        rw [hunion_sub]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp hmem with hG | hB
      · exact Or.inl ⟨⟨x, hx⟩, hG, rfl⟩
      · exact Or.inr ⟨⟨x, hx⟩, hB, rfl⟩
  · intro w hw j z hz
    rcases Finset.mem_map.mp hw with ⟨w', _, rfl⟩
    rw [hfam_apply w' j, Finset.mem_map] at hz
    rcases hz with ⟨u, _, rfl⟩
    exact u.2
  · intro w hw i j hij
    rcases Finset.mem_map.mp hw with ⟨w', hw', rfl⟩
    rw [hfam_apply w' i, hfam_apply w' j, Finset.disjoint_left]
    intro z hzi hzj
    rcases Finset.mem_map.mp hzi with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hzj with ⟨b, hb, hba⟩
    exact Finset.disjoint_left.mp ((hfam_sub w' hw').1 hij) ha (emb.injective hba ▸ hb)
  · intro w hw j
    rcases Finset.mem_map.mp hw with ⟨w', hw', rfl⟩
    rw [hfam_apply w' j, Finset.card_map]
    have hs := (hfam_sub w' hw').2 j
    exact ⟨hs.1, hs.2.1, hs.2.2.map_embedding emb⟩
  · intro z hz
    have hbij : (G_all.filter (fun w => ∃ j : Fin m_abs, z ∈ fam w j)).card ≤
        (G_sub.filter (fun w' => ∃ j : Fin m_abs, ⟨z, hz⟩ ∈ fam_sub w' j)).card := by
      have hsub : G_all.filter (fun w => ∃ j : Fin m_abs, z ∈ fam w j) ⊆
          (G_sub.filter (fun w' => ∃ j : Fin m_abs, ⟨z, hz⟩ ∈ fam_sub w' j)).map emb.toEmbedding := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwG, j, hzj⟩
        rcases Finset.mem_map.mp hwG with ⟨w', hw', rfl⟩
        rw [hfam_apply w' j, Finset.mem_map] at hzj
        rcases hzj with ⟨u, huj, huz⟩
        have hu : u = ⟨z, hz⟩ := Subtype.ext huz
        exact Finset.mem_map_of_mem emb.toEmbedding
          (Finset.mem_filter.mpr ⟨hw', j, hu ▸ huj⟩)
      exact le_trans (Finset.card_le_card hsub) (by simp)
    exact le_trans hbij (hload_sub ⟨z, hz⟩)
  · intro U hU_sub
    have hU_Vrest : U ⊆ V_rest := fun x hx => by
      rcases Finset.mem_map.mp (hU_sub hx) with ⟨a, _, rfl⟩
      exact a.2
    let U_sub : Finset {v : V // v ∈ (V_rest : Set V)} := Finset.univ.filter (fun x => x.1 ∈ U)
    have hUsub_card : U_sub.card = U.card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro x hx; exact ⟨⟨x, hU_Vrest hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    have hUsub_B : U_sub ⊆ B_sub := by
      intro x hx
      have hxU : x.1 ∈ U := (Finset.mem_filter.mp hx).2
      rcases Finset.mem_map.mp (hU_sub hxU) with ⟨b, hb, hbx⟩
      exact (Subtype.ext hbx) ▸ hb
    have hbound := hBex_sub U_sub hUsub_B
    have hiso : (H.induce (V_rest : Set V)).induce (U_sub : Set _) ≃g H.induce (U : Set V) :=
      { toEquiv :=
          { toFun := fun x => ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
            invFun := fun y => ⟨⟨y.1, hU_Vrest y.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext rfl }
        map_rel_iff' := Iff.rfl }
    have hind_eq : indepNum ((H.induce (V_rest : Set V)).induce (U_sub : Set _)) =
        indepNum (H.induce (U : Set V)) := by
      apply le_antisymm
      · obtain ⟨I, hI, hIc⟩ := exists_max_indepSet ((H.induce (V_rest : Set V)).induce (U_sub : Set _))
        have hI' : IsIndepSet (H.induce (U : Set V)) (I.map hiso.toEquiv.toEmbedding) := by
          rw [isIndepSet_iff] at hI ⊢
          intro a ha b hb
          rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
          rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
          intro hadj
          exact hI a' ha' b' hb' (hiso.map_rel_iff.mp hadj)
        calc _ = I.card := hIc.symm
          _ = (I.map hiso.toEquiv.toEmbedding).card := (Finset.card_map _).symm
          _ ≤ indepNum (H.induce (U : Set V)) := card_le_indepNum hI'
      · obtain ⟨I, hI, hIc⟩ := exists_max_indepSet (H.induce (U : Set V))
        have hI' : IsIndepSet ((H.induce (V_rest : Set V)).induce (U_sub : Set _))
            (I.map hiso.symm.toEquiv.toEmbedding) := by
          rw [isIndepSet_iff] at hI ⊢
          intro a ha b hb
          rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
          rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
          intro hadj
          exact hI a' ha' b' hb' (hiso.symm.map_rel_iff.mp hadj)
        calc _ = I.card := hIc.symm
          _ = (I.map hiso.symm.toEquiv.toEmbedding).card := (Finset.card_map _).symm
          _ ≤ _ := card_le_indepNum hI'
    rw [hUsub_card, hind_eq] at hbound
    exact hbound

end GreedyCascade

/-! ## 5. Theorem 1.1 — Two-Stage Certificate, Tier-2 / Tier-1 Haxell, and Assembly -/

section TwoStageAssembly

/-- Exact finite realization certificate for Stage 1 (partition `V_rest ⊔ V_bad`, greedy cascade
`G_all ⊔ B_ex = V_rest`) and Stage 2 (reservoir layers `R_1, ..., R_q ⊆ V_rest`, satisfying
events E1–E8 and the finite Tier-2 / Tier-1 Haxell budgets) inside `H := deleteVerts G {u, v}`. -/
structure TwoStagePartitionCertificate {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) where
  n : ℕ
  t : ℝ
  a₀ : ℝ
  D_star : ℕ
  D : ℕ
  q : ℕ
  r_cas : ℕ
  m_abs : ℕ
  m_surv : ℕ
  load_cap : ℕ
  r₀ : ℕ
  h_deg : ℕ
  hn : 5 ≤ n
  hVcard : Fintype.card {x : V // x ∉ ({u, v} : Finset V)} ≤ n
  ht_pos : 0 < t
  ha₀_pos : 0 < a₀
  hD_star : 36 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (D_star : ℝ)
  hD : 8 * Real.log (n : ℝ) ≤ (D : ℝ)
  hr₀ : (r₀ : ℝ) ≤ a₀ * t
  hh_deg_ge2 : 2 ≤ h_deg
  hh_deg_le : (h_deg : ℝ) ≤ t / 8
  /-- Stage 1 half `V_rest` -/
  V_rest : Finset {x : V // x ∉ ({u, v} : Finset V)}
  /-- Stage 1 half `V_bad` -/
  V_bad : Finset {x : V // x ∉ ({u, v} : Finset V)}
  hStage1_disj : Disjoint V_rest V_bad
  hStage1_union : V_rest ∪ V_bad = Finset.univ
  /-- Cascade good set `G_all ⊆ V_rest` -/
  G_all : Finset {x : V // x ∉ ({u, v} : Finset V)}
  /-- Cascade exceptional set `B_ex ⊆ V_rest` -/
  B_ex : Finset {x : V // x ∉ ({u, v} : Finset V)}
  hCas_disj : Disjoint G_all B_ex
  hCas_union : G_all ∪ B_ex = V_rest
  /-- Cascade simple absorber families `A_w` for `w ∈ G_all` -/
  fam : {x : V // x ∉ ({u, v} : Finset V)} → Fin m_abs → Finset {x : V // x ∉ ({u, v} : Finset V)}
  hfam_sub : ∀ w ∈ G_all, ∀ j : Fin m_abs, fam w j ⊆ V_rest
  hfam_disj : ∀ w ∈ G_all, Pairwise (fun i j => Disjoint (fam w i) (fam w j))
  hfam_card : ∀ w ∈ G_all, ∀ j : Fin m_abs,
    2 ≤ (fam w j).card ∧ (fam w j).card ≤ 100 * (D_star + 2) ^ 2
  hfam_abs : ∀ w ∈ G_all, ∀ j : Fin m_abs, Absorber (deleteVerts G {u, v}) w (fam w j)
  hBex_indep : ∀ U : Finset {x : V // x ∉ ({u, v} : Finset V)}, U ⊆ B_ex →
    U.card ≤ 5 * r_cas * m_abs * (100 * (D_star + 2) ^ 2) *
      indepNum ((deleteVerts G {u, v}).induce (U : Set _))
  /-- Stage 2 disjoint reservoir layers `R_1, ..., R_q ⊆ V_rest` -/
  R : Fin q → Finset {x : V // x ∉ ({u, v} : Finset V)}
  iLast : Fin q
  hR_sub : ∀ i : Fin q, R i ⊆ V_rest
  hR_disj : Pairwise (fun i j => Disjoint (R i) (R j))
  /-- E1: `H[V_bad]` is `(a₀ * t)`-tough -/
  hBad_tough : IsTough ((deleteVerts G {u, v}).induce (V_bad : Set _)) (a₀ * t)
  /-- E2: independent sets expand by `t / 4` into `V_bad` -/
  hBad_expand : ∀ I : Finset {x : V // x ∉ ({u, v} : Finset V)},
    IsIndepSet (deleteVerts G {u, v}) I → I.Nonempty →
    (t / 4) * (I.card : ℝ) ≤ ((extNeighbors (deleteVerts G {u, v}) I ∩ V_bad).card : ℝ)
  /-- E3: each reservoir layer `H[R_i]` is `1`-tough -/
  hR_tough : ∀ i : Fin q, IsTough ((deleteVerts G {u, v}).induce (R i : Set _)) 1
  /-- E4: independent sets expand by `2` into each reservoir layer `R_i` -/
  hR_expand : ∀ i : Fin q, ∀ I : Finset {x : V // x ∉ ({u, v} : Finset V)},
    IsIndepSet (deleteVerts G {u, v}) I →
    2 * I.card ≤ (extNeighbors (deleteVerts G {u, v}) I ∩ R i).card
  /-- E5: closing-layer degrees and halving count `2 ≤ |V₀| ≤ 2^(q - 1)` -/
  hu_close : 4 ≤ (extNeighbors G {u} ∩ (R iLast).map ⟨Subtype.val, Subtype.val_injective⟩).card
  hv_close : 4 ≤ (extNeighbors G {v} ∩ (R iLast).map ⟨Subtype.val, Subtype.val_injective⟩).card
  hV₀_card : 2 ≤ (Finset.univ \ Finset.univ.biUnion R).card
  hq_pow : (Finset.univ \ Finset.univ.biUnion R).card ≤ 2 ^ (q - 1)
  /-- E7: every vertex in `V_good := V_rest \ R` hits at most `load_cap` roots in `R_good` -/
  hTier2_load : ∀ z ∈ V_rest \ Finset.univ.biUnion R,
    ((Finset.univ.biUnion R ∩ G_all).filter (fun w => ∃ j : Fin m_abs, z ∈ fam w j)).card ≤ load_cap
  /-- E8: every root in `R_good` retains at least `m_surv` supports inside `V_good` -/
  hTier2_surv : ∀ w ∈ Finset.univ.biUnion R ∩ G_all,
    m_surv ≤ (Finset.univ.filter
      (fun j : Fin m_abs => fam w j ⊆ V_rest \ Finset.univ.biUnion R)).card
  /-- Tier-2 Haxell survival margin: `load_cap * 2 * s_* < m_surv` -/
  hTier2_margin : load_cap * (2 * (100 * (D_star + 2) ^ 2)) < m_surv
  /-- Tier-1 averaging margin: `10 * r_cas * s * m_abs * s_* ≤ t / 8` -/
  hTier1_avg :
    (10 * r_cas * (2 * D * (100 * (D_star + 2) ^ 2)) * m_abs * (100 * (D_star + 2) ^ 2) : ℝ) ≤
      t / 8
  /-- Tier-1 uniform budget for Theorem 1.3 across `|W| ≤ 2 * s * |R_bad|` -/
  hTier1_budget :
    2 * ((2 * (2 * D * (100 * (D_star + 2) ^ 2)) * (Finset.univ.biUnion R ∩ B_ex).card : ℝ) +
      (h_deg : ℝ) +
      (5 * (10 * D_star * (100 * (D_star + 2) ^ 2)) : ℝ) * ((n : ℝ) / (a₀ * t)) +
      6 * Real.log (n : ℝ) / (D : ℝ) * (n : ℝ)) < (h_deg : ℝ) * (r₀ : ℝ)

/-- **Tier-2 Haxell Packing (Theorem 1.1, Good-Root Packing):**
Packs pairwise disjoint simple absorber supports inside `V_good := V_rest \ R` for all roots
`w ∈ R_good := R ∩ G_all`. -/
theorem tier2_haxell_matching
    (hHaxell : HaxellBoundedRankHyp.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V}
    (cert : TwoStagePartitionCertificate G u v) :
    let H := deleteVerts G {u, v}
    let R_all := Finset.univ.biUnion cert.R
    let R_good := R_all ∩ cert.G_all
    let V_good := cert.V_rest \ R_all
    ∃ f_good : {x : V // x ∉ ({u, v} : Finset V)} → Finset {x : V // x ∉ ({u, v} : Finset V)},
      (∀ w ∈ R_good, f_good w ⊆ V_good ∧ Absorber H w (f_good w)) ∧
      (∀ w₁ ∈ R_good, ∀ w₂ ∈ R_good, w₁ ≠ w₂ → Disjoint (f_good w₁) (f_good w₂)) := by
  classical
  let HV := {x : V // x ∉ ({u, v} : Finset V)}
  let H := deleteVerts G {u, v}
  let R_all : Finset HV := Finset.univ.biUnion cert.R
  let R_good : Finset HV := R_all ∩ cert.G_all
  let V_good : Finset HV := cert.V_rest \ R_all
  set s_star : ℕ := 100 * (cert.D_star + 2) ^ 2
  let E : HV → Set (Finset HV) := fun w =>
    {S : Finset HV | S ⊆ V_good ∧ ∃ j : Fin cert.m_abs, S = cert.fam w j}
  obtain ⟨f_good, hf_mem, hf_disj⟩ := hHaxell R_good V_good s_star E
    (fun w hw S hS => by
      rcases hS with ⟨hSV, j, rfl⟩
      exact ⟨hSV, (cert.hfam_card w (Finset.mem_inter.mp hw).2 j).2⟩)
    (fun U hUR hUne W hWV hWcard => by
      by_contra hno
      push Not at hno
      let surv : HV → Finset (Fin cert.m_abs) := fun w =>
        Finset.univ.filter (fun j : Fin cert.m_abs => cert.fam w j ⊆ V_good)
      have hU_surv : U.card * cert.m_surv ≤ ∑ w ∈ U, (surv w).card := by
        calc U.card * cert.m_surv
            = ∑ _w ∈ U, cert.m_surv := by simp
          _ ≤ ∑ w ∈ U, (surv w).card :=
              Finset.sum_le_sum fun w hw => cert.hTier2_surv w (hUR hw)
      -- Every surviving support of `w ∈ U` hits `W`; pairwise disjointness bounds `|surv w|`
      have hsurv_le : ∀ w ∈ U,
          (surv w).card ≤ (W.filter (fun z => ∃ j : Fin cert.m_abs, z ∈ cert.fam w j)).card := by
        intro w hwU
        have hwG : w ∈ cert.G_all := (Finset.mem_inter.mp (hUR hwU)).2
        have hhit : ∀ j : Fin cert.m_abs, j ∈ surv w → ∃ z ∈ W, z ∈ cert.fam w j := by
          intro j hj
          have hsub : cert.fam w j ⊆ V_good := (Finset.mem_filter.mp hj).2
          have hnotdisj : ¬ Disjoint (cert.fam w j) W :=
            hno w hwU (cert.fam w j) ⟨hsub, j, rfl⟩
          rw [Finset.not_disjoint_iff] at hnotdisj
          rcases hnotdisj with ⟨z, hzj, hzW⟩
          exact ⟨z, hzW, hzj⟩
        let φ : {j : Fin cert.m_abs // j ∈ surv w} → HV := fun j => (hhit j.1 j.2).choose
        have hφ_mem : ∀ j : {j : Fin cert.m_abs // j ∈ surv w},
            φ j ∈ W.filter (fun z => ∃ i : Fin cert.m_abs, z ∈ cert.fam w i) := fun j =>
          Finset.mem_filter.mpr ⟨(hhit j.1 j.2).choose_spec.1, ⟨j.1, (hhit j.1 j.2).choose_spec.2⟩⟩
        have hφ_inj : Function.Injective φ := by
          intro j₁ j₂ hEq
          by_contra hne
          have hne_val : j₁.1 ≠ j₂.1 := fun h => hne (Subtype.ext h)
          have h1 : φ j₁ ∈ cert.fam w j₁.1 := (hhit j₁.1 j₁.2).choose_spec.2
          have h2 : φ j₁ ∈ cert.fam w j₂.1 := hEq ▸ (hhit j₂.1 j₂.2).choose_spec.2
          exact Finset.disjoint_left.mp (cert.hfam_disj w hwG hne_val) h1 h2
        have hcard_coe : Fintype.card {j : Fin cert.m_abs // j ∈ surv w} = (surv w).card :=
          Fintype.card_coe (surv w)
        calc (surv w).card
            = (Finset.univ.image φ).card := by
              rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, hcard_coe]
          _ ≤ (W.filter (fun z => ∃ j : Fin cert.m_abs, z ∈ cert.fam w j)).card := by
              refine Finset.card_le_card fun z hz => ?_
              rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
              exact hφ_mem j
      -- Swap double sum over `w ∈ U` and `z ∈ W`
      have hswap :
          (∑ w ∈ U, (W.filter (fun z => ∃ j : Fin cert.m_abs, z ∈ cert.fam w j)).card) =
          ∑ z ∈ W, (U.filter (fun w => ∃ j : Fin cert.m_abs, z ∈ cert.fam w j)).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      have hW_bound : W.card ≤ 2 * s_star * U.card := by
        calc W.card ≤ (2 * s_star - 1) * (U.card - 1) := hWcard
          _ ≤ (2 * s_star) * U.card := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      have hsum_upper :
          (∑ z ∈ W, (U.filter (fun w => ∃ j : Fin cert.m_abs, z ∈ cert.fam w j)).card) ≤
            U.card * (cert.load_cap * (2 * s_star)) := by
        calc ∑ z ∈ W, (U.filter (fun w => ∃ j : Fin cert.m_abs, z ∈ cert.fam w j)).card
            ≤ ∑ z ∈ W, (R_good.filter (fun w => ∃ j : Fin cert.m_abs, z ∈ cert.fam w j)).card :=
              Finset.sum_le_sum fun z _ => Finset.card_le_card (Finset.filter_subset_filter _ hUR)
          _ ≤ ∑ _z ∈ W, cert.load_cap :=
              Finset.sum_le_sum fun z hz => cert.hTier2_load z (hWV hz)
          _ = W.card * cert.load_cap := by simp
          _ ≤ (2 * s_star * U.card) * cert.load_cap := Nat.mul_le_mul_right _ hW_bound
          _ = U.card * (cert.load_cap * (2 * s_star)) := by ring
      have hchain : U.card * cert.m_surv ≤ U.card * (cert.load_cap * (2 * s_star)) :=
        le_trans hU_surv (le_trans (Finset.sum_le_sum hsurv_le) (hswap ▸ hsum_upper))
      have hUpos : 0 < U.card := Finset.card_pos.mpr hUne
      have hlt : U.card * (cert.load_cap * (2 * s_star)) < U.card * cert.m_surv :=
        Nat.mul_lt_mul_of_pos_left cert.hTier2_margin hUpos
      omega)
  refine ⟨f_good, fun w hw => ?_, hf_disj⟩
  rcases hf_mem w hw with ⟨hsub, j, hEq⟩
  exact ⟨hsub, hEq ▸ cert.hfam_abs w (Finset.mem_inter.mp hw).2 j⟩

/-- **Tier-1 Haxell Packing (Theorem 1.1, Exceptional-Root Packing):**
Packs pairwise disjoint linear-in-`D` multi-path absorber supports inside `V_bad` for all
exceptional roots `w ∈ R_bad := R ∩ B_ex`, using Lemma 3.1's independence bound, E2 expansion,
and Theorem 1.3 (`linear_multiPath_rooted_absorber`). -/
theorem tier1_haxell_matching
    (hHaxell : HaxellBoundedRankHyp.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V}
    (cert : TwoStagePartitionCertificate G u v) :
    let H := deleteVerts G {u, v}
    let R_all := Finset.univ.biUnion cert.R
    let R_bad := R_all ∩ cert.B_ex
    let s := 2 * cert.D * (100 * (cert.D_star + 2) ^ 2)
    ∃ f_bad : {x : V // x ∉ ({u, v} : Finset V)} → Finset {x : V // x ∉ ({u, v} : Finset V)},
      (∀ w ∈ R_bad, f_bad w ⊆ cert.V_bad ∧ (f_bad w).card ≤ s ∧ MultiPathAbsorber H w (f_bad w)) ∧
      (∀ w₁ ∈ R_bad, ∀ w₂ ∈ R_bad, w₁ ≠ w₂ → Disjoint (f_bad w₁) (f_bad w₂)) := by
  classical
  let HV := {x : V // x ∉ ({u, v} : Finset V)}
  let H := deleteVerts G {u, v}
  let R_all : Finset HV := Finset.univ.biUnion cert.R
  let R_bad : Finset HV := R_all ∩ cert.B_ex
  set s_star : ℕ := 100 * (cert.D_star + 2) ^ 2
  set s : ℕ := 2 * cert.D * s_star
  let E : HV → Set (Finset HV) := fun w =>
    {S : Finset HV | S ⊆ cert.V_bad ∧ S.card ≤ s ∧ MultiPathAbsorber H w S}
  obtain ⟨f_bad, hf_mem, hf_disj⟩ := hHaxell R_bad cert.V_bad s E
    (fun _ _ _ hS => ⟨hS.1, hS.2.1⟩)
    (fun U hUR hUne W hWV hWcard => by
      have hU_Bex : U ⊆ cert.B_ex := hUR.trans Finset.inter_subset_right
      have hU_indep_bound := cert.hBex_indep U hU_Bex
      obtain ⟨I_sub, hIsub_ind, hIsub_card⟩ := exists_max_indepSet (H.induce (U : Set HV))
      let I : Finset HV := I_sub.map ⟨Subtype.val, Subtype.val_injective⟩
      have hI_card : I.card = indepNum (H.induce (U : Set HV)) := by
        rw [Finset.card_map, hIsub_card]
      have hI_sub_U : I ⊆ U := fun x hx => by
        rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.2
      have hI_ind : IsIndepSet H I := by
        rw [isIndepSet_iff] at hIsub_ind ⊢
        intro a ha b hb
        rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
        exact hIsub_ind a' ha' b' hb'
      have hI_ne : I.Nonempty := by
        have hUpos : 0 < U.card := Finset.card_pos.mpr hUne
        have hIpos : 0 < I.card := by
          rw [hI_card]
          by_contra h0
          have hzero : indepNum (H.induce (U : Set HV)) = 0 := by omega
          rw [hzero, Nat.mul_zero] at hU_indep_bound
          omega
        exact Finset.card_pos.mp hIpos
      -- Bound `|W|` relative to `t * |I|`
      have hW_le_U : W.card ≤ 2 * s * U.card :=
        le_trans hWcard (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
      have hW_le_Rbad : W.card ≤ 2 * s * R_bad.card :=
        le_trans hW_le_U (Nat.mul_le_mul_left _ (Finset.card_le_card hUR))
      have hW_le_I : (W.card : ℝ) ≤ (cert.t / 8) * (I.card : ℝ) := by
        have hnat : W.card ≤ (10 * cert.r_cas * s * cert.m_abs * s_star) * I.card := by
          rw [hI_card]
          calc W.card ≤ 2 * s * U.card := hW_le_U
            _ ≤ 2 * s * (5 * cert.r_cas * cert.m_abs * s_star *
                  indepNum (H.induce (U : Set HV))) :=
                Nat.mul_le_mul_left _ hU_indep_bound
            _ = (10 * cert.r_cas * s * cert.m_abs * s_star) *
                  indepNum (H.induce (U : Set HV)) := by ring
        have hR : (W.card : ℝ) ≤ ((10 * cert.r_cas * s * cert.m_abs * s_star : ℕ) : ℝ) * (I.card : ℝ) := by
          exact_mod_cast hnat
        have hI0 : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
        have havg : ((10 * cert.r_cas * s * cert.m_abs * s_star : ℕ) : ℝ) ≤ cert.t / 8 := by
          have h := cert.hTier1_avg
          dsimp only [s, s_star]
          push_cast at h ⊢
          exact h
        exact le_trans hR (mul_le_mul_of_nonneg_right havg hI0)
      -- E2 expansion + averaging gives `w ∈ I ⊆ U` with at least `h_deg` neighbors in `V_bad \ W`
      have hE2 := cert.hBad_expand I hI_ind hI_ne
      have hsurv_N : (cert.t / 8) * (I.card : ℝ) ≤
          (((extNeighbors H I ∩ cert.V_bad) \ W).card : ℝ) := by
        have hnat : (extNeighbors H I ∩ cert.V_bad).card ≤
            ((extNeighbors H I ∩ cert.V_bad) \ W).card + W.card := by
          have hsub : extNeighbors H I ∩ cert.V_bad ⊆ ((extNeighbors H I ∩ cert.V_bad) \ W) ∪ W := by
            intro x hx
            by_cases hxW : x ∈ W
            · exact Finset.mem_union_right _ hxW
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxW⟩)
          exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have hR : ((extNeighbors H I ∩ cert.V_bad).card : ℝ) ≤
            (((extNeighbors H I ∩ cert.V_bad) \ W).card : ℝ) + (W.card : ℝ) := by
          exact_mod_cast hnat
        linarith only [hE2, hW_le_I, hR]
      have hcover_N : (extNeighbors H I ∩ cert.V_bad) \ W ⊆
          I.biUnion (fun w => H.neighborFinset w ∩ (cert.V_bad \ W)) := by
        intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hzN, hzW⟩
        rcases Finset.mem_inter.mp hzN with ⟨hzExt, hzBad⟩
        rcases (mem_extNeighbors.mp hzExt).2 with ⟨w, hwI, hwz⟩
        exact Finset.mem_biUnion.mpr ⟨w, hwI, Finset.mem_inter.mpr
          ⟨(H.mem_neighborFinset w z).mpr hwz, Finset.mem_sdiff.mpr ⟨hzBad, hzW⟩⟩⟩
      have hsum_deg : (I.card : ℝ) * (cert.h_deg : ℝ) ≤
          (∑ w ∈ I, (H.neighborFinset w ∩ (cert.V_bad \ W)).card : ℝ) := by
        have hI0 : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
        have h1 : (I.card : ℝ) * (cert.h_deg : ℝ) ≤ (cert.t / 8) * (I.card : ℝ) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right cert.hh_deg_le hI0
        have h2 : ((extNeighbors H I ∩ cert.V_bad) \ W).card ≤
            ∑ w ∈ I, (H.neighborFinset w ∩ (cert.V_bad \ W)).card :=
          le_trans (Finset.card_le_card hcover_N) Finset.card_biUnion_le
        have h2R : (((extNeighbors H I ∩ cert.V_bad) \ W).card : ℝ) ≤
            (∑ w ∈ I, (H.neighborFinset w ∩ (cert.V_bad \ W)).card : ℝ) := by
          exact_mod_cast h2
        linarith only [h1, hsurv_N, h2R]
      have hsum_nat : I.card * cert.h_deg ≤
          ∑ w ∈ I, (H.neighborFinset w ∩ (cert.V_bad \ W)).card := by
        have hR : ((I.card * cert.h_deg : ℕ) : ℝ) ≤
            ((∑ w ∈ I, (H.neighborFinset w ∩ (cert.V_bad \ W)).card : ℕ) : ℝ) := by
          push_cast; exact hsum_deg
        exact_mod_cast hR
      have hex_w : ∃ w ∈ I, cert.h_deg ≤ (H.neighborFinset w ∩ (cert.V_bad \ W)).card := by
        by_contra hno
        push Not at hno
        have hlt : ∑ w ∈ I, (H.neighborFinset w ∩ (cert.V_bad \ W)).card <
            ∑ _w ∈ I, cert.h_deg :=
          Finset.sum_lt_sum_of_nonempty hI_ne hno
        simp only [Finset.sum_const, smul_eq_mul] at hlt
        omega
      rcases hex_w with ⟨w, hwI, hw_deg⟩
      obtain ⟨X, hX_sub_N, hX_card⟩ := Finset.exists_subset_card_eq hw_deg
      have hwU : w ∈ U := hI_sub_U hwI
      have hw_not_bad : w ∉ cert.V_bad := by
        have hwRest : w ∈ cert.V_rest :=
          cert.hCas_union ▸ Finset.mem_union_right _ (hU_Bex hwU)
        exact Finset.disjoint_left.mp cert.hStage1_disj hwRest
      have hX_sub_VW : X ⊆ cert.V_bad \ W := hX_sub_N.trans Finset.inter_subset_right
      have hX_adj : ∀ x ∈ X, H.Adj w x := fun x hx =>
        (H.mem_neighborFinset w x).mp (Finset.mem_inter.mp (hX_sub_N hx)).1
      have hVbad_card_n : cert.V_bad.card ≤ cert.n :=
        le_trans (Finset.card_le_univ _) cert.hVcard
      -- Apply Theorem 1.3 (`linear_multiPath_rooted_absorber`) inside `H` on host `cert.V_bad`
      obtain ⟨S, hS_bad, hS_disjW, _, hS_card, hS_mpa⟩ :=
        linear_multiPath_rooted_absorber H cert.V_bad W X w (cert.a₀ * cert.t)
          cert.n cert.D cert.D_star cert.r₀
          hw_not_bad hWV hX_sub_VW hX_adj (hX_card.symm ▸ cert.hh_deg_ge2)
          cert.hBad_tough cert.hr₀ cert.hn hVbad_card_n cert.hD_star cert.hD
          (fun hXind => by
            -- Since `X ⊆ V_bad` is independent of size ≥ 2, `H[V_bad]` is noncomplete
            have hKnon : H.induce (cert.V_bad : Set HV) ≠ ⊤ := by
              intro htop
              have hX2 : 2 ≤ X.card := hX_card.symm ▸ cert.hh_deg_ge2
              obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ :=
                Finset.one_lt_card.mp (by omega : 1 < X.card)
              have h1 : x₁ ∈ cert.V_bad := (Finset.mem_sdiff.mp (hX_sub_VW hx₁)).1
              have h2 : x₂ ∈ cert.V_bad := (Finset.mem_sdiff.mp (hX_sub_VW hx₂)).1
              have hadj : (H.induce (cert.V_bad : Set HV)).Adj ⟨x₁, h1⟩ ⟨x₂, h2⟩ := by
                rw [htop]; exact fun h => hx12 (Subtype.mk.inj h)
              exact (isIndepSet_iff.mp hXind) x₁ hx₁ x₂ hx₂ hadj
            have hind_le := cert.hBad_tough.indepNum_le hKnon
            have hcard_coe : Fintype.card {x : HV // x ∈ (cert.V_bad : Set HV)} = cert.V_bad.card :=
              Fintype.card_coe cert.V_bad
            rw [hcard_coe] at hind_le
            have hat_pos : 0 < cert.a₀ * cert.t := mul_pos cert.ha₀_pos cert.ht_pos
            have hVbad_nR : (cert.V_bad.card : ℝ) ≤ (cert.n : ℝ) := by exact_mod_cast hVbad_card_n
            have hind_div : (indepNum (H.induce (cert.V_bad : Set HV)) : ℝ) ≤
                (cert.n : ℝ) / (cert.a₀ * cert.t) := by
              rw [le_div_iff₀ hat_pos]
              have h0 : (0 : ℝ) ≤ (indepNum (H.induce (cert.V_bad : Set HV)) : ℝ) :=
                Nat.cast_nonneg _
              linarith only [hind_le, hVbad_nR, h0]
            have hW_R : (W.card : ℝ) ≤
                (2 * (2 * cert.D * (100 * (cert.D_star + 2) ^ 2)) * R_bad.card : ℝ) := by
              have h1 : (W.card : ℝ) ≤ ((2 * s * R_bad.card : ℕ) : ℝ) := by
                exact_mod_cast hW_le_Rbad
              dsimp only [s, s_star] at h1
              push_cast at h1 ⊢
              exact h1
            have hD_pos : (0 : ℝ) < (cert.D : ℝ) := by
              have hlogn := (log_bounds_of_thirtySix cert.hn cert.hD_star).1
              have hD := cert.hD
              linarith only [hlogn, hD]
            have hlog_nonneg : 0 ≤ 6 * Real.log (cert.n : ℝ) / (cert.D : ℝ) := by
              have hlogn := (log_bounds_of_thirtySix cert.hn cert.hD_star).1
              positivity
            have hlayer_le : 6 * Real.log (cert.n : ℝ) / (cert.D : ℝ) * (cert.V_bad.card : ℝ) ≤
                6 * Real.log (cert.n : ℝ) / (cert.D : ℝ) * (cert.n : ℝ) :=
              mul_le_mul_of_nonneg_left hVbad_nR hlog_nonneg
            have hcoeff_nonneg : (0 : ℝ) ≤
                (5 * (10 * cert.D_star * (100 * (cert.D_star + 2) ^ 2)) : ℝ) := by positivity
            have hind_mul :
                (5 * (10 * cert.D_star * (100 * (cert.D_star + 2) ^ 2)) : ℝ) *
                  (indepNum (H.induce (cert.V_bad : Set HV)) : ℝ) ≤
                (5 * (10 * cert.D_star * (100 * (cert.D_star + 2) ^ 2)) : ℝ) *
                  ((cert.n : ℝ) / (cert.a₀ * cert.t)) :=
              mul_le_mul_of_nonneg_left hind_div hcoeff_nonneg
            rw [hX_card]
            have htb := cert.hTier1_budget
            linarith only [hW_R, hind_mul, hlayer_le, htb])
      exact ⟨w, hwU, S, ⟨hS_bad, hS_card, hS_mpa⟩, hS_disjW⟩)
  exact ⟨f_bad, hf_mem, hf_disj⟩

/-- **Theorem 1.1 Deterministic Assembly (Hamilton `u`-`v` Path):**
Combines Tier-2 Haxell (on `R_good` inside `V_good`) and Tier-1 Haxell (on `R_bad` inside `V_bad`)
with `hamiltonPath_of_disjoint_multiPathAbsorbers_deletePair` to produce `IsHamiltonPath G u v`. -/
theorem hamiltonPath_of_twoStageCertificate
    (hHaxell : HaxellBoundedRankHyp.{u})
    (hGallai : GallaiAPathHyp.{u})
    (hMenger : MengerTwoDisjointHyp.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (cert : TwoStagePartitionCertificate G u v) :
    IsHamiltonPath G u v := by
  classical
  let HV := {x : V // x ∉ ({u, v} : Finset V)}
  let H := deleteVerts G {u, v}
  let R_all : Finset HV := Finset.univ.biUnion cert.R
  let R_good : Finset HV := R_all ∩ cert.G_all
  let R_bad : Finset HV := R_all ∩ cert.B_ex
  let V_good : Finset HV := cert.V_rest \ R_all
  obtain ⟨f_good, hfg_spec, hfg_disj⟩ := tier2_haxell_matching hHaxell cert
  obtain ⟨f_bad, hfb_spec, hfb_disj⟩ := tier1_haxell_matching hHaxell cert
  have hR_sub_rest : R_all ⊆ cert.V_rest := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨i, _, hwi⟩
    exact cert.hR_sub i hwi
  have hR_part : ∀ w ∈ R_all, w ∈ R_good ∨ w ∈ R_bad := by
    intro w hw
    have hwRest : w ∈ cert.V_rest := hR_sub_rest hw
    rw [← cert.hCas_union, Finset.mem_union] at hwRest
    rcases hwRest with hG | hB
    · exact Or.inl (Finset.mem_inter.mpr ⟨hw, hG⟩)
    · exact Or.inr (Finset.mem_inter.mpr ⟨hw, hB⟩)
  let embH : H ↪g G := Embedding.induce _
  let valEmb : HV ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let S_H : HV → Finset HV := fun w => if w ∈ R_good then f_good w else f_bad w
  let S : V → Finset V := fun x =>
    if hx : x ∉ ({u, v} : Finset V) then (S_H ⟨x, hx⟩).map valEmb else ∅
  have hS_eq : ∀ w : HV, S w.1 = (S_H w).map valEmb := fun w => by
    dsimp only [S]
    rw [dif_pos w.2]
  refine hamiltonPath_of_disjoint_multiPathAbsorbers_deletePair hGallai hMenger G huv
    cert.R cert.iLast cert.hR_disj cert.hV₀_card cert.hq_pow cert.hR_tough cert.hR_expand
    cert.hu_close cert.hv_close S ?_ ?_ ?_
  · -- Support subset of `V₀ = univ \ R_all`
    intro w hw
    rw [hS_eq w]
    refine Finset.map_subset_map.mpr ?_
    dsimp only [S_H]
    split_ifs with hwG
    · have hsub := (hfg_spec w hwG).1
      intro z hz
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, (Finset.mem_sdiff.mp (hsub hz)).2⟩
    · have hwB : w ∈ R_bad := (hR_part w hw).resolve_left hwG
      have hsub := (hfb_spec w hwB).1
      intro z hz
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzR => ?_⟩
      exact Finset.disjoint_left.mp cert.hStage1_disj (hR_sub_rest hzR) (hsub hz)
  · -- Pairwise disjointness across `R_all = R_good ⊔ R_bad`
    intro w₁ hw₁ w₂ hw₂ hne
    rw [hS_eq w₁, hS_eq w₂]
    suffices hdisj : Disjoint (S_H w₁) (S_H w₂) by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨b, hb, hba⟩
      exact Finset.disjoint_left.mp hdisj ha (valEmb.injective hba ▸ hb)
    dsimp only [S_H]
    by_cases h1 : w₁ ∈ R_good <;> by_cases h2 : w₂ ∈ R_good
    · simp only [h1, h2, ↓reduceIte]
      exact hfg_disj w₁ h1 w₂ h2 hne
    · simp only [h1, h2, ↓reduceIte]
      have h2B : w₂ ∈ R_bad := (hR_part w₂ hw₂).resolve_left h2
      have hsub1 : f_good w₁ ⊆ cert.V_rest := (hfg_spec w₁ h1).1.trans Finset.sdiff_subset
      exact cert.hStage1_disj.mono hsub1 (hfb_spec w₂ h2B).1
    · simp only [h1, h2, ↓reduceIte]
      have h1B : w₁ ∈ R_bad := (hR_part w₁ hw₁).resolve_left h1
      have hsub2 : f_good w₂ ⊆ cert.V_rest := (hfg_spec w₂ h2).1.trans Finset.sdiff_subset
      exact (cert.hStage1_disj.mono hsub2 (hfb_spec w₁ h1B).1).symm
    · simp only [h1, h2, ↓reduceIte]
      have h1B : w₁ ∈ R_bad := (hR_part w₁ hw₁).resolve_left h1
      have h2B : w₂ ∈ R_bad := (hR_part w₂ hw₂).resolve_left h2
      exact hfb_disj w₁ h1B w₂ h2B hne
  · -- MultiPathAbsorber in `G`
    intro w hw
    rw [hS_eq w]
    have hmpaH : MultiPathAbsorber H w (S_H w) := by
      dsimp only [S_H]
      split_ifs with hwG
      · exact (hfg_spec w hwG).2.toMultiPathAbsorber
      · exact (hfb_spec w ((hR_part w hw).resolve_left hwG)).2.2
    exact hmpaH.map_embedding embH

/-- **Theorem 1.1 Deterministic Assembly (Hamilton-Connectedness):**
A `(t + 1)`-tough finite graph (`t ≥ 1/2`) is Hamilton-connected whenever every noncomplete pair
deletion `G - {u, v}` (for noncomplete `G`) admits a `TwoStagePartitionCertificate`. -/
theorem hamiltonConnected_of_twoStageCertificate
    (hHaxell : HaxellBoundedRankHyp.{u})
    (hGallai : GallaiAPathHyp.{u})
    (hMenger : MengerTwoDisjointHyp.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {t : ℝ}
    (ht_half : (1 / 2 : ℝ) ≤ t)
    (hTough : IsTough G (t + 1))
    (hCert : G ≠ ⊤ → ∀ u v : V, u ≠ v → deleteVerts G {u, v} ≠ ⊤ →
      Nonempty (TwoStagePartitionCertificate G u v)) :
    IsHamiltonConnected G := by
  by_cases htop : G = ⊤
  · exact complete_hamiltonConnected htop
  · intro u v huv
    by_cases hHtop : deleteVerts G {u, v} = ⊤
    · exact hTough.hamiltonPath_of_deletePair_complete htop ht_half huv hHtop
    · obtain ⟨cert⟩ := hCert htop u v huv hHtop
      exact hamiltonPath_of_twoStageCertificate hHaxell hGallai hMenger huv cert

/-- **Varying-`j` Deletion Corollary Wrapper (`jHamiltonConnected_of_twoStageCertificate`):**
Combines `hamiltonConnected_of_twoStageCertificate` with `jHamiltonConnected_of_tough_threshold`:
for any monotone threshold `τ₀ : ℕ → ℝ` (`τ₀ m ≥ 3/2` for `m ≥ N₀`) above which noncomplete
`τ₀(m)`-tough graphs possess two-stage certificates, every `n`-vertex graph with
`IsTough G (τ₀ n + j / 2)` is `j`-Hamilton-connected (for arbitrary varying `j` when
`N₀ ≤ 2 * τ₀ n + 2`, or whenever `N₀ ≤ n - j`). -/
theorem jHamiltonConnected_of_twoStageCertificate
    (hHaxell : HaxellBoundedRankHyp.{u})
    (hGallai : GallaiAPathHyp.{u})
    (hMenger : MengerTwoDisjointHyp.{u})
    {V : Type u} [Fintype V] {G : SimpleGraph V}
    {τ₀ : ℕ → ℝ} {N₀ j : ℕ}
    (hmono : Monotone τ₀)
    (hτ_ge : ∀ m : ℕ, N₀ ≤ m → (3 / 2 : ℝ) ≤ τ₀ m)
    (hCertFamily : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      N₀ ≤ Fintype.card W → IsTough H (τ₀ (Fintype.card W)) → H ≠ ⊤ →
      ∀ u v : W, u ≠ v → deleteVerts H {u, v} ≠ ⊤ →
      Nonempty (TwoStagePartitionCertificate H u v))
    (hOrder : N₀ ≤ Fintype.card V - j ∨ (N₀ : ℝ) ≤ 2 * τ₀ (Fintype.card V) + 2)
    (hTough : IsTough G (τ₀ (Fintype.card V) + (j : ℝ) / 2)) :
    IsJHamiltonConnected G j := by
  refine jHamiltonConnected_of_tough_threshold hmono ?_ hOrder hTough
  intro W _ H hWcard hHTough
  classical
  have hge := hτ_ge (Fintype.card W) hWcard
  have hHTough' : IsTough H ((τ₀ (Fintype.card W) - 1) + 1) := by
    simpa only [sub_add_cancel] using hHTough
  exact hamiltonConnected_of_twoStageCertificate hHaxell hGallai hMenger H
    (by linarith only [hge]) hHTough' (hCertFamily H hWcard hHTough)

end TwoStageAssembly

end SubSqrtToughness
