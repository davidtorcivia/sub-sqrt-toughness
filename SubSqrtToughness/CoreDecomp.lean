import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Metric
import SubSqrtToughness.Defs

/-!
# Weighted Robust-Diameter Decomposition and Dense Robust Cores

Formalizes Section 2.1 of the paper for `SubSqrtToughness`:

1. **Scale and logarithm bounds for `n ≥ 5`:**
   `log_gt_of_five_le`, `log_log_gt_of_five_le`, `Dprime_ge_of_five_le`, `Daux_ge_of_five_le`.
2. **`IsRobust` and connected-component infrastructure:**
   `IsRobust.of_iso`, `IsRobust.mono_D`, `IsRobust.mono_f`, `IsRobust.of_deleteVerts`,
   `IsRobust.connected`, `IsRobust.deleteVerts_connected`, `IsRobust.degree_gt`,
   `compVerts`, `compVertsIso`, `numComponents_deleteVerts_le_indepNum`.
3. **Lemma 2.4 (`exists_weighted_robust_decomp`):**
   Vertex-weighted robust-diameter decomposition bounding `|Z ∩ N'| ≤ 2 f (M - 1) + (1/15) |N'|`
   with every surviving component `(Dprime n, f)`-robust.
4. **Lemma 2.5 (`exists_dense_robust_core`, `exists_dense_robust_core_edgeFinset`):**
   Mader-style potential extraction yielding an induced subgraph `J = G[U]` with `|U| > 18 f`,
   minimum degree `> f`, and `(Daux n, f)`-robustness whenever `e(G) > 20 f |V|`.
-/

namespace SubSqrtToughness

open SimpleGraph Finset

/-! ## 1. Elementary Real, Logarithm, and Scale Bounds -/

section RealBounds

private lemma exp_sub_one_le_two_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ 2 * t := by
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hneg : 1 - t ≤ Real.exp (-t) := by
    linarith [Real.add_one_le_exp (-t)]
  have hmul : (1 - t) * Real.exp t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hneg hexp_pos.le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have hquad : (1 - t) * Real.exp t ≤ (1 - t) * (1 + 2 * t) := by
    have : 0 ≤ t * (1 - 2 * t) := mul_nonneg h0 (by linarith)
    nlinarith
  have hpos : 0 < 1 - t := by linarith
  have hle : Real.exp t ≤ 1 + 2 * t := le_of_mul_le_mul_left hquad hpos
  linarith

/-- For `n ≥ 5`, `1.6094 < ln n`. -/
lemma log_gt_of_five_le {n : ℕ} (hn : 5 ≤ n) : (1.6094 : ℝ) < Real.log (n : ℝ) := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hpow : (128 / 125 : ℝ) < (1.00297 : ℝ) ^ 8 := by norm_num
  have hlog_ratio : Real.log (128 / 125 : ℝ) < 0.02376 := by
    have h1 := Real.log_lt_log (by norm_num) hpow
    rw [Real.log_pow] at h1
    have h2 : Real.log (1.00297 : ℝ) ≤ 0.00297 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.00297 by norm_num)
      linarith
    push_cast at h1
    linarith
  have hlog5_eq : Real.log (128 / 125 : ℝ) = 7 * Real.log 2 - 3 * Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num,
      show (125 : ℝ) = (5 : ℝ) ^ 3 by norm_num,
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlog5 : (1.6094 : ℝ) < Real.log 5 := by linarith
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact lt_of_lt_of_le hlog5 (Real.log_le_log (by norm_num) hn5)

/-- For `n ≥ 5`, `0.4758 < ln (ln n)`. -/
lemma log_log_gt_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    (0.4758 : ℝ) < Real.log (Real.log (n : ℝ)) := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpow : Real.exp 1 / (1.6094 : ℝ) ^ 2 < (1.003023 : ℝ) ^ 16 := by
    have hnum : (2.7182818286 : ℝ) / (1.6094 : ℝ) ^ 2 < (1.003023 : ℝ) ^ 16 := by norm_num
    have hdiv : Real.exp 1 / (1.6094 : ℝ) ^ 2 < (2.7182818286 : ℝ) / (1.6094 : ℝ) ^ 2 :=
      div_lt_div_of_pos_right he (by norm_num)
    linarith
  have hlog_ratio : Real.log (Real.exp 1 / (1.6094 : ℝ) ^ 2) < 0.048368 := by
    have hpos : 0 < Real.exp 1 / (1.6094 : ℝ) ^ 2 := div_pos (Real.exp_pos 1) (by norm_num)
    have h1 := Real.log_lt_log hpos hpow
    rw [Real.log_pow] at h1
    have h2 : Real.log (1.003023 : ℝ) ≤ 0.003023 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.003023 by norm_num)
      linarith
    push_cast at h1
    linarith
  have hlog_eq : Real.log (Real.exp 1 / (1.6094 : ℝ) ^ 2) = 1 - 2 * Real.log (1.6094 : ℝ) := by
    rw [Real.log_div (Real.exp_pos 1).ne' (by norm_num), Real.log_exp, Real.log_pow]
    push_cast
    ring
  have hlog16094 : (0.4758 : ℝ) < Real.log (1.6094 : ℝ) := by linarith
  have hlogn : (1.6094 : ℝ) < Real.log (n : ℝ) := log_gt_of_five_le hn
  exact lt_trans hlog16094 (Real.log_lt_log (by norm_num) hlogn)

/-- For `n ≥ 5`, `1532 ≤ Dprime n`. -/
lemma Dprime_ge_of_five_le {n : ℕ} (hn : 5 ≤ n) : 1532 ≤ Dprime n := by
  have h1 : (1.6094 : ℝ) < Real.log (n : ℝ) := log_gt_of_five_le hn
  have h2 : (0.4758 : ℝ) < Real.log (Real.log (n : ℝ)) := log_log_gt_of_five_le hn
  have hlt : (1531 : ℝ) < 2000 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by nlinarith
  have hle : 2000 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (Dprime n : ℝ) :=
    Nat.le_ceil _
  have hnat : 1531 < Dprime n := by exact_mod_cast lt_of_lt_of_le hlt hle
  omega

/-- For `n ≥ 5`, `77 ≤ Daux n`. -/
lemma Daux_ge_of_five_le {n : ℕ} (hn : 5 ≤ n) : 77 ≤ Daux n := by
  have h1 : (1.6094 : ℝ) < Real.log (n : ℝ) := log_gt_of_five_le hn
  have h2 : (0.4758 : ℝ) < Real.log (Real.log (n : ℝ)) := log_log_gt_of_five_le hn
  have hlt : (76 : ℝ) < 100 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by nlinarith
  have hle : 100 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (Daux n : ℝ) :=
    Nat.le_ceil _
  have hnat : 76 < Daux n := by exact_mod_cast lt_of_lt_of_le hlt hle
  omega

private lemma exists_log_drop_le_of_decay {x : ℕ → ℝ} {r : ℕ} {α : ℝ}
    (hr : 0 < r) (hα1 : α < 1) (hx0 : 0 ≤ x 0)
    (hbound : Real.exp (-((r : ℝ) * α)) * x 0 ≤ x r) :
    ∃ j < r, x j - x (j + 1) ≤ α * x j := by
  by_contra hnot
  push Not at hnot
  have h1α_pos : 0 < 1 - α := by linarith
  have hstep : ∀ j < r, x (j + 1) < (1 - α) * x j := by
    intro j hj
    linarith [hnot j hj]
  have hpow_lt : ∀ k, 1 ≤ k → k ≤ r → x k < (1 - α) ^ k * x 0 := by
    intro k hk1 hkr
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
      · simpa [pow_one] using hstep 0 hkr
      · have hm := ih hmpos (Nat.le_of_succ_le hkr)
        calc x (m + 1) < (1 - α) * x m := hstep m (Nat.lt_of_succ_le hkr)
          _ < (1 - α) * ((1 - α) ^ m * x 0) := mul_lt_mul_of_pos_left hm h1α_pos
          _ = (1 - α) ^ (m + 1) * x 0 := by ring
  have hxr_lt : x r < (1 - α) ^ r * x 0 := hpow_lt r hr le_rfl
  have hexp_ge : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
  have hpow_le : (1 - α) ^ r ≤ Real.exp (-((r : ℝ) * α)) := by
    calc (1 - α) ^ r ≤ Real.exp (-α) ^ r := pow_le_pow_left₀ h1α_pos.le hexp_ge r
      _ = Real.exp ((r : ℕ) * (-α)) := (Real.exp_nat_mul (-α) r).symm
      _ = Real.exp (-((r : ℝ) * α)) := by ring_nf
  have hle : (1 - α) ^ r * x 0 ≤ Real.exp (-((r : ℝ) * α)) * x 0 :=
    mul_le_mul_of_nonneg_right hpow_le hx0
  linarith

private lemma mul_log_sub_le {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
    (a + d) * Real.log (a + d) - a * Real.log a ≤ d * (Real.log (a + d) + 1) := by
  have had : 0 < a + d := by linarith
  have hlog_div : Real.log ((a + d) / a) = Real.log (a + d) - Real.log a :=
    Real.log_div had.ne' ha.ne'
  have hle : Real.log ((a + d) / a) ≤ (a + d) / a - 1 :=
    Real.log_le_sub_one_of_pos (div_pos had ha)
  have hmul : a * Real.log ((a + d) / a) ≤ d := by
    have h := mul_le_mul_of_nonneg_left hle ha.le
    have hrhs : a * ((a + d) / a - 1) = d := by field_simp [ha.ne']; ring
    linarith
  rw [hlog_div] at hmul
  nlinarith

end RealBounds

/-! ## 2. `IsRobust` Helpers and Component-Vertex Infrastructure -/

section RobustHelpers

/-- Robustness is preserved under graph isomorphism. -/
lemma IsRobust.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {D f : ℕ}
    (iso : G ≃g H) (h : IsRobust G D f) : IsRobust H D f := by
  intro F hF u v
  let F' : Finset V := F.map iso.symm.toEquiv.toEmbedding
  have hF' : F'.card ≤ f := by simpa [F'] using hF
  let e : {x : V // x ∉ F'} ≃ {y : W // y ∉ F} :=
    { toFun := fun x => ⟨iso x.1, fun hy =>
        x.2 (Finset.mem_map.mpr ⟨iso x.1, hy, iso.symm_apply_apply x.1⟩)⟩
      invFun := fun y => ⟨iso.symm y.1, fun hx => by
        rcases Finset.mem_map.mp hx with ⟨z, hz, hzy⟩
        exact y.2 (iso.symm.injective hzy ▸ hz)⟩
      left_inv := fun x => Subtype.ext (iso.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (iso.apply_symm_apply y.1) }
  let iso' : deleteVerts G F' ≃g deleteVerts H F :=
    { toEquiv := e
      map_rel_iff' := fun {_ _} => iso.map_rel_iff }
  obtain ⟨p, hp, hlen⟩ := h F' hF' (iso'.symm u) (iso'.symm v)
  refine ⟨(p.map iso'.toHom).copy (iso'.apply_symm_apply u) (iso'.apply_symm_apply v), ?_, ?_⟩
  · exact Walk.IsPath.mk' (by rw [Walk.support_copy]; exact (hp.map iso'.injective).support_nodup)
  · rw [Walk.length_copy, Walk.length_map]; exact hlen

/-- Monotonicity of `(D, f)`-robustness in the diameter bound `D`. -/
lemma IsRobust.mono_D {V : Type*} {G : SimpleGraph V} {D₁ D₂ f : ℕ}
    (h : IsRobust G D₁ f) (hD : D₁ ≤ D₂) : IsRobust G D₂ f := by
  intro F hF u v
  obtain ⟨p, hp, hlen⟩ := h F hF u v
  exact ⟨p, hp, le_trans hlen hD⟩

/-- Antitonicity of `(D, f)`-robustness in the deletion budget `f`. -/
lemma IsRobust.mono_f {V : Type*} {G : SimpleGraph V} {D f₁ f₂ : ℕ}
    (h : IsRobust G D f₂) (hf : f₁ ≤ f₂) : IsRobust G D f₁ := by
  intro F hF u v
  exact h F (le_trans hF hf) u v

/-- Iterated vertex deletion is isomorphic to a single union deletion. -/
private def deleteVertsDeleteIso {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (F : Finset V) (L : Finset {v : V // v ∉ F}) :
    deleteVerts (deleteVerts G F) L ≃g deleteVerts G (F ∪ L.image Subtype.val) where
  toEquiv :=
    { toFun := fun x => ⟨x.1.1, by
        intro hmem
        rcases Finset.mem_union.mp hmem with hF | hL
        · exact x.1.2 hF
        · rcases Finset.mem_image.mp hL with ⟨z, hz, hzval⟩
          exact x.2 (Subtype.ext hzval ▸ hz)⟩
      invFun := fun y =>
        ⟨⟨y.1, fun hF => y.2 (Finset.mem_union_left _ hF)⟩,
          fun hL => y.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem Subtype.val hL))⟩
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl }
  map_rel_iff' := Iff.rfl

/-- Deleting at most `k` vertices from a `(D, f + k)`-robust graph yields a `(D, f)`-robust graph. -/
lemma IsRobust.of_deleteVerts {V : Type*} {G : SimpleGraph V} {D f k : ℕ}
    (h : IsRobust G D (f + k)) {S : Finset V} (hS : S.card ≤ k) :
    IsRobust (deleteVerts G S) D f := by
  classical
  intro F hF u v
  let T : Finset V := S ∪ F.image Subtype.val
  have hT : T.card ≤ f + k := by
    calc T.card ≤ S.card + (F.image Subtype.val).card := Finset.card_union_le _ _
      _ ≤ k + F.card := Nat.add_le_add hS Finset.card_image_le
      _ ≤ f + k := by omega
  let iso := deleteVertsDeleteIso G S F
  obtain ⟨p, hp, hlen⟩ := h T hT (iso u) (iso v)
  refine ⟨(p.map iso.symm.toHom).copy (iso.symm_apply_apply u) (iso.symm_apply_apply v), ?_, ?_⟩
  · exact Walk.IsPath.mk'
      (by rw [Walk.support_copy]; exact (hp.map iso.symm.injective).support_nodup)
  · rw [Walk.length_copy, Walk.length_map]; exact hlen

/-- Deleting at most `f` vertices from a `(D, f)`-robust graph leaves a connected graph whenever it
is nonempty. -/
lemma IsRobust.deleteVerts_connected {V : Type*} {G : SimpleGraph V} {D f : ℕ}
    (h : IsRobust G D f) {S : Finset V} (hS : S.card ≤ f)
    (hne : Nonempty {x : V // x ∉ S}) : (deleteVerts G S).Connected := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨p, _, _⟩ := h S hS u v
  exact p.reachable

/-- Any nonempty `(D, f)`-robust graph is connected. -/
lemma IsRobust.connected {V : Type*} [Nonempty V] {G : SimpleGraph V} {D f : ℕ}
    (h : IsRobust G D f) : G.Connected := by
  have hne : Nonempty {x : V // x ∉ (∅ : Finset V)} :=
    ⟨⟨Classical.arbitrary V, Finset.notMem_empty _⟩⟩
  have hconn := h.deleteVerts_connected (S := ∅) (by simp) hne
  exact (deleteVertsEmptyIso G).connected_iff.mp hconn

/-- Every vertex in a `(D, f)`-robust graph on at least `f + 2` vertices has degree strictly greater
than `f`. -/
lemma IsRobust.degree_gt {V : Type*} [Fintype V] {G : SimpleGraph V} {D f : ℕ}
    (h : IsRobust G D f) (hcard : f + 2 ≤ Fintype.card V) (v : V) :
    f < Nat.card (G.neighborSet v) := by
  classical
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
    ← G.card_neighborFinset_eq_degree]
  by_contra hle
  push Not at hle
  let F : Finset V := G.neighborFinset v
  have hFcard : F.card ≤ f := hle
  have hvF : v ∉ F := by simp [F]
  have hrem_card : 2 ≤ (Finset.univ \ F).card := by
    have h1 : (Finset.univ \ F).card + F.card = Fintype.card V := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F), Finset.card_univ]
    omega
  have hrem_erase : 0 < ((Finset.univ \ F).erase v).card := by
    have hvmem : v ∈ Finset.univ \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvF⟩
    rw [Finset.card_erase_of_mem hvmem]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hrem_erase
  have hwne : w ≠ v := (Finset.mem_erase.mp hw).1
  have hwF : w ∉ F := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hw).2).2
  obtain ⟨p, _, _⟩ := h F hFcard ⟨v, hvF⟩ ⟨w, hwF⟩
  have hne : (⟨v, hvF⟩ : {x : V // x ∉ F}) ≠ ⟨w, hwF⟩ :=
    fun heq => hwne (congrArg Subtype.val heq).symm
  obtain ⟨z, hz⟩ := p.reachable.nonempty_neighborSet_left hne
  exact z.2 ((G.mem_neighborFinset v z.1).mpr hz)

/-- A finite graph has at least one connected component iff its vertex type is nonempty. -/
lemma one_le_numComponents_iff_nonempty {V : Type*} [Finite V] (G : SimpleGraph V) :
    1 ≤ numComponents G ↔ Nonempty V := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [numComponents, Nat.card_eq_fintype_card]
  constructor
  · intro h
    obtain ⟨C⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card G.ConnectedComponent)
    obtain ⟨v, _⟩ := C.exists_rep
    exact ⟨v⟩
  · intro _
    exact Fintype.card_pos

/-- The vertex set in `V` of a connected component `C` of `deleteVerts K Z`. -/
noncomputable def compVerts {V : Type*} [Fintype V] (K : SimpleGraph V) (Z : Finset V)
    (C : (deleteVerts K Z).ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter (fun v : V =>
    ∃ hv : v ∉ Z, (deleteVerts K Z).connectedComponentMk ⟨v, hv⟩ = C)

@[simp]
lemma mem_compVerts {V : Type*} [Fintype V] {K : SimpleGraph V} {Z : Finset V}
    {C : (deleteVerts K Z).ConnectedComponent} {v : V} :
    v ∈ compVerts K Z C ↔ ∃ hv : v ∉ Z, (deleteVerts K Z).connectedComponentMk ⟨v, hv⟩ = C := by
  classical
  simp [compVerts]

lemma compVerts_nonempty {V : Type*} [Fintype V] (K : SimpleGraph V) (Z : Finset V)
    (C : (deleteVerts K Z).ConnectedComponent) : (compVerts K Z C).Nonempty := by
  exact ⟨C.out.1, mem_compVerts.mpr ⟨C.out.2, C.out_eq⟩⟩

lemma compVerts_disjoint_Z {V : Type*} [Fintype V] (K : SimpleGraph V) (Z : Finset V)
    (C : (deleteVerts K Z).ConnectedComponent) : Disjoint (compVerts K Z C) Z := by
  rw [Finset.disjoint_left]
  intro v hv hvZ
  rcases mem_compVerts.mp hv with ⟨hnotZ, _⟩
  exact hnotZ hvZ

lemma compVerts_pairwise_disjoint {V : Type*} [Fintype V] (K : SimpleGraph V) (Z : Finset V)
    {C₁ C₂ : (deleteVerts K Z).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (compVerts K Z C₁) (compVerts K Z C₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rcases mem_compVerts.mp hv₁ with ⟨_, hC1⟩
  rcases mem_compVerts.mp hv₂ with ⟨_, hC2⟩
  exact hne (hC1.symm.trans hC2)

lemma compVerts_no_edges {V : Type*} [Fintype V] (K : SimpleGraph V) (Z : Finset V)
    {C₁ C₂ : (deleteVerts K Z).ConnectedComponent} (hne : C₁ ≠ C₂)
    {u v : V} (hu : u ∈ compVerts K Z C₁) (hv : v ∈ compVerts K Z C₂) : ¬ K.Adj u v := by
  intro hadj
  rcases mem_compVerts.mp hu with ⟨huZ, hC1⟩
  rcases mem_compVerts.mp hv with ⟨hvZ, hC2⟩
  have hadj' : (deleteVerts K Z).Adj ⟨u, huZ⟩ ⟨v, hvZ⟩ := hadj
  have heq : (deleteVerts K Z).connectedComponentMk ⟨u, huZ⟩ =
      (deleteVerts K Z).connectedComponentMk ⟨v, hvZ⟩ :=
    ConnectedComponent.sound hadj'.reachable
  exact hne (hC1.symm.trans (heq.trans hC2))

lemma biUnion_compVerts {V : Type*} [Fintype V] [DecidableEq V] (K : SimpleGraph V) (Z : Finset V)
    [Fintype (deleteVerts K Z).ConnectedComponent] :
    Finset.univ.biUnion (compVerts K Z) = Finset.univ \ Z := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_compVerts, Finset.mem_sdiff]
  constructor
  · rintro ⟨_, hv, _⟩; exact hv
  · intro hv; exact ⟨(deleteVerts K Z).connectedComponentMk ⟨v, hv⟩, hv, rfl⟩

/-- Canonical isomorphism between `C.toSimpleGraph` and `K.induce (compVerts K Z C : Set V)`. -/
noncomputable def compVertsIso {V : Type*} [Fintype V] (K : SimpleGraph V) (Z : Finset V)
    (C : (deleteVerts K Z).ConnectedComponent) :
    C.toSimpleGraph ≃g K.induce (compVerts K Z C : Set V) where
  toEquiv :=
    { toFun := fun x => ⟨x.1.1, mem_compVerts.mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun y =>
        have hy := mem_compVerts.mp y.2
        ⟨⟨y.1, hy.choose⟩, hy.choose_spec⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  map_rel_iff' := Iff.rfl

/-- Selecting one representative per component of `deleteVerts K Z` bounds the component count by
`indepNum K`. -/
lemma numComponents_deleteVerts_le_indepNum {V : Type*} [Fintype V]
    (K : SimpleGraph V) (Z : Finset V) :
    numComponents (deleteVerts K Z) ≤ indepNum K := by
  classical
  let _ : Fintype (deleteVerts K Z).ConnectedComponent := Fintype.ofFinite _
  let f : (deleteVerts K Z).ConnectedComponent → V := fun C => C.out.1
  have hf_inj : Function.Injective f := by
    intro C₁ C₂ hEq
    have hsub : C₁.out = C₂.out := Subtype.ext hEq
    rw [← C₁.out_eq, ← C₂.out_eq, hsub]
  let I : Finset V := Finset.univ.image f
  have hI_indep : IsIndepSet K I := by
    rw [isIndepSet_iff]
    intro u hu v hv hadj
    rcases Finset.mem_image.mp hu with ⟨C₁, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨C₂, _, rfl⟩
    have hne : C₁ ≠ C₂ := by
      rintro rfl
      exact K.loopless.irrefl _ hadj
    exact compVerts_no_edges K Z hne (mem_compVerts.mpr ⟨C₁.out.2, C₁.out_eq⟩)
      (mem_compVerts.mpr ⟨C₂.out.2, C₂.out_eq⟩) hadj
  calc numComponents (deleteVerts K Z)
      = Fintype.card (deleteVerts K Z).ConnectedComponent := numComponents_eq_fintype_card _
    _ = I.card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
    _ ≤ indepNum K := card_le_indepNum hI_indep

end RobustHelpers

/-! ## 3. Weighted Potential, Component Splitting, and Ball Isolation -/

section WeightedPotentialInfra

/-- Total weight of a finite vertex subset under a weight function `w : W → ℕ`. -/
private def finsetWeight {W : Type*} (w : W → ℕ) (S : Finset W) : ℕ :=
  ∑ x ∈ S, w x

/-- Total weight of all vertices of a finite type `W`. -/
private def totalWeight {W : Type*} [Fintype W] (w : W → ℕ) : ℕ :=
  ∑ x : W, w x

/-- Total weight of a connected component under a weight function `w : W → ℕ`. -/
private noncomputable def compWeight {W : Type*} [Finite W] {G : SimpleGraph W}
    (w : W → ℕ) (C : G.ConnectedComponent) : ℕ := by
  letI : Fintype C := Fintype.ofFinite _
  exact ∑ x : C, w x.1

private lemma compWeight_eq {W : Type*} [Finite W] {G : SimpleGraph W}
    (w : W → ℕ) (C : G.ConnectedComponent) [Fintype C] :
    compWeight w C = ∑ x : C, w x.1 := by
  unfold compWeight
  exact Finset.sum_congr (by congr; exact Subsingleton.elim _ _) (fun _ _ => rfl)

private lemma compWeight_pos {W : Type*} [Finite W] {G : SimpleGraph W}
    {w : W → ℕ} (hw : ∀ x, 1 ≤ w x) (C : G.ConnectedComponent) :
    0 < compWeight w C := by
  let _ : Fintype C := Fintype.ofFinite _
  rw [compWeight_eq]
  let rep : C := ⟨C.out, C.out_eq⟩
  have h1 : w rep.1 ≤ ∑ x : C, w x.1 :=
    Finset.single_le_sum (f := fun x : C => w x.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ rep)
  have h2 := hw rep.1
  omega

private lemma compWeight_congr_iso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (wG : V → ℕ) (wH : W → ℕ)
    {C : G.ConnectedComponent} {D : H.ConnectedComponent}
    (iso : C.toSimpleGraph ≃g D.toSimpleGraph)
    (hw : ∀ x : C, wH (iso x).1 = wG x.1) :
    compWeight wG C = compWeight wH D := by
  let _ : Fintype C := Fintype.ofFinite _
  let _ : Fintype D := Fintype.ofFinite _
  rw [compWeight_eq, compWeight_eq]
  exact Fintype.sum_equiv iso.toEquiv (fun x : C => wG x.1) (fun y : D => wH y.1)
    (fun x => (hw x).symm)

private lemma sum_compWeight {W : Type*} [Fintype W] (G : SimpleGraph W) (w : W → ℕ)
    [Fintype G.ConnectedComponent] :
    ∑ C : G.ConnectedComponent, compWeight w C = totalWeight w := by
  classical
  have hC : ∀ C : G.ConnectedComponent,
      compWeight w C = ∑ x ∈ Finset.univ.filter (fun v : W => G.connectedComponentMk v = C), w x := by
    intro C
    let _ : Fintype C := Fintype.ofFinite _
    rw [compWeight_eq]
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
    · intro x₁ _ x₂ _ hEq; exact Subtype.ext hEq
    · intro v hv; exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  simp_rw [hC]
  rw [← Finset.sum_biUnion]
  · unfold totalWeight
    congr 1
    ext v
    simp
  · intro C₁ _ C₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne (((Finset.mem_filter.mp hv₁).2).symm.trans (Finset.mem_filter.mp hv₂).2)

private lemma compWeight_le_total {W : Type*} [Fintype W] {G : SimpleGraph W}
    (w : W → ℕ) (C : G.ConnectedComponent) :
    compWeight w C ≤ totalWeight w := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [← sum_compWeight G w]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ C)

/-- Weighted entropy potential `w(C) ln w(C)` of a single connected component. -/
private noncomputable def compPot {W : Type*} [Finite W] {G : SimpleGraph W}
    (w : W → ℕ) (C : G.ConnectedComponent) : ℝ :=
  (compWeight w C : ℝ) * Real.log (compWeight w C : ℝ)

/-- Weighted entropy potential `∑_C w(C) ln w(C)` of a finite graph. -/
private noncomputable def graphPot {W : Type*} [Finite W] (w : W → ℕ) (G : SimpleGraph W) : ℝ := by
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  exact ∑ C : G.ConnectedComponent, compPot w C

private lemma graphPot_eq {W : Type*} [Finite W] (w : W → ℕ) (G : SimpleGraph W)
    [Fintype G.ConnectedComponent] :
    graphPot w G = ∑ C : G.ConnectedComponent, compPot w C := by
  unfold graphPot
  exact Finset.sum_congr (by congr; exact Subsingleton.elim _ _) (fun _ _ => rfl)

private lemma compPot_nonneg {W : Type*} [Finite W] {G : SimpleGraph W}
    {w : W → ℕ} (hw : ∀ x, 1 ≤ w x) (C : G.ConnectedComponent) :
    0 ≤ compPot w C := by
  unfold compPot
  have h1 : (1 : ℝ) ≤ (compWeight w C : ℝ) := by exact_mod_cast compWeight_pos hw C
  exact mul_nonneg (by linarith) (Real.log_nonneg h1)

private lemma graphPot_nonneg {W : Type*} [Finite W] {w : W → ℕ} (hw : ∀ x, 1 ≤ w x)
    (G : SimpleGraph W) : 0 ≤ graphPot w G := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [graphPot_eq]
  exact Finset.sum_nonneg fun C _ => compPot_nonneg hw C

private lemma graphPot_le_total_mul_log {W : Type*} [Fintype W] {w : W → ℕ} (hw : ∀ x, 1 ≤ w x)
    (G : SimpleGraph W) {M : ℝ} (hM : (totalWeight w : ℝ) ≤ M) :
    graphPot w G ≤ (totalWeight w : ℝ) * Real.log M := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [graphPot_eq]
  have hsum :
      ∑ C : G.ConnectedComponent, compPot w C ≤
        ∑ C : G.ConnectedComponent, (compWeight w C : ℝ) * Real.log M := by
    refine Finset.sum_le_sum fun C _ => ?_
    unfold compPot
    have hcpos : (0 : ℝ) < (compWeight w C : ℝ) := by exact_mod_cast compWeight_pos hw C
    have hcM : (compWeight w C : ℝ) ≤ M :=
      le_trans (by exact_mod_cast compWeight_le_total w C) hM
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hcpos hcM) hcpos.le
  calc ∑ C : G.ConnectedComponent, compPot w C
      ≤ ∑ C : G.ConnectedComponent, (compWeight w C : ℝ) * Real.log M := hsum
    _ = (∑ C : G.ConnectedComponent, (compWeight w C : ℝ)) * Real.log M :=
        (Finset.sum_mul _ _ _).symm
    _ = (totalWeight w : ℝ) * Real.log M := by
        rw [← Nat.cast_sum, sum_compWeight]

private lemma totalWeight_subtype_le {W : Type*} [Fintype W] (w : W → ℕ) (S : Finset W)
    [Fintype {x : W // x ∉ S}] :
    totalWeight (fun x : {x : W // x ∉ S} => w x.1) ≤ totalWeight w := by
  classical
  unfold totalWeight
  have h1 : ∑ x : {x : W // x ∉ S}, w x.1 = ∑ x ∈ Finset.univ \ S, w x := by
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩
    · intro x₁ _ x₂ _ hEq; exact Subtype.ext hEq
    · intro v hv; exact ⟨⟨v, (Finset.mem_sdiff.mp hv).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [h1]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private lemma graphPot_deleteVerts_le_self {W : Type*} [Fintype W] {w : W → ℕ}
    (hw : ∀ x, 1 ≤ w x) (G : SimpleGraph W) (S : Finset W) :
    graphPot (fun x : {v : W // v ∉ S} => w x.1) (deleteVerts G S) ≤
      (totalWeight w : ℝ) * Real.log (totalWeight w : ℝ) := by
  classical
  have hsub : totalWeight (fun x : {v : W // v ∉ S} => w x.1) ≤ totalWeight w :=
    totalWeight_subtype_le w S
  have hsubR : (totalWeight (fun x : {v : W // v ∉ S} => w x.1) : ℝ) ≤ (totalWeight w : ℝ) := by
    exact_mod_cast hsub
  have h1 := graphPot_le_total_mul_log (fun x : {v : W // v ∉ S} => hw x.1)
    (deleteVerts G S) hsubR
  rcases Nat.eq_zero_or_pos (totalWeight w) with h0 | hpos
  · have h0' : totalWeight (fun x : {v : W // v ∉ S} => w x.1) = 0 := by omega
    simpa [h0, h0'] using h1
  · have hlog : 0 ≤ Real.log (totalWeight w : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
    exact le_trans h1 (mul_le_mul_of_nonneg_right hsubR hlog)

/-- Deleting a vertex subset `S` inside a single connected component `C₀` of `deleteVerts K Z₀`
replaces `C₀` by the connected components of `deleteVerts C₀.toSimpleGraph S`, leaving all other
components isomorphic via bijections preserving the underlying vertex in `V`. -/
private lemma split_component_equiv {V : Type*} [DecidableEq V]
    (K : SimpleGraph V) (Z₀ : Finset V)
    (C₀ : (deleteVerts K Z₀).ConnectedComponent) (S : Finset C₀) :
    let S' : Finset V := S.image (fun x : C₀ => x.1.1)
    let Z₁ : Finset V := Z₀ ∪ S'
    ∃ e : (deleteVerts K Z₁).ConnectedComponent ≃
        {C : (deleteVerts K Z₀).ConnectedComponent // C ≠ C₀} ⊕
          (deleteVerts C₀.toSimpleGraph S).ConnectedComponent,
      (∀ C' C hne, e C' = Sum.inl ⟨C, hne⟩ →
        ∃ iso : C'.toSimpleGraph ≃g C.toSimpleGraph, ∀ x : C', (iso x).1.1 = x.1.1) ∧
      (∀ C' D, e C' = Sum.inr D →
        ∃ iso : C'.toSimpleGraph ≃g D.toSimpleGraph, ∀ x : C', (iso x).1.1.1.1 = x.1.1) := by
  classical
  intro S' Z₁
  let G₀ := deleteVerts K Z₀
  let G₁ := deleteVerts K Z₁
  let H := deleteVerts C₀.toSimpleGraph S
  have hmem_S' : ∀ {v : V}, v ∈ S' ↔ ∃ x ∈ S, x.1.1 = v := by
    intro v; simp [S']
  have hnot_Z₀ : ∀ v : {x : V // x ∉ Z₁}, v.1 ∉ Z₀ :=
    fun v hv => v.2 (Finset.mem_union_left _ hv)
  have hnot_S : ∀ (v : {x : V // x ∉ Z₁}) (hv : G₀.connectedComponentMk ⟨v.1, hnot_Z₀ v⟩ = C₀),
      (⟨⟨v.1, hnot_Z₀ v⟩, hv⟩ : C₀) ∉ S := by
    intro v hv hS
    exact v.2 (Finset.mem_union_right _ (hmem_S'.mpr ⟨⟨⟨v.1, hnot_Z₀ v⟩, hv⟩, hS, rfl⟩))
  have hnot_Z₁_of_ne : ∀ (u : {x : V // x ∉ Z₀}), G₀.connectedComponentMk u ≠ C₀ → u.1 ∉ Z₁ := by
    intro u hu hZ₁
    rcases Finset.mem_union.mp hZ₁ with hZ₀ | hS'
    · exact u.2 hZ₀
    · rcases hmem_S'.mp hS' with ⟨x, _, hxu⟩
      have hx : x.1 = u := Subtype.ext hxu
      exact hu (hx ▸ x.2)
  have hnot_Z₁_of_H : ∀ (x : {y : C₀ // y ∉ S}), x.1.1.1 ∉ Z₁ := by
    intro x hZ₁
    rcases Finset.mem_union.mp hZ₁ with hZ₀ | hS'
    · exact x.1.1.2 hZ₀
    · rcases hmem_S'.mp hS' with ⟨y, hyS, hyx⟩
      have hy : y = x.1 := Subtype.ext (Subtype.ext hyx)
      exact x.2 (hy ▸ hyS)
  let fVert : {x : V // x ∉ Z₁} →
      {C : G₀.ConnectedComponent // C ≠ C₀} ⊕ H.ConnectedComponent := fun v =>
    let v₀ : {x : V // x ∉ Z₀} := ⟨v.1, hnot_Z₀ v⟩
    if hv : G₀.connectedComponentMk v₀ = C₀ then
      Sum.inr (H.connectedComponentMk ⟨⟨v₀, hv⟩, hnot_S v hv⟩)
    else
      Sum.inl ⟨G₀.connectedComponentMk v₀, hv⟩
  have hfVert_adj : ∀ {u v : {x : V // x ∉ Z₁}}, G₁.Adj u v → fVert u = fVert v := by
    intro u v hadj
    let u₀ : {x : V // x ∉ Z₀} := ⟨u.1, hnot_Z₀ u⟩
    let v₀ : {x : V // x ∉ Z₀} := ⟨v.1, hnot_Z₀ v⟩
    have hadj0 : G₀.Adj u₀ v₀ := hadj
    have hcomp : G₀.connectedComponentMk u₀ = G₀.connectedComponentMk v₀ :=
      ConnectedComponent.sound hadj0.reachable
    dsimp only [fVert]
    by_cases hu : G₀.connectedComponentMk u₀ = C₀
    · have hv : G₀.connectedComponentMk v₀ = C₀ := hcomp.symm.trans hu
      rw [dif_pos hu, dif_pos hv]
      congr 1
      have hadjH : H.Adj ⟨⟨u₀, hu⟩, hnot_S u hu⟩ ⟨⟨v₀, hv⟩, hnot_S v hv⟩ := hadj
      exact ConnectedComponent.sound hadjH.reachable
    · have hv : G₀.connectedComponentMk v₀ ≠ C₀ := fun h => hu (hcomp.trans h)
      rw [dif_neg hu, dif_neg hv]
      congr 1
      exact Subtype.ext hcomp
  have hfVert_reach : ∀ {u v : {x : V // x ∉ Z₁}}, G₁.Reachable u v → fVert u = fVert v := by
    intro u v hr
    obtain ⟨p⟩ := hr
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hfVert_adj hadj).trans ih
  let toFun : G₁.ConnectedComponent →
      {C : G₀.ConnectedComponent // C ≠ C₀} ⊕ H.ConnectedComponent :=
    Quot.lift fVert (fun _ _ hr => hfVert_reach hr)
  have hreach_G₁_of_G₀ : ∀ {u v : {x : V // x ∉ Z₀}} (hu : G₀.connectedComponentMk u ≠ C₀)
      (hv : G₀.connectedComponentMk v ≠ C₀),
      G₀.Reachable u v → G₁.Reachable ⟨u.1, hnot_Z₁_of_ne u hu⟩ ⟨v.1, hnot_Z₁_of_ne v hv⟩ := by
    intro u v hu hv hr
    obtain ⟨p⟩ := hr
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b c hadj p' ih =>
      have hb : G₀.connectedComponentMk b ≠ C₀ := by
        rwa [← ConnectedComponent.sound hadj.reachable]
      have hadj1 : G₁.Adj ⟨a.1, hnot_Z₁_of_ne a hu⟩ ⟨b.1, hnot_Z₁_of_ne b hb⟩ := hadj
      exact hadj1.reachable.trans (ih hb hv)
  have hreach_G₁_of_H : ∀ {x y : {z : C₀ // z ∉ S}},
      H.Reachable x y → G₁.Reachable ⟨x.1.1.1, hnot_Z₁_of_H x⟩ ⟨y.1.1.1, hnot_Z₁_of_H y⟩ := by
    intro x y hr
    obtain ⟨p⟩ := hr
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b c hadj _ ih =>
      have hadj1 : G₁.Adj ⟨a.1.1.1, hnot_Z₁_of_H a⟩ ⟨b.1.1.1, hnot_Z₁_of_H b⟩ := hadj
      exact hadj1.reachable.trans ih
  let invFun : {C : G₀.ConnectedComponent // C ≠ C₀} ⊕ H.ConnectedComponent →
      G₁.ConnectedComponent := fun s =>
    match s with
    | Sum.inl ⟨C, hne⟩ =>
      have hCout : G₀.connectedComponentMk C.out ≠ C₀ := by
        have h : G₀.connectedComponentMk C.out = C := C.out_eq
        rw [h]; exact hne
      G₁.connectedComponentMk ⟨C.out.1, hnot_Z₁_of_ne C.out hCout⟩
    | Sum.inr D =>
      G₁.connectedComponentMk ⟨D.out.1.1.1, hnot_Z₁_of_H D.out⟩
  let e : G₁.ConnectedComponent ≃
      {C : G₀.ConnectedComponent // C ≠ C₀} ⊕ H.ConnectedComponent :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun C' => by
        refine C'.ind (fun v => ?_)
        change invFun (fVert v) = G₁.connectedComponentMk v
        dsimp only [fVert]
        by_cases hv : G₀.connectedComponentMk ⟨v.1, hnot_Z₀ v⟩ = C₀
        · rw [dif_pos hv]
          dsimp only [invFun]
          let x : {z : C₀ // z ∉ S} := ⟨⟨⟨v.1, hnot_Z₀ v⟩, hv⟩, hnot_S v hv⟩
          let D : H.ConnectedComponent := H.connectedComponentMk x
          have hreachH : H.Reachable D.out x := ConnectedComponent.exact D.out_eq
          exact ConnectedComponent.sound (hreach_G₁_of_H hreachH)
        · rw [dif_neg hv]
          dsimp only [invFun]
          let v₀ : {x : V // x ∉ Z₀} := ⟨v.1, hnot_Z₀ v⟩
          let C : G₀.ConnectedComponent := G₀.connectedComponentMk v₀
          have hreach0 : G₀.Reachable C.out v₀ := ConnectedComponent.exact C.out_eq
          have hCout_ne : G₀.connectedComponentMk C.out ≠ C₀ := by
            have h : G₀.connectedComponentMk C.out = C := C.out_eq
            rw [h]; exact hv
          exact ConnectedComponent.sound (hreach_G₁_of_G₀ hCout_ne hv hreach0)
      right_inv := fun s => by
        rcases s with ⟨C, hne⟩ | D
        · have hCout : G₀.connectedComponentMk C.out = C := C.out_eq
          have hCout_ne : G₀.connectedComponentMk C.out ≠ C₀ := by rw [hCout]; exact hne
          have hCout_not_Z₁ : C.out.1 ∉ Z₁ := hnot_Z₁_of_ne C.out hCout_ne
          change fVert ⟨C.out.1, hCout_not_Z₁⟩ = Sum.inl ⟨C, hne⟩
          dsimp only [fVert]
          have hne' : G₀.connectedComponentMk ⟨C.out.1, hnot_Z₀ ⟨C.out.1, hCout_not_Z₁⟩⟩ ≠ C₀ := by
            simpa [Subtype.eta] using hCout_ne
          rw [dif_neg hne']
          congr 1
          exact Subtype.ext (by simpa [Subtype.eta] using hCout)
        · have hD_not_Z₁ : D.out.1.1.1 ∉ Z₁ := hnot_Z₁_of_H D.out
          change fVert ⟨D.out.1.1.1, hD_not_Z₁⟩ = Sum.inr D
          dsimp only [fVert]
          have hD : G₀.connectedComponentMk ⟨D.out.1.1.1, hnot_Z₀ ⟨D.out.1.1.1, hD_not_Z₁⟩⟩ = C₀ :=
            D.out.1.2
          rw [dif_pos hD]
          congr 1
          have hsub : (⟨⟨⟨D.out.1.1.1, hnot_Z₀ ⟨D.out.1.1.1, hD_not_Z₁⟩⟩, hD⟩,
              hnot_S ⟨D.out.1.1.1, hD_not_Z₁⟩ hD⟩ : {z : C₀ // z ∉ S}) = D.out := by
            ext; rfl
          rw [hsub]
          exact D.out_eq }
  refine ⟨e, ?_, ?_⟩
  · intro C' C hne heC'
    have hmem_iff : ∀ v : {x : V // x ∉ Z₁},
        v ∈ C'.supp ↔ G₀.connectedComponentMk ⟨v.1, hnot_Z₀ v⟩ = C := by
      intro v
      rw [ConnectedComponent.mem_supp_iff]
      constructor
      · intro hv
        have h1 : e (G₁.connectedComponentMk v) = Sum.inl ⟨C, hne⟩ := hv.symm ▸ heC'
        change fVert v = Sum.inl ⟨C, hne⟩ at h1
        dsimp only [fVert] at h1
        by_cases hC0 : G₀.connectedComponentMk ⟨v.1, hnot_Z₀ v⟩ = C₀
        · rw [dif_pos hC0] at h1; cases h1
        · rw [dif_neg hC0] at h1
          exact congrArg Subtype.val (Sum.inl.inj h1)
      · intro hv
        apply e.injective
        rw [heC']
        change fVert v = Sum.inl ⟨C, hne⟩
        dsimp only [fVert]
        have hne' : G₀.connectedComponentMk ⟨v.1, hnot_Z₀ v⟩ ≠ C₀ := hv ▸ hne
        rw [dif_neg hne']
        congr 1
        exact Subtype.ext hv
    let eIso : C' ≃ C :=
      { toFun := fun v => ⟨⟨v.1.1, hnot_Z₀ v.1⟩, (hmem_iff v.1).mp v.2⟩
        invFun := fun u =>
          have huC : G₀.connectedComponentMk u.1 = C := u.2
          have huNe : G₀.connectedComponentMk u.1 ≠ C₀ := by rw [huC]; exact hne
          ⟨⟨u.1.1, hnot_Z₁_of_ne u.1 huNe⟩, (hmem_iff _).mpr huC⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
    exact ⟨{ toEquiv := eIso, map_rel_iff' := Iff.rfl }, fun _ => rfl⟩
  · intro C' D heC'
    have hmem_iff : ∀ v : {x : V // x ∉ Z₁},
        v ∈ C'.supp ↔
          ∃ hv : G₀.connectedComponentMk ⟨v.1, hnot_Z₀ v⟩ = C₀,
            H.connectedComponentMk ⟨⟨⟨v.1, hnot_Z₀ v⟩, hv⟩, hnot_S v hv⟩ = D := by
      intro v
      rw [ConnectedComponent.mem_supp_iff]
      constructor
      · intro hv
        have h1 : e (G₁.connectedComponentMk v) = Sum.inr D := hv.symm ▸ heC'
        change fVert v = Sum.inr D at h1
        dsimp only [fVert] at h1
        by_cases hC0 : G₀.connectedComponentMk ⟨v.1, hnot_Z₀ v⟩ = C₀
        · rw [dif_pos hC0] at h1
          exact ⟨hC0, Sum.inr.inj h1⟩
        · rw [dif_neg hC0] at h1; cases h1
      · rintro ⟨hC0, hD⟩
        apply e.injective
        rw [heC']
        change fVert v = Sum.inr D
        dsimp only [fVert]
        rw [dif_pos hC0, hD]
    let eIso : C' ≃ D :=
      { toFun := fun v =>
          let h := (hmem_iff v.1).mp v.2
          ⟨⟨⟨⟨v.1.1, hnot_Z₀ v.1⟩, h.1⟩, hnot_S v.1 h.1⟩, h.2⟩
        invFun := fun x =>
          have hxC0 : G₀.connectedComponentMk ⟨x.1.1.1.1, hnot_Z₀ ⟨x.1.1.1.1, hnot_Z₁_of_H x.1⟩⟩ = C₀ :=
            x.1.1.2
          have hxD : H.connectedComponentMk
              ⟨⟨⟨x.1.1.1.1, hnot_Z₀ ⟨x.1.1.1.1, hnot_Z₁_of_H x.1⟩⟩, hxC0⟩,
                hnot_S ⟨x.1.1.1.1, hnot_Z₁_of_H x.1⟩ hxC0⟩ = D := by
            have hsub : (⟨⟨⟨x.1.1.1.1, hnot_Z₀ ⟨x.1.1.1.1, hnot_Z₁_of_H x.1⟩⟩, hxC0⟩,
                hnot_S ⟨x.1.1.1.1, hnot_Z₁_of_H x.1⟩ hxC0⟩ : {z : C₀ // z ∉ S}) = x.1 := by
              ext; rfl
            rw [hsub]
            exact x.2
          ⟨⟨x.1.1.1.1, hnot_Z₁_of_H x.1⟩, (hmem_iff _).mpr ⟨hxC0, hxD⟩⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext rfl))) }
    exact ⟨{ toEquiv := eIso, map_rel_iff' := Iff.rfl }, fun _ => rfl⟩

private lemma split_component_weighted_invariants {V : Type*} [Finite V] [DecidableEq V]
    (K : SimpleGraph V) (w : V → ℕ) (Z₀ : Finset V)
    (C₀ : (deleteVerts K Z₀).ConnectedComponent) (S : Finset C₀) :
    let S' : Finset V := S.image (fun x : C₀ => x.1.1)
    let Z₁ : Finset V := Z₀ ∪ S'
    Disjoint Z₀ S' ∧
    S'.card = S.card ∧
    finsetWeight w S' = finsetWeight (fun x : C₀ => w x.1.1) S ∧
    numComponents (deleteVerts K Z₁) + 1 =
      numComponents (deleteVerts K Z₀) + numComponents (deleteVerts C₀.toSimpleGraph S) ∧
    graphPot (fun v : {x : V // x ∉ Z₁} => w v.1) (deleteVerts K Z₁) +
        compPot (fun v : {x : V // x ∉ Z₀} => w v.1) C₀ =
      graphPot (fun v : {x : V // x ∉ Z₀} => w v.1) (deleteVerts K Z₀) +
        graphPot (fun v : {y : C₀ // y ∉ S} => w v.1.1.1) (deleteVerts C₀.toSimpleGraph S) := by
  classical
  intro S' Z₁
  have hdisj : Disjoint Z₀ S' := by
    rw [Finset.disjoint_left]
    intro v hvZ hvS'
    rcases Finset.mem_image.mp hvS' with ⟨x, _, rfl⟩
    exact x.1.2 hvZ
  have hinj : Function.Injective (fun x : C₀ => x.1.1) :=
    fun _ _ hxy => Subtype.ext (Subtype.ext hxy)
  have hScard : S'.card = S.card := Finset.card_image_of_injective S hinj
  have hSweight : finsetWeight w S' = finsetWeight (fun x : C₀ => w x.1.1) S := by
    unfold finsetWeight
    exact Finset.sum_image (fun x _ y _ hxy => hinj hxy)
  obtain ⟨e, he_inl, he_inr⟩ := split_component_equiv K Z₀ C₀ S
  let _ : Fintype (deleteVerts K Z₀).ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype (deleteVerts K Z₁).ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype (deleteVerts C₀.toSimpleGraph S).ConnectedComponent := Fintype.ofFinite _
  have hnum :
      numComponents (deleteVerts K Z₁) + 1 =
        numComponents (deleteVerts K Z₀) + numComponents (deleteVerts C₀.toSimpleGraph S) := by
    have hneq :
        Fintype.card {C : (deleteVerts K Z₀).ConnectedComponent // C ≠ C₀} =
          Fintype.card (deleteVerts K Z₀).ConnectedComponent - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase C₀) (fun C => by simp),
        Finset.card_erase_of_mem (Finset.mem_univ C₀), Finset.card_univ]
    rw [numComponents_eq_fintype_card, numComponents_eq_fintype_card,
      numComponents_eq_fintype_card, Fintype.card_congr e, Fintype.card_sum, hneq]
    have hpos : 1 ≤ Fintype.card (deleteVerts K Z₀).ConnectedComponent :=
      Fintype.card_pos_iff.mpr ⟨C₀⟩
    omega
  have hpot :
      graphPot (fun v : {x : V // x ∉ Z₁} => w v.1) (deleteVerts K Z₁) +
          compPot (fun v : {x : V // x ∉ Z₀} => w v.1) C₀ =
        graphPot (fun v : {x : V // x ∉ Z₀} => w v.1) (deleteVerts K Z₀) +
          graphPot (fun v : {y : C₀ // y ∉ S} => w v.1.1.1) (deleteVerts C₀.toSimpleGraph S) := by
    rw [graphPot_eq, graphPot_eq, graphPot_eq]
    have hsum :
        ∑ C' : (deleteVerts K Z₁).ConnectedComponent,
            compPot (fun v : {x : V // x ∉ Z₁} => w v.1) C' =
          ∑ s : {C : (deleteVerts K Z₀).ConnectedComponent // C ≠ C₀} ⊕
              (deleteVerts C₀.toSimpleGraph S).ConnectedComponent,
            match s with
            | Sum.inl C => compPot (fun v : {x : V // x ∉ Z₀} => w v.1) C.1
            | Sum.inr D' => compPot (fun v : {y : C₀ // y ∉ S} => w v.1.1.1) D' := by
      refine Fintype.sum_equiv e _ _ fun C' => ?_
      cases hs : e C' with
      | inl C =>
        rcases C with ⟨C, hne⟩
        obtain ⟨iso, hiso⟩ := he_inl C' C hne hs
        unfold compPot
        rw [compWeight_congr_iso (fun v : {x : V // x ∉ Z₁} => w v.1)
          (fun v : {x : V // x ∉ Z₀} => w v.1) iso (fun x => congrArg w (hiso x))]
      | inr D' =>
        obtain ⟨iso, hiso⟩ := he_inr C' D' hs
        unfold compPot
        rw [compWeight_congr_iso (fun v : {x : V // x ∉ Z₁} => w v.1)
          (fun v : {y : C₀ // y ∉ S} => w v.1.1.1) iso (fun x => congrArg w (hiso x))]
    rw [hsum, Fintype.sum_sum_type]
    have hsub :
        (∑ C : {C : (deleteVerts K Z₀).ConnectedComponent // C ≠ C₀},
            compPot (fun v : {x : V // x ∉ Z₀} => w v.1) C.1) +
          compPot (fun v : {x : V // x ∉ Z₀} => w v.1) C₀ =
        ∑ C : (deleteVerts K Z₀).ConnectedComponent,
          compPot (fun v : {x : V // x ∉ Z₀} => w v.1) C := by
      have h1 :
          ∑ C : {C : (deleteVerts K Z₀).ConnectedComponent // C ≠ C₀},
              compPot (fun v : {x : V // x ∉ Z₀} => w v.1) C.1 =
            ∑ C ∈ Finset.univ.erase C₀,
              compPot (fun v : {x : V // x ∉ Z₀} => w v.1) C := by
        refine Finset.sum_bij (fun C _ => C.1) ?_ ?_ ?_ ?_
        · intro C _; exact Finset.mem_erase.mpr ⟨C.2, Finset.mem_univ _⟩
        · intro C₁ _ C₂ _ hEq; exact Subtype.ext hEq
        · intro C hC; exact ⟨⟨C, (Finset.mem_erase.mp hC).1⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [h1, Finset.sum_erase_add _ _ (Finset.mem_univ C₀)]
    linarith
  exact ⟨hdisj, hScard, hSweight, hnum, hpot⟩

/-- Lift a walk in `H` whose support avoids `L` to a walk in `deleteVerts H L` of equal length. -/
private def liftWalkToDelete {W : Type*} {H : SimpleGraph W} {L : Finset W} :
    ∀ {a b : W} (p : H.Walk a b) (hp : ∀ z ∈ p.support, z ∉ L),
      {q : (deleteVerts H L).Walk ⟨a, hp a p.start_mem_support⟩ ⟨b, hp b p.end_mem_support⟩ //
        q.length = p.length}
  | _, _, Walk.nil, _ => ⟨Walk.nil, rfl⟩
  | a, _, @Walk.cons _ _ _ c _ hadj p', hp =>
    let hp' : ∀ z ∈ p'.support, z ∉ L := fun z hz => hp z (List.mem_cons_of_mem _ hz)
    let recRes := liftWalkToDelete p' hp'
    let hadj' : (deleteVerts H L).Adj
        ⟨a, hp a (Walk.cons hadj p').start_mem_support⟩
        ⟨c, hp' c p'.start_mem_support⟩ := hadj
    ⟨Walk.cons hadj' recRes.1, congrArg Nat.succ recRes.2⟩

/-- Closed ball of radius `k` around `x` in `H`. -/
private noncomputable def closedBall {W : Type*} [Fintype W] (H : SimpleGraph W)
    (x : W) (k : ℕ) : Finset W := by
  classical
  exact Finset.univ.filter (fun w => H.dist x w ≤ k)

private lemma mem_closedBall {W : Type*} [Fintype W] {H : SimpleGraph W}
    {x w : W} {k : ℕ} : w ∈ closedBall H x k ↔ H.dist x w ≤ k := by
  classical
  simp [closedBall]

private lemma closedBall_mono {W : Type*} [Fintype W] (H : SimpleGraph W)
    (x : W) {j k : ℕ} (h : j ≤ k) : closedBall H x j ⊆ closedBall H x k := by
  intro w hw
  exact mem_closedBall.mpr (le_trans (mem_closedBall.mp hw) h)

private lemma mem_closedBall_self {W : Type*} [Fintype W] (H : SimpleGraph W)
    (x : W) (k : ℕ) : x ∈ closedBall H x k :=
  mem_closedBall.mpr (by simp)

private lemma closedBall_card_pos {W : Type*} [Fintype W] (H : SimpleGraph W)
    (x : W) (k : ℕ) : 0 < (closedBall H x k).card :=
  Finset.card_pos.mpr ⟨x, mem_closedBall_self H x k⟩

private lemma closedBall_zero_card {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) (x : W) : (closedBall H x 0).card = 1 := by
  have h : closedBall H x 0 = {x} := by
    ext w
    rw [mem_closedBall, Finset.mem_singleton, Nat.le_zero, hconn.dist_eq_zero_iff, eq_comm]
  rw [h, Finset.card_singleton]

private lemma disjoint_closedBall_of_dist {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) {u v : W} {r : ℕ} (hdist : 2 * r < H.dist u v) :
    Disjoint (closedBall H u r) (closedBall H v r) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  have h1 : H.dist u w ≤ r := mem_closedBall.mp hwu
  have h2 : H.dist v w ≤ r := mem_closedBall.mp hwv
  have htri : H.dist u v ≤ H.dist u w + H.dist w v := hconn.dist_triangle
  rw [SimpleGraph.dist_comm (u := w) (v := v)] at htri
  omega

private lemma walk_support_in_closedBall {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) {x a b : W} {j : ℕ} (p : H.Walk a b)
    (h : H.dist x a + p.length ≤ j) : ∀ z ∈ p.support, z ∈ closedBall H x j := by
  induction p with
  | nil =>
    intro z hz
    rw [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact mem_closedBall.mpr (by simpa using h)
  | @cons a c b hadj p' ih =>
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact mem_closedBall.mpr (by omega)
    · have htri : H.dist x c ≤ H.dist x a + 1 := by
        have ht := hconn.dist_triangle (u := x) (v := a) (w := c)
        have had : H.dist a c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        omega
      exact ih (by simp only [Walk.length_cons] at h; omega) z hz'

/-- Deleting the boundary layer `L = B(x, j + 1) \ B(x, j)` isolates `B(x, j)` as an exact
connected component while separating `x` from any vertex `y` at distance `> j + 1`. -/
private lemma ball_layer_isolation_weighted {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hconn : H.Connected) (w : W → ℕ) {x y : W} {j : ℕ}
    (hj : j + 1 < H.dist x y) :
    let B := closedBall H x j
    let L := closedBall H x (j + 1) \ B
    ∃ C_ball : (deleteVerts H L).ConnectedComponent,
      compWeight (fun z : {v : W // v ∉ L} => w z.1) C_ball = finsetWeight w B ∧
      2 ≤ numComponents (deleteVerts H L) := by
  intro B L
  have hxB : x ∈ B := mem_closedBall_self H x j
  have hxL : x ∉ L := fun h => (Finset.mem_sdiff.mp h).2 hxB
  have hyB1 : y ∉ closedBall H x (j + 1) := by rw [mem_closedBall]; omega
  have hyL : y ∉ L := fun h => hyB1 (Finset.mem_sdiff.mp h).1
  let H' := deleteVerts H L
  let x' : {v : W // v ∉ L} := ⟨x, hxL⟩
  let y' : {v : W // v ∉ L} := ⟨y, hyL⟩
  let C_ball : H'.ConnectedComponent := H'.connectedComponentMk x'
  have hB_not_L : ∀ z ∈ B, z ∉ L := fun z hz hL => (Finset.mem_sdiff.mp hL).2 hz
  have hsupp_iff : ∀ u : {z : W // z ∉ L}, u ∈ C_ball.supp ↔ u.1 ∈ B := by
    intro u
    rw [ConnectedComponent.mem_supp_iff]
    constructor
    · intro hu
      have hreach : H'.Reachable x' u := ConnectedComponent.exact hu.symm
      obtain ⟨q⟩ := hreach
      suffices ∀ {a b : {z : W // z ∉ L}}, H'.Walk a b → a.1 ∈ B → b.1 ∈ B from this q hxB
      intro a b q' haB
      induction q' with
      | nil => exact haB
      | @cons a c b hadj _ ih =>
        apply ih
        have htri : H.dist x c.1 ≤ H.dist x a.1 + 1 := by
          have ht := hconn.dist_triangle (u := x) (v := a.1) (w := c.1)
          have had : H.dist a.1 c.1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
          omega
        have hc1 : c.1 ∈ closedBall H x (j + 1) :=
          mem_closedBall.mpr (by have := mem_closedBall.mp haB; omega)
        by_contra hcB
        exact c.2 (Finset.mem_sdiff.mpr ⟨hc1, hcB⟩)
    · intro huB
      obtain ⟨p, hplen⟩ := hconn.exists_walk_length_eq_dist x u.1
      have hdist : H.dist x u.1 ≤ j := mem_closedBall.mp huB
      have hpB : ∀ z ∈ p.support, z ∈ B :=
        walk_support_in_closedBall hconn p (by simpa [hplen] using hdist)
      have hpL : ∀ z ∈ p.support, z ∉ L := fun z hz => hB_not_L z (hpB z hz)
      let res := liftWalkToDelete p hpL
      have hxEq : (⟨x, hpL x p.start_mem_support⟩ : {z : W // z ∉ L}) = x' := Subtype.ext rfl
      have huEq : (⟨u.1, hpL u.1 p.end_mem_support⟩ : {z : W // z ∉ L}) = u := Subtype.ext rfl
      exact ConnectedComponent.sound (res.1.copy hxEq huEq).reachable.symm
  have hweight : compWeight (fun z : {v : W // v ∉ L} => w z.1) C_ball = finsetWeight w B := by
    let _ : Fintype C_ball := Fintype.ofFinite _
    rw [compWeight_eq]
    unfold finsetWeight
    refine Finset.sum_bij (fun u _ => u.1.1) ?_ ?_ ?_ ?_
    · intro u _; exact (hsupp_iff u.1).mp u.2
    · intro u₁ _ u₂ _ hEq; exact Subtype.ext (Subtype.ext hEq)
    · intro z hz; exact ⟨⟨⟨z, hB_not_L z hz⟩, (hsupp_iff _).mpr hz⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have h2comp : 2 ≤ numComponents H' := by
    rw [two_le_numComponents_iff_not_preconnected]
    intro hpre
    have hyC : y' ∈ C_ball.supp := by
      rw [ConnectedComponent.mem_supp_iff]
      exact ConnectedComponent.sound (hpre y' x')
    have hyB : y ∈ B := (hsupp_iff y').mp hyC
    have := mem_closedBall.mp hyB
    omega
  exact ⟨C_ball, hweight, h2comp⟩

/-- Weighted potential drop when a cut `S` produces a component `C_ball` of weight at most half
the total weight of `J`. -/
private lemma weighted_potential_drop_of_small_component {W : Type*} [Fintype W]
    {J : SimpleGraph W} {w : W → ℕ} (hw : ∀ x, 1 ≤ w x) {S : Finset W}
    (C_ball : (deleteVerts J S).ConnectedComponent)
    (hsmall : 2 * compWeight (fun z : {x : W // x ∉ S} => w z.1) C_ball ≤ totalWeight w) :
    (compWeight (fun z : {x : W // x ∉ S} => w z.1) C_ball : ℝ) *
      Real.log ((totalWeight w : ℝ) /
        (compWeight (fun z : {x : W // x ∉ S} => w z.1) C_ball : ℝ)) ≤
      (totalWeight w : ℝ) * Real.log (totalWeight w : ℝ) -
        graphPot (fun z : {x : W // x ∉ S} => w z.1) (deleteVerts J S) := by
  classical
  let _ : Fintype (deleteVerts J S).ConnectedComponent := Fintype.ofFinite _
  let wS : {x : W // x ∉ S} → ℕ := fun z => w z.1
  have hwS : ∀ z, 1 ≤ wS z := fun z => hw z.1
  set m : ℕ := totalWeight w
  set a : ℕ := compWeight wS C_ball
  have ha_pos : 0 < a := compWeight_pos hwS C_ball
  have hma_pos : 0 < m - a := by omega
  have hma_le : m - a ≤ m := Nat.sub_le m a
  have hm_pos : 0 < m := by omega
  rw [graphPot_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ C_ball)]
  have hsum_rest :
      ∑ C ∈ Finset.univ.erase C_ball, compWeight wS C ≤ m - a := by
    have htot :
        a + ∑ C ∈ Finset.univ.erase C_ball, compWeight wS C = totalWeight wS := by
      rw [← sum_compWeight (deleteVerts J S) wS,
        Finset.add_sum_erase _ _ (Finset.mem_univ C_ball)]
    have hsub : totalWeight wS ≤ m := totalWeight_subtype_le w S
    omega
  have hrest_pot :
      ∑ C ∈ Finset.univ.erase C_ball, compPot wS C ≤
        ((m - a : ℕ) : ℝ) * Real.log ((m - a : ℕ) : ℝ) := by
    have hstep1 :
        ∑ C ∈ Finset.univ.erase C_ball, compPot wS C ≤
          ∑ C ∈ Finset.univ.erase C_ball,
            (compWeight wS C : ℝ) * Real.log ((m - a : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun C hC => ?_
      unfold compPot
      have hcpos : (0 : ℝ) < (compWeight wS C : ℝ) := by exact_mod_cast compWeight_pos hwS C
      have hcle : compWeight wS C ≤ m - a :=
        le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hC) hsum_rest
      have hcleR : (compWeight wS C : ℝ) ≤ ((m - a : ℕ) : ℝ) := by exact_mod_cast hcle
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hcpos hcleR) hcpos.le
    calc ∑ C ∈ Finset.univ.erase C_ball, compPot wS C
        ≤ ∑ C ∈ Finset.univ.erase C_ball,
            (compWeight wS C : ℝ) * Real.log ((m - a : ℕ) : ℝ) := hstep1
      _ = (∑ C ∈ Finset.univ.erase C_ball, (compWeight wS C : ℝ)) *
            Real.log ((m - a : ℕ) : ℝ) := (Finset.sum_mul _ _ _).symm
      _ ≤ ((m - a : ℕ) : ℝ) * Real.log ((m - a : ℕ) : ℝ) := by
          have hlog0 : 0 ≤ Real.log ((m - a : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hma_pos)
          have hsumR : (∑ C ∈ Finset.univ.erase C_ball, (compWeight wS C : ℝ)) ≤
              ((m - a : ℕ) : ℝ) := by
            rw [← Nat.cast_sum]
            exact_mod_cast hsum_rest
          exact mul_le_mul_of_nonneg_right hsumR hlog0
  have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hmaR_pos : (0 : ℝ) < ((m - a : ℕ) : ℝ) := by exact_mod_cast hma_pos
  have hma_cast : ((m - a : ℕ) : ℝ) = (m : ℝ) - (a : ℝ) := Nat.cast_sub (by omega)
  have hlog_le : Real.log ((m - a : ℕ) : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_le_log hmaR_pos (by exact_mod_cast hma_le)
  have hlog_div : Real.log ((m : ℝ) / (a : ℝ)) = Real.log (m : ℝ) - Real.log (a : ℝ) :=
    Real.log_div hmR_pos.ne' haR_pos.ne'
  have hnonneg : 0 ≤ ((m - a : ℕ) : ℝ) * (Real.log (m : ℝ) - Real.log ((m - a : ℕ) : ℝ)) :=
    mul_nonneg hmaR_pos.le (by linarith)
  have hcomp_eq : compPot wS C_ball = (a : ℝ) * Real.log (a : ℝ) := rfl
  have hsplit : ((m - a : ℕ) : ℝ) * Real.log (m : ℝ) = ((m : ℝ) - (a : ℝ)) * Real.log (m : ℝ) := by
    rw [hma_cast]
  rw [hlog_div, hcomp_eq]
  linarith

/-- Failing `IsRobust J D f` either disconnects `J` with at most `f` deletions, or produces a
connected deletion `deleteVerts J F` with two vertices at distance `> D`. -/
private lemma not_isRobust_cases {W : Type*} [Fintype W] {J : SimpleGraph W} {D f : ℕ}
    (hnot : ¬ IsRobust J D f) :
    (∃ F : Finset W, F.card ≤ f ∧ 2 ≤ numComponents (deleteVerts J F)) ∨
    (∃ F : Finset W, F.card ≤ f ∧
      (deleteVerts J F).Connected ∧
      ∃ u v : {x : W // x ∉ F}, D < (deleteVerts J F).dist u v) := by
  unfold IsRobust at hnot
  push Not at hnot
  rcases hnot with ⟨F, hF, u, v, hno⟩
  by_cases hpre : (deleteVerts J F).Preconnected
  · right
    have : Nonempty {x : W // x ∉ F} := ⟨u⟩
    have hconn : (deleteVerts J F).Connected := ⟨hpre⟩
    refine ⟨F, hF, hconn, u, v, ?_⟩
    by_contra hle
    push Not at hle
    obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist u v
    have hlt := hno p hp
    omega
  · left
    exact ⟨F, hF, (two_le_numComponents_iff_not_preconnected _).mpr hpre⟩

/-- Master inductive engine for vertex-weighted potential-guided robust decompositions. -/
private lemma exists_weighted_robust_decomp_of_step {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) (w : V → ℕ) (D f : ℕ) (W_f c_step : ℝ)
    (hWf : 0 ≤ W_f) (hne : Nonempty V)
    (hstep : ∀ (Z : Finset V) (C₀ : (deleteVerts K Z).ConnectedComponent),
      ¬ IsRobust C₀.toSimpleGraph D f →
      ∃ S : Finset C₀,
        2 ≤ numComponents (deleteVerts C₀.toSimpleGraph S) ∧
        (finsetWeight (fun x : C₀ => w x.1.1) S : ℝ) ≤
          W_f + c_step *
            (compPot (fun v : {x : V // x ∉ Z} => w v.1) C₀ -
              graphPot (fun v : {y : C₀ // y ∉ S} => w v.1.1.1)
                (deleteVerts C₀.toSimpleGraph S))) :
    ∃ Z : Finset V,
      Nonempty {v : V // v ∉ Z} ∧
      (∀ C : (deleteVerts K Z).ConnectedComponent, IsRobust C.toSimpleGraph D f) ∧
      1 ≤ numComponents (deleteVerts K Z) ∧
      (finsetWeight w Z : ℝ) ≤
        W_f * ((numComponents (deleteVerts K Z) : ℝ) - 1) +
        c_step * (graphPot (fun v : {x : V // x ∉ (∅ : Finset V)} => w v.1) (deleteVerts K ∅) -
          graphPot (fun v : {x : V // x ∉ Z} => w v.1) (deleteVerts K Z)) := by
  classical
  suffices hmain : ∀ (k : ℕ) (Z₁ : Finset V),
      Fintype.card {v : V // v ∉ Z₁} = k →
      Nonempty {v : V // v ∉ Z₁} →
      ∃ Z : Finset V,
        Nonempty {v : V // v ∉ Z} ∧
        (∀ C : (deleteVerts K Z).ConnectedComponent, IsRobust C.toSimpleGraph D f) ∧
        numComponents (deleteVerts K Z₁) ≤ numComponents (deleteVerts K Z) ∧
        (finsetWeight w Z : ℝ) ≤ (finsetWeight w Z₁ : ℝ) +
          W_f * ((numComponents (deleteVerts K Z) : ℝ) -
            (numComponents (deleteVerts K Z₁) : ℝ)) +
          c_step * (graphPot (fun v : {x : V // x ∉ Z₁} => w v.1) (deleteVerts K Z₁) -
            graphPot (fun v : {x : V // x ∉ Z} => w v.1) (deleteVerts K Z)) by
    have hne0 : Nonempty {v : V // v ∉ (∅ : Finset V)} :=
      ⟨⟨Classical.arbitrary V, Finset.notMem_empty _⟩⟩
    obtain ⟨Z, hZne, hZrob, hZnum, hZcost⟩ :=
      hmain (Fintype.card {v : V // v ∉ (∅ : Finset V)}) ∅ rfl hne0
    have hM0 : 1 ≤ numComponents (deleteVerts K ∅) :=
      (one_le_numComponents_iff_nonempty _).mpr hne0
    have hM0R : (1 : ℝ) ≤ (numComponents (deleteVerts K ∅) : ℝ) := by exact_mod_cast hM0
    have hW0 : finsetWeight w (∅ : Finset V) = 0 := by simp [finsetWeight]
    rw [hW0, Nat.cast_zero, zero_add] at hZcost
    refine ⟨Z, hZne, hZrob, le_trans hM0 hZnum, ?_⟩
    have h1 :
        W_f * ((numComponents (deleteVerts K Z) : ℝ) -
          (numComponents (deleteVerts K ∅) : ℝ)) ≤
        W_f * ((numComponents (deleteVerts K Z) : ℝ) - 1) := by nlinarith
    linarith
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro Z₁ hk hne₁
    by_cases hall : ∀ C : (deleteVerts K Z₁).ConnectedComponent, IsRobust C.toSimpleGraph D f
    · exact ⟨Z₁, hne₁, hall, le_rfl, by simp⟩
    · push Not at hall
      rcases hall with ⟨C₀, hnotC0⟩
      obtain ⟨S, hS2, hScost⟩ := hstep Z₁ C₀ hnotC0
      have hSne : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        subst hempty
        have h1 : numComponents (deleteVerts C₀.toSimpleGraph ∅) = 1 := by
          rw [numComponents_congr (deleteVertsEmptyIso C₀.toSimpleGraph),
            numComponents_eq_one_iff_connected]
          exact C₀.connected_toSimpleGraph
        omega
      let S' : Finset V := S.image (fun x : C₀ => x.1.1)
      let Z₂ : Finset V := Z₁ ∪ S'
      have hinv := split_component_weighted_invariants K w Z₁ C₀ S
      have hdisj : Disjoint Z₁ S' := hinv.1
      have hS'card : S'.card = S.card := hinv.2.1
      have hS'weight : finsetWeight w S' = finsetWeight (fun x : C₀ => w x.1.1) S := hinv.2.2.1
      have hnum :
          numComponents (deleteVerts K Z₂) + 1 =
            numComponents (deleteVerts K Z₁) + numComponents (deleteVerts C₀.toSimpleGraph S) :=
        hinv.2.2.2.1
      have hpot :
          graphPot (fun v : {x : V // x ∉ Z₂} => w v.1) (deleteVerts K Z₂) +
              compPot (fun v : {x : V // x ∉ Z₁} => w v.1) C₀ =
            graphPot (fun v : {x : V // x ∉ Z₁} => w v.1) (deleteVerts K Z₁) +
              graphPot (fun v : {y : C₀ // y ∉ S} => w v.1.1.1)
                (deleteVerts C₀.toSimpleGraph S) :=
        hinv.2.2.2.2
      have hZ₂_card : Z₂.card = Z₁.card + S.card := by
        rw [Finset.card_union_of_disjoint hdisj, hS'card]
      have hZ₂_weight :
          finsetWeight w Z₂ = finsetWeight w Z₁ + finsetWeight (fun x : C₀ => w x.1.1) S := by
        unfold finsetWeight
        rw [Finset.sum_union hdisj]
        exact congrArg (finsetWeight w Z₁ + ·) hS'weight
      have hS_pos : 0 < S.card := Finset.card_pos.mpr hSne
      have hlt : Fintype.card {v : V // v ∉ Z₂} < k := by
        have hc1 : Fintype.card {v : V // v ∉ Z₁} + Z₁.card = Fintype.card V := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe,
            Nat.sub_add_cancel (Finset.card_le_univ Z₁)]
        have hc2 : Fintype.card {v : V // v ∉ Z₂} + Z₂.card = Fintype.card V := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe,
            Nat.sub_add_cancel (Finset.card_le_univ Z₂)]
        omega
      have hnum_ge : numComponents (deleteVerts K Z₁) + 1 ≤ numComponents (deleteVerts K Z₂) := by
        omega
      have hne₂ : Nonempty {v : V // v ∉ Z₂} := by
        rw [← one_le_numComponents_iff_nonempty (deleteVerts K Z₂)]
        have hpos1 : 1 ≤ numComponents (deleteVerts K Z₁) :=
          (one_le_numComponents_iff_nonempty _).mpr hne₁
        omega
      obtain ⟨Z, hZne, hZrob, hZnum, hZcost⟩ :=
        ih (Fintype.card {v : V // v ∉ Z₂}) hlt Z₂ rfl hne₂
      refine ⟨Z, hZne, hZrob, le_trans (by omega) hZnum, ?_⟩
      have hZ₂_weightR :
          (finsetWeight w Z₂ : ℝ) =
            (finsetWeight w Z₁ : ℝ) + (finsetWeight (fun x : C₀ => w x.1.1) S : ℝ) := by
        exact_mod_cast hZ₂_weight
      have hnum_geR :
          (numComponents (deleteVerts K Z₁) : ℝ) + 1 ≤ (numComponents (deleteVerts K Z₂) : ℝ) := by
        exact_mod_cast hnum_ge
      have hpot_diff :
          compPot (fun v : {x : V // x ∉ Z₁} => w v.1) C₀ -
              graphPot (fun v : {y : C₀ // y ∉ S} => w v.1.1.1) (deleteVerts C₀.toSimpleGraph S) =
            graphPot (fun v : {x : V // x ∉ Z₁} => w v.1) (deleteVerts K Z₁) -
              graphPot (fun v : {x : V // x ∉ Z₂} => w v.1) (deleteVerts K Z₂) := by
        linarith
      rw [hpot_diff] at hScost
      nlinarith

end WeightedPotentialInfra

/-! ## 4. Lemma 2.4: Weighted Robust-Diameter Decomposition -/

section WeightedDecomp

private def vertWeight {V : Type*} [DecidableEq V] (n : ℕ) (N' : Finset V) (v : V) : ℕ :=
  if v ∈ N' then n + 1 else 1

private lemma vertWeight_pos {V : Type*} [DecidableEq V] (n : ℕ) (N' : Finset V) (v : V) :
    1 ≤ vertWeight n N' v := by
  unfold vertWeight
  split_ifs <;> omega

private lemma vertWeight_le {V : Type*} [DecidableEq V] (n : ℕ) (N' : Finset V) (v : V) :
    vertWeight n N' v ≤ n + 1 := by
  unfold vertWeight
  split_ifs <;> omega

private lemma finsetWeight_vertWeight {V : Type*} [DecidableEq V]
    (n : ℕ) (N' U : Finset V) :
    finsetWeight (vertWeight n N') U = n * (U ∩ N').card + U.card := by
  unfold finsetWeight vertWeight
  have hsplit :
      ∑ v ∈ U, (if v ∈ N' then n + 1 else 1) =
        ∑ v ∈ U, ((if v ∈ N' then n else 0) + 1) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> omega
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  have hfilt : U.filter (· ∈ N') = U ∩ N' := by
    ext v; simp
  rw [hfilt]

/-- Single-component splitting step (Claim 1 of Lemma 2.4). -/
private lemma weighted_decomp_step {W : Type*} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) (w : W → ℕ) (n f : ℕ) (θ : ℝ)
    (hn : 5 ≤ n) (hw_pos : ∀ x, 1 ≤ w x) (hw_le : ∀ x, w x ≤ n + 1)
    (hWJ_lt_cube : totalWeight w < n ^ 3)
    (hθ_eq : θ = 5 * Real.log (Real.log (n : ℝ)) / ((Dprime n / 2 : ℕ) : ℝ))
    (hθ_pos : 0 < θ) (h3θl : 3 * θ * Real.log (n : ℝ) ≤ 1 / 60) (hθ_lt1 : θ < 1)
    (hnot : ¬ IsRobust J (Dprime n) f) :
    ∃ S : Finset W,
      2 ≤ numComponents (deleteVerts J S) ∧
      (finsetWeight w S : ℝ) ≤
        2 * (n : ℝ) * (f : ℝ) +
        2 * θ * ((totalWeight w : ℝ) * Real.log (totalWeight w : ℝ) -
          graphPot (fun z : {x : W // x ∉ S} => w z.1) (deleteVerts J S)) := by
  classical
  have hlogn : (1.6094 : ℝ) < Real.log (n : ℝ) := log_gt_of_five_le hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hDge : 1532 ≤ Dprime n := Dprime_ge_of_five_le hn
  set r : ℕ := Dprime n / 2
  have hr_pos : 0 < r := by omega
  have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hF_weight_le : ∀ F : Finset W, F.card ≤ f → finsetWeight w F ≤ 2 * n * f := by
    intro F hF
    have h1 : finsetWeight w F ≤ (n + 1) * f := by
      unfold finsetWeight
      calc ∑ x ∈ F, w x ≤ ∑ _x ∈ F, (n + 1) := Finset.sum_le_sum fun x _ => hw_le x
        _ = F.card * (n + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ f * (n + 1) := Nat.mul_le_mul_right (n + 1) hF
        _ = (n + 1) * f := Nat.mul_comm _ _
    nlinarith
  rcases not_isRobust_cases hnot with ⟨F, hF, h2⟩ | ⟨F, hF, hconn, u, v, hdist⟩
  · -- Case A: `J - F` is disconnected
    refine ⟨F, h2, ?_⟩
    have hle := graphPot_deleteVerts_le_self hw_pos J F
    have hFR : (finsetWeight w F : ℝ) ≤ 2 * (n : ℝ) * (f : ℝ) := by
      exact_mod_cast hF_weight_le F hF
    nlinarith
  · -- Case B: `J - F` is connected with `dist > Dprime n`
    let H := deleteVerts J F
    have hconnH : H.Connected := hconn
    have hdistH : Dprime n < H.dist u v := hdist
    let wH : {x : W // x ∉ F} → ℕ := fun x => w x.1
    have hwH_pos : ∀ x, 1 ≤ wH x := fun x => hw_pos x.1
    have h2r_lt : 2 * r < H.dist u v := by omega
    have hdisj := disjoint_closedBall_of_dist hconnH h2r_lt
    have hsum_balls :
        finsetWeight wH (closedBall H u r) + finsetWeight wH (closedBall H v r) ≤ totalWeight w := by
      have h1 : finsetWeight wH (closedBall H u r) + finsetWeight wH (closedBall H v r) ≤
          totalWeight wH := by
        unfold finsetWeight totalWeight
        rw [← Finset.sum_union hdisj]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      exact le_trans h1 (totalWeight_subtype_le w F)
    have hpick : ∃ x y : {z : W // z ∉ F},
        2 * r < H.dist x y ∧ 2 * finsetWeight wH (closedBall H x r) ≤ totalWeight w := by
      by_cases hle : finsetWeight wH (closedBall H u r) ≤ finsetWeight wH (closedBall H v r)
      · exact ⟨u, v, h2r_lt, by omega⟩
      · exact ⟨v, u, by rw [SimpleGraph.dist_comm]; exact h2r_lt, by omega⟩
    rcases hpick with ⟨x, y, hxy_dist, hsmall_r⟩
    set WJ : ℕ := totalWeight w
    let wk : ℕ → ℕ := fun k => finsetWeight wH (closedBall H x k)
    have hwk_pos : ∀ k, 1 ≤ wk k := by
      intro k
      have h1 : wH x ≤ wk k :=
        Finset.single_le_sum (f := wH) (fun _ _ => Nat.zero_le _) (mem_closedBall_self H x k)
      have h2 := hwH_pos x
      omega
    have hwk_mono : ∀ {j k}, j ≤ k → wk j ≤ wk k := fun hjk =>
      Finset.sum_le_sum_of_subset_of_nonneg (closedBall_mono H x hjk)
        (fun _ _ _ => Nat.zero_le _)
    have hwk_r_eq : wk r = finsetWeight wH (closedBall H x r) := rfl
    have hWJ_pos : 0 < WJ := by
      have := hwk_pos r
      omega
    have hWJ_posR : (0 : ℝ) < (WJ : ℝ) := by exact_mod_cast hWJ_pos
    let ψ : ℕ → ℝ := fun k => Real.log ((WJ : ℝ) / (wk k : ℝ))
    have hψ0_nonneg : 0 ≤ ψ 0 := by
      have hw0_pos : (0 : ℝ) < (wk 0 : ℝ) := by exact_mod_cast hwk_pos 0
      have hw0_le : (wk 0 : ℝ) ≤ (WJ : ℝ) := by
        exact_mod_cast le_trans (hwk_mono (Nat.zero_le r)) (by omega : wk r ≤ WJ)
      exact Real.log_nonneg ((one_le_div hw0_pos).mpr hw0_le)
    have hψ0_lt : ψ 0 < 3 * Real.log (n : ℝ) := by
      have hw0_ge1 : (1 : ℝ) ≤ (wk 0 : ℝ) := by exact_mod_cast hwk_pos 0
      have hdiv_le : (WJ : ℝ) / (wk 0 : ℝ) ≤ (WJ : ℝ) := div_le_self hWJ_posR.le hw0_ge1
      have hcube : (WJ : ℝ) < (n : ℝ) ^ 3 := by exact_mod_cast hWJ_lt_cube
      have hlt : (WJ : ℝ) / (wk 0 : ℝ) < (n : ℝ) ^ 3 := lt_of_le_of_lt hdiv_le hcube
      have hlog := Real.log_lt_log (div_pos hWJ_posR (by linarith)) hlt
      rw [Real.log_pow] at hlog
      push_cast at hlog
      exact hlog
    have hψr_ge : Real.log 2 ≤ ψ r := by
      refine Real.log_le_log (by norm_num) ?_
      have hwr_pos : (0 : ℝ) < (wk r : ℝ) := by exact_mod_cast hwk_pos r
      rw [le_div_iff₀ hwr_pos]
      exact_mod_cast hsmall_r
    have hbound_decay : Real.exp (-((r : ℝ) * θ)) * ψ 0 ≤ ψ r := by
      have hrθ : (r : ℝ) * θ = 5 * Real.log (Real.log (n : ℝ)) := by
        rw [hθ_eq]
        field_simp [hrR_pos.ne']
      have hexp_eq : Real.exp (-((r : ℝ) * θ)) = (Real.log (n : ℝ) ^ 5)⁻¹ := by
        rw [hrθ, Real.exp_neg, show (5 : ℝ) * Real.log (Real.log (n : ℝ)) =
            ((5 : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)) by norm_num,
          Real.exp_nat_mul, Real.exp_log hlogn_pos]
      have h1 : (Real.log (n : ℝ) ^ 5)⁻¹ * ψ 0 ≤
          (Real.log (n : ℝ) ^ 5)⁻¹ * (3 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hψ0_lt.le (by positivity)
      have h2 : (Real.log (n : ℝ) ^ 5)⁻¹ * (3 * Real.log (n : ℝ)) =
          3 / Real.log (n : ℝ) ^ 4 := by
        field_simp [hlogn_pos.ne']
      have h3 : 3 / Real.log (n : ℝ) ^ 4 < Real.log 2 := by
        have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
        have hpow4 : (1.6094 : ℝ) ^ 4 < Real.log (n : ℝ) ^ 4 :=
          pow_lt_pow_left₀ hlogn (by norm_num) (by decide)
        rw [div_lt_iff₀ (by positivity)]
        have hnum : (3 : ℝ) < (0.6931471803 : ℝ) * (1.6094 : ℝ) ^ 4 := by norm_num
        nlinarith
      rw [hexp_eq]
      linarith
    obtain ⟨j, hjr, hdrop_ψ⟩ :=
      exists_log_drop_le_of_decay hr_pos hθ_lt1 hψ0_nonneg hbound_decay
    let B := closedBall H x j
    let L := closedBall H x (j + 1) \ B
    have hBsub : B ⊆ closedBall H x (j + 1) := closedBall_mono H x (Nat.le_succ j)
    have hwj_pos : (0 : ℝ) < (wk j : ℝ) := by exact_mod_cast hwk_pos j
    have hwj1_pos : (0 : ℝ) < (wk (j + 1) : ℝ) := by exact_mod_cast hwk_pos (j + 1)
    have hwj_le : (wk j : ℝ) ≤ (wk (j + 1) : ℝ) := by exact_mod_cast hwk_mono (Nat.le_succ j)
    have hdiff_eq : ψ j - ψ (j + 1) = Real.log ((wk (j + 1) : ℝ) / (wk j : ℝ)) := by
      dsimp only [ψ]
      rw [Real.log_div hWJ_posR.ne' hwj_pos.ne', Real.log_div hWJ_posR.ne' hwj1_pos.ne',
        Real.log_div hwj1_pos.ne' hwj_pos.ne']
      ring
    have hdiff_nonneg : 0 ≤ ψ j - ψ (j + 1) := by
      rw [hdiff_eq]
      exact Real.log_nonneg ((one_le_div hwj_pos).mpr hwj_le)
    have hψj_le : ψ j ≤ ψ 0 := by
      dsimp only [ψ]
      refine Real.log_le_log (div_pos hWJ_posR hwj_pos) ?_
      exact div_le_div_of_nonneg_left hWJ_posR.le (by exact_mod_cast hwk_pos 0)
        (by exact_mod_cast hwk_mono (Nat.zero_le j))
    have hdiff_half : ψ j - ψ (j + 1) ≤ 1 / 2 := by
      have : θ * ψ j ≤ θ * (3 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_trans hψj_le hψ0_lt.le) hθ_pos.le
      linarith
    have hLweight_nat : finsetWeight wH L + wk j = wk (j + 1) := by
      dsimp only [finsetWeight, wk, L, B]
      rw [Finset.sum_sdiff hBsub]
    have hLweight_R : (finsetWeight wH L : ℝ) = (wk (j + 1) : ℝ) - (wk j : ℝ) := by
      have h : (finsetWeight wH L : ℝ) + (wk j : ℝ) = (wk (j + 1) : ℝ) := by
        exact_mod_cast hLweight_nat
      linarith
    have hL_bound : (finsetWeight wH L : ℝ) ≤ 2 * θ * ((wk j : ℝ) * ψ j) := by
      have hexp := exp_sub_one_le_two_mul hdiff_nonneg hdiff_half
      rw [hdiff_eq, Real.exp_log (div_pos hwj1_pos hwj_pos)] at hexp
      have hratio : (wk (j + 1) : ℝ) / (wk j : ℝ) - 1 ≤ 2 * θ * ψ j := by linarith [hdiff_eq]
      have hmul := mul_le_mul_of_nonneg_right hratio hwj_pos.le
      have hlhs : ((wk (j + 1) : ℝ) / (wk j : ℝ) - 1) * (wk j : ℝ) =
          (finsetWeight wH L : ℝ) := by
        rw [hLweight_R]; field_simp [hwj_pos.ne']
      linarith
    have hj_dist : j + 1 < H.dist x y := by omega
    obtain ⟨C_ball, hCweight, h2comp⟩ := ball_layer_isolation_weighted hconnH wH hj_dist
    let S : Finset W := F ∪ L.image Subtype.val
    let iso := (deleteVertsDeleteIso J F L).symm
    have h2S : 2 ≤ numComponents (deleteVerts J S) := by
      rw [numComponents_congr iso]; exact h2comp
    let C_ball_S : (deleteVerts J S).ConnectedComponent :=
      iso.symm.connectedComponentEquiv C_ball
    have hC_ball_S_weight :
        compWeight (fun z : {y : W // y ∉ S} => w z.1) C_ball_S = wk j := by
      have hCw : compWeight (fun z : {v : {y : W // y ∉ F} // v ∉ L} => wH z.1) C_ball = wk j :=
        hCweight
      rw [← hCw]
      let _ : Fintype C_ball_S := Fintype.ofFinite _
      let _ : Fintype C_ball := Fintype.ofFinite _
      rw [compWeight_eq, compWeight_eq]
      let eqSupp : C_ball ≃ C_ball_S := ConnectedComponent.isoEquivSupp iso.symm C_ball
      exact (Fintype.sum_equiv eqSupp _ _ (fun _ => rfl)).symm
    have hsmall_S :
        2 * compWeight (fun z : {y : W // y ∉ S} => w z.1) C_ball_S ≤ totalWeight w := by
      rw [hC_ball_S_weight]
      exact le_trans (Nat.mul_le_mul_left 2 (hwk_mono (Nat.le_of_lt hjr))) hsmall_r
    have hdrop := weighted_potential_drop_of_small_component hw_pos C_ball_S hsmall_S
    rw [hC_ball_S_weight] at hdrop
    have hS_weight_le : finsetWeight w S ≤ 2 * n * f + finsetWeight wH L := by
      have hdisj_FL : Disjoint F (L.image Subtype.val) := by
        rw [Finset.disjoint_left]
        intro z hzF hzL
        rcases Finset.mem_image.mp hzL with ⟨y, _, rfl⟩
        exact y.2 hzF
      have hLimg : finsetWeight w (L.image Subtype.val) = finsetWeight wH L := by
        unfold finsetWeight
        exact Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h)
      have hSsum : finsetWeight w S = finsetWeight w F + finsetWeight wH L := by
        dsimp only [S, finsetWeight]
        rw [Finset.sum_union hdisj_FL]
        exact congrArg (finsetWeight w F + ·) hLimg
      have hFw := hF_weight_le F hF
      omega
    have hS_weight_R : (finsetWeight w S : ℝ) ≤ 2 * (n : ℝ) * (f : ℝ) + (finsetWeight wH L : ℝ) := by
      exact_mod_cast hS_weight_le
    refine ⟨S, h2S, ?_⟩
    have hdrop' : (wk j : ℝ) * ψ j ≤
        (totalWeight w : ℝ) * Real.log (totalWeight w : ℝ) -
          graphPot (fun z : {y : W // y ∉ S} => w z.1) (deleteVerts J S) := hdrop
    have hL_step :
        (finsetWeight wH L : ℝ) ≤
          2 * θ * ((totalWeight w : ℝ) * Real.log (totalWeight w : ℝ) -
            graphPot (fun z : {y : W // y ∉ S} => w z.1) (deleteVerts J S)) := by
      have := mul_le_mul_of_nonneg_left hdrop' (show 0 ≤ 2 * θ by positivity)
      linarith
    linarith

private lemma isRobust_comp_to_induce {V : Type*} {G : SimpleGraph V}
    {C : G.ConnectedComponent} {D f : ℕ} (h : IsRobust C.toSimpleGraph D f) :
    IsRobust (G.induce {v | G.connectedComponentMk v = C}) D f :=
  h

/-- **Lemma 2.4 (Weighted robust-diameter decomposition):**
For `n ≥ 5`, `1 ≤ |V| ≤ n`, nonempty `N' ⊆ V`, and `f ≥ 1`, there exists `Z ⊆ V` such that
`deleteVerts K Z` is nonempty, every connected component of `deleteVerts K Z` satisfies
`IsRobust _ (Dprime n) f`, and writing `M := numComponents (deleteVerts K Z) ≥ 1`,
`|Z ∩ N'| ≤ 2 f (M - 1) + (1 / 15) |N'|`. -/
theorem exists_weighted_robust_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (n f : ℕ) (K : SimpleGraph V) (N' : Finset V)
    (hn : 5 ≤ n) (hpos : 1 ≤ Fintype.card V) (hcard : Fintype.card V ≤ n)
    (hN' : N'.Nonempty) (hf : 1 ≤ f) :
    ∃ Z : Finset V,
      Nonempty {x : V // x ∉ Z} ∧
      (∀ C : (deleteVerts K Z).ConnectedComponent,
        IsRobust ((deleteVerts K Z).induce {v | (deleteVerts K Z).connectedComponentMk v = C})
          (Dprime n) f) ∧
      1 ≤ numComponents (deleteVerts K Z) ∧
      ((Z ∩ N').card : ℝ) ≤
        2 * (f : ℝ) * ((numComponents (deleteVerts K Z) : ℝ) - 1) +
        (1 / 15 : ℝ) * (N'.card : ℝ) := by
  have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hlogn : (1.6094 : ℝ) < Real.log (n : ℝ) := log_gt_of_five_le hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn]
  have hlam : (0.4758 : ℝ) < Real.log (Real.log (n : ℝ)) := log_log_gt_of_five_le hn
  have hlam_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith only [hlam]
  have hDge : 1532 ≤ Dprime n := Dprime_ge_of_five_le hn
  have hDceil : 2000 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (Dprime n : ℝ) :=
    Nat.le_ceil _
  set r : ℕ := Dprime n / 2
  have hr_pos : 0 < r := by omega
  have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hr_ge : 900 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (r : ℝ) := by
    have hnat : Dprime n ≤ 2 * r + 1 := by omega
    have hR : (Dprime n : ℝ) ≤ 2 * (r : ℝ) + 1 := by exact_mod_cast hnat
    have hprod : (0.7 : ℝ) < Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by nlinarith only [hlogn, hlam]
    linarith only [hDceil, hR, hprod]
  set θ : ℝ := 5 * Real.log (Real.log (n : ℝ)) / (r : ℝ)
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ 1 / (180 * Real.log (n : ℝ)) := by
    dsimp only [θ]
    rw [div_le_div_iff₀ hrR_pos (by positivity)]
    linarith only [hr_ge]
  have h3θl : 3 * θ * Real.log (n : ℝ) ≤ 1 / 60 := by
    have hmul := mul_le_mul_of_nonneg_left hθ_le (show (0 : ℝ) ≤ 3 * Real.log (n : ℝ) by positivity)
    have hrhs : 3 * Real.log (n : ℝ) * (1 / (180 * Real.log (n : ℝ))) = 1 / 60 := by
      field_simp [hlogn_pos.ne']
      norm_num
    linarith only [hmul, hrhs]
  have hθ_lt1 : θ < 1 := by
    have h1 : (1 : ℝ) / (180 * Real.log (n : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith only [hlogn]
    linarith only [hθ_le, h1]
  have hw_pos : ∀ v, 1 ≤ vertWeight n N' v := vertWeight_pos n N'
  have hw_total : totalWeight (vertWeight n N') = n * N'.card + Fintype.card V := by
    have h := finsetWeight_vertWeight n N' Finset.univ
    simpa [totalWeight, finsetWeight] using h
  have hw_total_le : totalWeight (vertWeight n N') ≤ n * (N'.card + 1) := by
    rw [hw_total, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_left hcard _
  have hw_total_lt_cube : totalWeight (vertWeight n N') < n ^ 3 := by
    have hN'le : N'.card ≤ n := le_trans (Finset.card_le_univ N') hcard
    have h1 : n * (N'.card + 1) ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
    have h2 : n + 1 < n * n := by nlinarith only [hn]
    have h3 : n * (n + 1) < n * (n * n) := Nat.mul_lt_mul_of_pos_left h2 (by omega)
    have h4 : n ^ 3 = n * (n * n) := by ring
    omega
  have hWf_nonneg : 0 ≤ 2 * (n : ℝ) * (f : ℝ) := by positivity
  obtain ⟨Z, hZne, hZrob, hZnum, hZcost⟩ :=
    exists_weighted_robust_decomp_of_step K (vertWeight n N') (Dprime n) f
      (2 * (n : ℝ) * (f : ℝ)) (2 * θ) hWf_nonneg hVne
      (fun Z₁ C₀ hnotC0 => by
        have : Fintype C₀ := Fintype.ofFinite _
        have hcomp_eq :
            compWeight (fun v : {x : V // x ∉ Z₁} => vertWeight n N' v.1) C₀ =
              totalWeight (fun x : C₀ => vertWeight n N' x.1.1) := by
          rw [compWeight_eq]; rfl
        have hWJ_lt_cube : totalWeight (fun x : C₀ => vertWeight n N' x.1.1) < n ^ 3 := by
          have h1 : totalWeight (fun x : C₀ => vertWeight n N' x.1.1) ≤
              totalWeight (vertWeight n N') := by
            rw [← hcomp_eq]
            exact le_trans
              (compWeight_le_total (fun v : {x : V // x ∉ Z₁} => vertWeight n N' v.1) C₀)
              (totalWeight_subtype_le (vertWeight n N') Z₁)
          omega
        obtain ⟨S, hS2, hScost⟩ := weighted_decomp_step C₀.toSimpleGraph
          (fun x : C₀ => vertWeight n N' x.1.1) n f θ hn
          (fun x => hw_pos x.1.1) (fun x => vertWeight_le n N' x.1.1)
          hWJ_lt_cube rfl hθ_pos h3θl hθ_lt1 hnotC0
        refine ⟨S, hS2, ?_⟩
        have hcomp_pot :
            compPot (fun v : {x : V // x ∉ Z₁} => vertWeight n N' v.1) C₀ =
              (totalWeight (fun x : C₀ => vertWeight n N' x.1.1) : ℝ) *
                Real.log (totalWeight (fun x : C₀ => vertWeight n N' x.1.1) : ℝ) := by
          unfold compPot
          rw [hcomp_eq]
        rw [hcomp_pot]
        exact hScost)
  have hpot0 :
      graphPot (fun v : {x : V // x ∉ (∅ : Finset V)} => vertWeight n N' v.1) (deleteVerts K ∅) ≤
        3 * Real.log (n : ℝ) * ((n : ℝ) * ((N'.card : ℝ) + 1)) := by
    have hsum0 :
        totalWeight (fun v : {x : V // x ∉ (∅ : Finset V)} => vertWeight n N' v.1) ≤
          totalWeight (vertWeight n N') :=
      totalWeight_subtype_le (vertWeight n N') ∅
    have hsum0_le_cube :
        (totalWeight (fun v : {x : V // x ∉ (∅ : Finset V)} => vertWeight n N' v.1) : ℝ) ≤
          (n : ℝ) ^ 3 := by
      have : totalWeight (fun v : {x : V // x ∉ (∅ : Finset V)} => vertWeight n N' v.1) ≤ n ^ 3 :=
        le_trans hsum0 hw_total_lt_cube.le
      exact_mod_cast this
    have h1 := graphPot_le_total_mul_log
      (fun v : {x : V // x ∉ (∅ : Finset V)} => hw_pos v.1) (deleteVerts K ∅) hsum0_le_cube
    rw [Real.log_pow] at h1
    push_cast at h1
    have hsum0_le :
        (totalWeight (fun v : {x : V // x ∉ (∅ : Finset V)} => vertWeight n N' v.1) : ℝ) ≤
          (n : ℝ) * ((N'.card : ℝ) + 1) := by
      have : totalWeight (fun v : {x : V // x ∉ (∅ : Finset V)} => vertWeight n N' v.1) ≤
          n * (N'.card + 1) := le_trans hsum0 hw_total_le
      exact_mod_cast this
    have hmul := mul_le_mul_of_nonneg_right hsum0_le (show 0 ≤ 3 * Real.log (n : ℝ) by positivity)
    linarith only [h1, hmul]
  have hpotZ :
      0 ≤ graphPot (fun v : {x : V // x ∉ Z} => vertWeight n N' v.1) (deleteVerts K Z) :=
    graphPot_nonneg (w := fun v : {x : V // x ∉ Z} => vertWeight n N' v.1)
      (fun v => hw_pos v.1) (deleteVerts K Z)
  have hZ_lower : (n : ℝ) * ((Z ∩ N').card : ℝ) ≤ (finsetWeight (vertWeight n N') Z : ℝ) := by
    have h : n * (Z ∩ N').card ≤ finsetWeight (vertWeight n N') Z := by
      rw [finsetWeight_vertWeight]; omega
    exact_mod_cast h
  have hN'_ge1 : (1 : ℝ) ≤ (N'.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hN'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcombined :
      (n : ℝ) * ((Z ∩ N').card : ℝ) ≤
        2 * (n : ℝ) * (f : ℝ) * ((numComponents (deleteVerts K Z) : ℝ) - 1) +
        (1 / 30 : ℝ) * (n : ℝ) * ((N'.card : ℝ) + 1) := by
    have hsub :
        graphPot (fun v : {x : V // x ∉ (∅ : Finset V)} => vertWeight n N' v.1) (deleteVerts K ∅) -
          graphPot (fun v : {x : V // x ∉ Z} => vertWeight n N' v.1) (deleteVerts K Z) ≤
        3 * Real.log (n : ℝ) * ((n : ℝ) * ((N'.card : ℝ) + 1)) := by
      linarith only [hpot0, hpotZ]
    have h1 := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 2 * θ by positivity)
    have h2 : 2 * θ * (3 * Real.log (n : ℝ) * ((n : ℝ) * ((N'.card : ℝ) + 1))) =
        (2 * (3 * θ * Real.log (n : ℝ))) * ((n : ℝ) * ((N'.card : ℝ) + 1)) := by ring
    have h3 : 2 * (3 * θ * Real.log (n : ℝ)) ≤ 1 / 30 := by linarith only [h3θl]
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (n : ℝ) * ((N'.card : ℝ) + 1) by positivity)
    linarith only [hZ_lower, hZcost, h1, h2, h4]
  have hfinal :
      (n : ℝ) * ((Z ∩ N').card : ℝ) ≤
        (n : ℝ) * (2 * (f : ℝ) * ((numComponents (deleteVerts K Z) : ℝ) - 1) +
          (1 / 15 : ℝ) * (N'.card : ℝ)) := by
    have hN'_step : (1 / 30 : ℝ) * ((N'.card : ℝ) + 1) ≤ (1 / 15 : ℝ) * (N'.card : ℝ) := by
      linarith only [hN'_ge1]
    have hN'_mul :
        (n : ℝ) * ((1 / 30 : ℝ) * ((N'.card : ℝ) + 1)) ≤
          (n : ℝ) * ((1 / 15 : ℝ) * (N'.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hN'_step hn_pos.le
    linarith only [hcombined, hN'_mul]
  exact ⟨Z, hZne, fun C => isRobust_comp_to_induce (hZrob C), hZnum,
    le_of_mul_le_mul_left hfinal hn_pos⟩

end WeightedDecomp

/-! ## 5. Lemma 2.5: Dense Robust-Diameter Core -/

section DenseCore

/-- Edge set of the induced subgraph `G[U]`, represented as a subset of `G.edgeFinset`. -/
private noncomputable def inducedEdgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ U)

private lemma mem_inducedEdgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {U : Finset V} {e : Sym2 V} :
    e ∈ inducedEdgeFinset G U ↔ e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ U := by
  classical
  simp [inducedEdgeFinset]

private lemma card_edgeFinset_eq_natCard_edgeSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset.card = Nat.card G.edgeSet := by
  rw [Nat.card_eq_fintype_card]
  unfold SimpleGraph.edgeFinset
  exact Set.toFinset_card G.edgeSet

private lemma inducedEdgeFinset_univ_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (inducedEdgeFinset G Finset.univ).card = Nat.card G.edgeSet := by
  classical
  have hEq : inducedEdgeFinset G Finset.univ = G.edgeFinset := by
    ext e
    simp [inducedEdgeFinset]
  rw [hEq, card_edgeFinset_eq_natCard_edgeSet]

private lemma inducedEdgeFinset_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) :
    inducedEdgeFinset G U₁ ⊆ inducedEdgeFinset G U₂ := by
  intro e he
  rw [mem_inducedEdgeFinset] at he ⊢
  exact ⟨he.1, fun x hx => h (he.2 x hx)⟩

private lemma two_mul_inducedEdgeFinset_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) :
    2 * (inducedEdgeFinset G U).card ≤ U.card * (U.card - 1) := by
  classical
  let P : Finset (V × V) := U.offDiag.filter (fun p => G.Adj p.1 p.2)
  have hP_le : P.card ≤ U.card * (U.card - 1) := by
    calc P.card ≤ U.offDiag.card := Finset.card_filter_le _ _
      _ = U.card * U.card - U.card := Finset.offDiag_card U
      _ = U.card * (U.card - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hmaps : ∀ p ∈ P, s(p.1, p.2) ∈ inducedEdgeFinset G U := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hoff, hadj⟩
    rcases Finset.mem_offDiag.mp hoff with ⟨h1, h2, _⟩
    rw [mem_inducedEdgeFinset]
    refine ⟨hadj, fun x hx => ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  have hfiber : ∀ e ∈ inducedEdgeFinset G U,
      2 ≤ (P.filter (fun p => s(p.1, p.2) = e)).card := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rcases mem_inducedEdgeFinset.mp he with ⟨hadj_mem, hU⟩
      have hadj : G.Adj a b := hadj_mem
      have haU : a ∈ U := hU a (Sym2.mem_mk_left a b)
      have hbU : b ∈ U := hU b (Sym2.mem_mk_right a b)
      have hab : a ≠ b := hadj.ne
      have h1 : (a, b) ∈ P.filter (fun p => s(p.1, p.2) = s(a, b)) := by
        simp [P, Finset.mem_offDiag, haU, hbU, hab, hadj]
      have h2 : (b, a) ∈ P.filter (fun p => s(p.1, p.2) = s(a, b)) := by
        simp [P, Finset.mem_offDiag, haU, hbU, hab.symm, hadj.symm]
      have hne : (a, b) ≠ (b, a) := fun hEq => hab (congrArg Prod.fst hEq)
      exact Finset.one_lt_card.mpr ⟨(a, b), h1, (b, a), h2, hne⟩
  have hsum :
      ∑ e ∈ inducedEdgeFinset G U, (P.filter (fun p => s(p.1, p.2) = e)).card = P.card :=
    Finset.sum_card_fiberwise_eq_card_filter _ _ _ |>.trans (by
      rw [Finset.filter_true_of_mem hmaps])
  have h2le : 2 * (inducedEdgeFinset G U).card ≤ P.card := by
    rw [← hsum]
    calc 2 * (inducedEdgeFinset G U).card
        = ∑ _e ∈ inducedEdgeFinset G U, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ inducedEdgeFinset G U, (P.filter (fun p => s(p.1, p.2) = e)).card :=
          Finset.sum_le_sum hfiber
  exact le_trans h2le hP_le

private lemma inducedEdgeFinset_cover_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {U U₁ U₂ : Finset V}
    (hcov : ∀ e ∈ inducedEdgeFinset G U,
      e ∈ inducedEdgeFinset G U₁ ∨ e ∈ inducedEdgeFinset G U₂) :
    (inducedEdgeFinset G U).card ≤
      (inducedEdgeFinset G U₁).card + (inducedEdgeFinset G U₂).card := by
  have hsub : inducedEdgeFinset G U ⊆ inducedEdgeFinset G U₁ ∪ inducedEdgeFinset G U₂ := by
    intro e he
    exact Finset.mem_union.mpr (hcov e he)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private lemma inducedEdgeFinset_diff_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {U U₁ U₂ : Finset V}
    (hU₂ : U₂ ⊆ U) (hdiff_sub : U \ U₂ ⊆ U₁)
    (hcov : ∀ e ∈ inducedEdgeFinset G U,
      e ∈ inducedEdgeFinset G U₁ ∨ e ∈ inducedEdgeFinset G U₂) :
    (inducedEdgeFinset G U).card ≤
      (inducedEdgeFinset G U₂).card + (U \ U₂).card * (U₁.card - 1) := by
  have hE₂ : inducedEdgeFinset G U₂ ⊆ inducedEdgeFinset G U := inducedEdgeFinset_mono G hU₂
  have hsplit :
      (inducedEdgeFinset G U \ inducedEdgeFinset G U₂).card + (inducedEdgeFinset G U₂).card =
        (inducedEdgeFinset G U).card :=
    Finset.card_sdiff_add_card_eq_card hE₂
  let cover : Finset (Sym2 V) :=
    (U \ U₂).biUnion (fun a => (U₁.erase a).image (fun b => s(a, b)))
  have hsub : inducedEdgeFinset G U \ inducedEdgeFinset G U₂ ⊆ cover := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heU, heNotU₂⟩
    have heU₁ : e ∈ inducedEdgeFinset G U₁ := (hcov e heU).resolve_right heNotU₂
    induction e using Sym2.ind with
    | _ x y =>
      rcases mem_inducedEdgeFinset.mp heU with ⟨hadj_mem, hxU⟩
      rcases mem_inducedEdgeFinset.mp heU₁ with ⟨_, hxU₁⟩
      have hadj : G.Adj x y := hadj_mem
      have hxy : x ≠ y := hadj.ne
      have hx_in_U : x ∈ U := hxU x (Sym2.mem_mk_left x y)
      have hy_in_U : y ∈ U := hxU y (Sym2.mem_mk_right x y)
      have hx_in_U₁ : x ∈ U₁ := hxU₁ x (Sym2.mem_mk_left x y)
      have hy_in_U₁ : y ∈ U₁ := hxU₁ y (Sym2.mem_mk_right x y)
      have hnotboth : ¬ (x ∈ U₂ ∧ y ∈ U₂) := by
        rintro ⟨hx2, hy2⟩
        apply heNotU₂
        rw [mem_inducedEdgeFinset]
        refine ⟨hadj_mem, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
      by_cases hx2 : x ∈ U₂
      · have hy2 : y ∉ U₂ := fun h => hnotboth ⟨hx2, h⟩
        refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hy_in_U, hy2⟩, ?_⟩
        refine Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxy, hx_in_U₁⟩, Sym2.eq_swap⟩
      · refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx_in_U, hx2⟩, ?_⟩
        refine Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, hy_in_U₁⟩, rfl⟩
  have hcover_card : cover.card ≤ (U \ U₂).card * (U₁.card - 1) := by
    calc cover.card
        ≤ ∑ a ∈ U \ U₂, ((U₁.erase a).image (fun b => s(a, b))).card := Finset.card_biUnion_le
      _ ≤ ∑ a ∈ U \ U₂, (U₁.erase a).card :=
          Finset.sum_le_sum fun a _ => Finset.card_image_le
      _ = ∑ _a ∈ U \ U₂, (U₁.card - 1) :=
          Finset.sum_congr rfl fun a ha => Finset.card_erase_of_mem (hdiff_sub ha)
      _ = (U \ U₂).card * (U₁.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hle : (inducedEdgeFinset G U \ inducedEdgeFinset G U₂).card ≤
      (U \ U₂).card * (U₁.card - 1) := le_trans (Finset.card_le_card hsub) hcover_card
  omega

/-- Auxiliary potential `φ(x) = x + 8 θ x ln x` used in Lemma 2.5. -/
private noncomputable def corePhi (θ x : ℝ) : ℝ :=
  x + 8 * θ * x * Real.log x

private lemma corePhi_sub {θ x₁ x₂ : ℝ} (hθ : 0 < θ) (hx₁ : 1 ≤ x₁) (hle : x₁ ≤ x₂) :
    x₂ - x₁ ≤ corePhi θ x₂ - corePhi θ x₁ := by
  have hlog_le : Real.log x₁ ≤ Real.log x₂ := Real.log_le_log (by linarith) hle
  have hlog1 : 0 ≤ Real.log x₁ := Real.log_nonneg hx₁
  have hprod : x₁ * Real.log x₁ ≤ x₂ * Real.log x₂ := by nlinarith
  unfold corePhi
  nlinarith

private lemma corePhi_mono {θ x₁ x₂ : ℝ} (hθ : 0 < θ) (hx₁ : 1 ≤ x₁) (hle : x₁ ≤ x₂) :
    corePhi θ x₁ ≤ corePhi θ x₂ := by
  linarith [corePhi_sub hθ hx₁ hle]

private lemma corePhi_superadd {θ x₁ x₂ : ℝ} (hθ : 0 < θ) (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) :
    corePhi θ x₁ + corePhi θ x₂ ≤ corePhi θ (x₁ + x₂) := by
  have h1 : Real.log x₁ ≤ Real.log (x₁ + x₂) := Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log x₂ ≤ Real.log (x₁ + x₂) := Real.log_le_log (by linarith) (by linarith)
  have hmul1 : 8 * θ * x₁ * Real.log x₁ ≤ 8 * θ * x₁ * Real.log (x₁ + x₂) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hmul2 : 8 * θ * x₂ * Real.log x₂ ≤ 8 * θ * x₂ * Real.log (x₁ + x₂) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  unfold corePhi
  linarith

private lemma dense_core_small_U1_contra {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : ℕ) (θ : ℝ) (hθ : 0 < θ)
    {U U₁ U₂ : Finset V}
    (hU_dense : 10 * (f : ℝ) * corePhi θ ((U.card - f : ℕ) : ℝ) < ((inducedEdgeFinset G U).card : ℝ))
    (hU_min : ∀ U' : Finset V, U'.card < U.card →
      ¬ (2 * f < U'.card ∧
          10 * (f : ℝ) * corePhi θ ((U'.card - f : ℕ) : ℝ) < ((inducedEdgeFinset G U').card : ℝ)))
    (hU₂sub : U₂ ⊆ U) (hdiff_sub : U \ U₂ ⊆ U₁)
    (hU₂lt : U₂.card < U.card) (hU₂gt : 2 * f < U₂.card) (hU₁le : U₁.card ≤ 2 * f)
    (hf : 1 ≤ f)
    (hcov : ∀ e ∈ inducedEdgeFinset G U,
      e ∈ inducedEdgeFinset G U₁ ∨ e ∈ inducedEdgeFinset G U₂) : False := by
  have hdiff_edges := inducedEdgeFinset_diff_le G hU₂sub hdiff_sub hcov
  have hdiff_card : (U \ U₂).card + U₂.card = U.card := Finset.card_sdiff_add_card_eq_card hU₂sub
  have hu2_ge1 : (1 : ℝ) ≤ ((U₂.card - f : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ U₂.card - f by omega)
  have hu2_le_u : ((U₂.card - f : ℕ) : ℝ) ≤ ((U.card - f : ℕ) : ℝ) := by
    exact_mod_cast (show U₂.card - f ≤ U.card - f by omega)
  have hφ_drop : ((U \ U₂).card : ℝ) ≤
      corePhi θ ((U.card - f : ℕ) : ℝ) - corePhi θ ((U₂.card - f : ℕ) : ℝ) := by
    have hsub := corePhi_sub hθ hu2_ge1 hu2_le_u
    have hnat : U₂.card - f + (U \ U₂).card = U.card - f := by omega
    have hR : ((U₂.card - f : ℕ) : ℝ) + ((U \ U₂).card : ℝ) = ((U.card - f : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hU₂_dense :
      10 * (f : ℝ) * corePhi θ ((U₂.card - f : ℕ) : ℝ) < ((inducedEdgeFinset G U₂).card : ℝ) := by
    have h1 : ((inducedEdgeFinset G U).card : ℝ) ≤
        ((inducedEdgeFinset G U₂).card : ℝ) + ((U \ U₂).card : ℝ) * (2 * (f : ℝ)) := by
      have hnat : (inducedEdgeFinset G U).card ≤
          (inducedEdgeFinset G U₂).card + (U \ U₂).card * (2 * f) := by
        have : U₁.card - 1 ≤ 2 * f := by omega
        exact le_trans hdiff_edges (Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _)
      exact_mod_cast hnat
    have hUdiff_nn : (0 : ℝ) ≤ ((U \ U₂).card : ℝ) := Nat.cast_nonneg _
    have hfR : (0 : ℝ) ≤ (f : ℝ) := Nat.cast_nonneg f
    nlinarith
  exact hU_min U₂ hU₂lt ⟨hU₂gt, hU₂_dense⟩

/-- Case A of Lemma 2.5: disconnecting `G[U] - F` with `|F| ≤ f` contradicts minimality of `U`. -/
private lemma dense_core_caseA {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : ℕ) (θ : ℝ) (hf : 1 ≤ f) (hθ : 0 < θ)
    {U : Finset V} (hv_gt_18f : 18 * f < U.card)
    (hU_dense : 10 * (f : ℝ) * corePhi θ ((U.card - f : ℕ) : ℝ) < ((inducedEdgeFinset G U).card : ℝ))
    (hU_min : ∀ U' : Finset V, U'.card < U.card →
      ¬ (2 * f < U'.card ∧
          10 * (f : ℝ) * corePhi θ ((U'.card - f : ℕ) : ℝ) < ((inducedEdgeFinset G U').card : ℝ)))
    (F : Finset {x : V // x ∈ U}) (hF : F.card ≤ f)
    (h2comp : 2 ≤ numComponents (deleteVerts (G.induce (U : Set V)) F)) : False := by
  classical
  let J := G.induce (U : Set V)
  have hnotpre : ¬ (deleteVerts J F).Preconnected :=
    (two_le_numComponents_iff_not_preconnected _).mp h2comp
  have hsurv_pos : 0 < Fintype.card {z : {x : V // x ∈ U} // z ∉ F} := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe]
    omega
  obtain ⟨z₀⟩ := Fintype.card_pos_iff.mp hsurv_pos
  let C₀ : (deleteVerts J F).ConnectedComponent := (deleteVerts J F).connectedComponentMk z₀
  let F_V : Finset V := F.image Subtype.val
  have hFV_sub : F_V ⊆ U := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    exact y.2
  have hFV_card : F_V.card = F.card := Finset.card_image_of_injective F Subtype.val_injective
  let A₀ : Finset V :=
    (Finset.univ.filter (fun z : {x : {y : V // y ∈ U} // x ∉ F} =>
      (deleteVerts J F).connectedComponentMk z = C₀)).image (fun z => z.1.1)
  let B₀ : Finset V := (U \ F_V) \ A₀
  have hA₀_sub : A₀ ⊆ U \ F_V := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩
    refine Finset.mem_sdiff.mpr ⟨z.1.2, fun hFmem => ?_⟩
    rcases Finset.mem_image.mp hFmem with ⟨y, hyF, hyx⟩
    exact z.2 (Subtype.ext hyx ▸ hyF)
  have hA₀_ne : A₀.Nonempty :=
    ⟨z₀.1.1, Finset.mem_image.mpr ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
  have hB₀_ne : B₀.Nonempty := by
    have hex : ∃ z : {x : {y : V // y ∈ U} // x ∉ F},
        (deleteVerts J F).connectedComponentMk z ≠ C₀ := by
      by_contra hall
      push Not at hall
      apply hnotpre
      intro a b
      exact ConnectedComponent.exact ((hall a).trans (hall b).symm)
    rcases hex with ⟨z, hzne⟩
    have hz_not_FV : z.1.1 ∉ F_V := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨y, hyF, hyz⟩
      exact z.2 (Subtype.ext hyz ▸ hyF)
    have hz_not_A₀ : z.1.1 ∉ A₀ := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨w, hw, hwz⟩
      have hwEq : w = z := Subtype.ext (Subtype.ext hwz)
      exact hzne (hwEq ▸ (Finset.mem_filter.mp hw).2)
    exact ⟨z.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨z.1.2, hz_not_FV⟩, hz_not_A₀⟩⟩
  have hno_edge₀ : ∀ a ∈ A₀, ∀ b ∈ B₀, ¬ G.Adj a b := by
    intro a ha b hb hadj
    rcases Finset.mem_image.mp ha with ⟨za, hza, rfl⟩
    rcases Finset.mem_sdiff.mp hb with ⟨hbUF, hbNotA⟩
    rcases Finset.mem_sdiff.mp hbUF with ⟨hbU, hbNotFV⟩
    have hbNotF : (⟨b, hbU⟩ : {x : V // x ∈ U}) ∉ F := fun hFmem =>
      hbNotFV (Finset.mem_image_of_mem Subtype.val hFmem)
    let zb : {x : {y : V // y ∈ U} // x ∉ F} := ⟨⟨b, hbU⟩, hbNotF⟩
    have hadj' : (deleteVerts J F).Adj za zb := hadj
    have hzbC : (deleteVerts J F).connectedComponentMk zb = C₀ :=
      (ConnectedComponent.sound hadj'.reachable).symm.trans (Finset.mem_filter.mp hza).2
    exact hbNotA (Finset.mem_image.mpr ⟨zb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzbC⟩, rfl⟩)
  have hpart : ∃ A B : Finset V,
      A.Nonempty ∧ B.Nonempty ∧ A.card ≤ B.card ∧ Disjoint A B ∧
      A ∪ B = U \ F_V ∧ (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) := by
    have hdisj₀ : Disjoint A₀ B₀ := Finset.disjoint_sdiff
    have hunion₀ : A₀ ∪ B₀ = U \ F_V := Finset.union_sdiff_of_subset hA₀_sub
    by_cases hle : A₀.card ≤ B₀.card
    · exact ⟨A₀, B₀, hA₀_ne, hB₀_ne, hle, hdisj₀, hunion₀, hno_edge₀⟩
    · exact ⟨B₀, A₀, hB₀_ne, hA₀_ne, by omega, hdisj₀.symm,
        by rw [Finset.union_comm, hunion₀], fun b hb a ha hadj => hno_edge₀ a ha b hb hadj.symm⟩
  rcases hpart with ⟨A, B, hAne, hBne, hAB_le, hAB_disj, hAB_union, hAB_noedge⟩
  let U₁ : Finset V := A ∪ F_V
  let U₂ : Finset V := B ∪ F_V
  have hA_disj_F : Disjoint A F_V := by
    rw [Finset.disjoint_left]
    intro x hxA hxF
    exact (Finset.mem_sdiff.mp (hAB_union ▸ Finset.mem_union_left _ hxA)).2 hxF
  have hB_disj_F : Disjoint B F_V := by
    rw [Finset.disjoint_left]
    intro x hxB hxF
    exact (Finset.mem_sdiff.mp (hAB_union ▸ Finset.mem_union_right _ hxB)).2 hxF
  have hU₁_card : U₁.card = A.card + F_V.card := Finset.card_union_of_disjoint hA_disj_F
  have hU₂_card : U₂.card = B.card + F_V.card := Finset.card_union_of_disjoint hB_disj_F
  have hv_split : A.card + B.card + F_V.card = U.card := by
    have h1 : A.card + B.card = (U \ F_V).card := by
      rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
    have h2 : (U \ F_V).card + F_V.card = U.card := Finset.card_sdiff_add_card_eq_card hFV_sub
    omega
  have hU₁_lt : U₁.card < U.card := by have := Finset.card_pos.mpr hBne; omega
  have hU₂_lt : U₂.card < U.card := by have := Finset.card_pos.mpr hAne; omega
  have hU₂_gt : 2 * f < U₂.card := by omega
  have hU₂_sub : U₂ ⊆ U := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxB | hxF
    · exact (Finset.mem_sdiff.mp (hAB_union ▸ Finset.mem_union_right _ hxB)).1
    · exact hFV_sub hxF
  have hdiff_sub : U \ U₂ ⊆ U₁ := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxU, hxNotU₂⟩
    have hxNotF : x ∉ F_V := fun h => hxNotU₂ (Finset.mem_union_right _ h)
    have hxNotB : x ∉ B := fun h => hxNotU₂ (Finset.mem_union_left _ h)
    have hxAB : x ∈ A ∪ B := hAB_union.symm ▸ Finset.mem_sdiff.mpr ⟨hxU, hxNotF⟩
    exact Finset.mem_union_left _ ((Finset.mem_union.mp hxAB).resolve_right hxNotB)
  have hcov : ∀ e ∈ inducedEdgeFinset G U,
      e ∈ inducedEdgeFinset G U₁ ∨ e ∈ inducedEdgeFinset G U₂ := by
    intro e he
    induction e using Sym2.ind with
    | _ p q =>
      rcases mem_inducedEdgeFinset.mp he with ⟨hadj_mem, hU_pq⟩
      have hadj : G.Adj p q := hadj_mem
      have hpU : p ∈ U := hU_pq p (Sym2.mem_mk_left p q)
      have hqU : q ∈ U := hU_pq q (Sym2.mem_mk_right p q)
      have hmem_split : ∀ z ∈ U, z ∈ A ∨ z ∈ B ∨ z ∈ F_V := by
        intro z hz
        by_cases hzF : z ∈ F_V
        · exact Or.inr (Or.inr hzF)
        · rcases Finset.mem_union.mp (hAB_union.symm ▸ Finset.mem_sdiff.mpr ⟨hz, hzF⟩) with
            hzA | hzB
          · exact Or.inl hzA
          · exact Or.inr (Or.inl hzB)
      by_cases hpA : p ∈ A
      · have hqNotB : q ∉ B := fun hqB => hAB_noedge p hpA q hqB hadj
        have hqU₁ : q ∈ U₁ := by
          rcases hmem_split q hqU with h | h | h
          · exact Finset.mem_union_left _ h
          · exact (hqNotB h).elim
          · exact Finset.mem_union_right _ h
        left
        rw [mem_inducedEdgeFinset]
        refine ⟨hadj_mem, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact Finset.mem_union_left _ hpA
        · exact hqU₁
      · by_cases hqA : q ∈ A
        · have hpNotB : p ∉ B := fun hpB => hAB_noedge q hqA p hpB hadj.symm
          have hpU₁ : p ∈ U₁ := by
            rcases hmem_split p hpU with h | h | h
            · exact Finset.mem_union_left _ h
            · exact (hpNotB h).elim
            · exact Finset.mem_union_right _ h
          left
          rw [mem_inducedEdgeFinset]
          refine ⟨hadj_mem, fun z hz => ?_⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact hpU₁
          · exact Finset.mem_union_left _ hqA
        · right
          have hpU₂ : p ∈ U₂ := by
            rcases hmem_split p hpU with h | h | h
            · exact (hpA h).elim
            · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ h
          have hqU₂ : q ∈ U₂ := by
            rcases hmem_split q hqU with h | h | h
            · exact (hqA h).elim
            · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ h
          rw [mem_inducedEdgeFinset]
          refine ⟨hadj_mem, fun z hz => ?_⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
  by_cases hU₁_le : U₁.card ≤ 2 * f
  · exact dense_core_small_U1_contra G f θ hθ hU_dense hU_min hU₂_sub hdiff_sub
      hU₂_lt hU₂_gt hU₁_le hf hcov
  · push Not at hU₁_le
    set u₁ : ℕ := U₁.card - f
    set u₂ : ℕ := U₂.card - f
    have hu₁_ge1 : (1 : ℝ) ≤ (u₁ : ℝ) := by exact_mod_cast (show 1 ≤ u₁ by omega)
    have hu₂_ge1 : (1 : ℝ) ≤ (u₂ : ℝ) := by exact_mod_cast (show 1 ≤ u₂ by omega)
    have hsum_u : u₁ + u₂ ≤ U.card - f := by omega
    have hφ_sum : corePhi θ (u₁ : ℝ) + corePhi θ (u₂ : ℝ) ≤ corePhi θ ((U.card - f : ℕ) : ℝ) := by
      have h1 := corePhi_superadd hθ hu₁_ge1 hu₂_ge1
      have h2 := corePhi_mono hθ (by linarith : (1 : ℝ) ≤ (u₁ : ℝ) + (u₂ : ℝ))
        (by exact_mod_cast hsum_u : (u₁ : ℝ) + (u₂ : ℝ) ≤ ((U.card - f : ℕ) : ℝ))
      linarith
    have hedge_sum : ((inducedEdgeFinset G U).card : ℝ) ≤
        ((inducedEdgeFinset G U₁).card : ℝ) + ((inducedEdgeFinset G U₂).card : ℝ) := by
      exact_mod_cast inducedEdgeFinset_cover_le G hcov
    have he1 : ((inducedEdgeFinset G U₁).card : ℝ) ≤ 10 * (f : ℝ) * corePhi θ (u₁ : ℝ) := by
      by_contra hlt; push Not at hlt
      exact hU_min U₁ hU₁_lt ⟨hU₁_le, hlt⟩
    have he2 : ((inducedEdgeFinset G U₂).card : ℝ) ≤ 10 * (f : ℝ) * corePhi θ (u₂ : ℝ) := by
      by_contra hlt; push Not at hlt
      exact hU_min U₂ hU₂_lt ⟨hU₂_gt, hlt⟩
    have hmul : 10 * (f : ℝ) * (corePhi θ (u₁ : ℝ) + corePhi θ (u₂ : ℝ)) ≤
        10 * (f : ℝ) * corePhi θ ((U.card - f : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hφ_sum (by positivity)
    linarith only [hU_dense, hedge_sum, he1, he2, hmul]

/-- Case B of Lemma 2.5: a connected deletion `G[U] - F` with diameter `> Daux n` contradicts
minimality of `U`. -/
private lemma dense_core_caseB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n f : ℕ) (θ : ℝ)
    (hn : 5 ≤ n) (hf : 1 ≤ f)
    (hθ_eq : θ = 2 * Real.log (Real.log (n : ℝ)) / ((Daux n / 2 : ℕ) : ℝ))
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / (20 * Real.log (n : ℝ)))
    (hθl : θ * Real.log (n : ℝ) ≤ 1 / 20) (hθ_lt1 : θ < 1)
    {U : Finset V} (hv_gt_18f : 18 * f < U.card) (hv_le_n : U.card ≤ n)
    (hU_dense : 10 * (f : ℝ) * corePhi θ ((U.card - f : ℕ) : ℝ) < ((inducedEdgeFinset G U).card : ℝ))
    (hU_min : ∀ U' : Finset V, U'.card < U.card →
      ¬ (2 * f < U'.card ∧
          10 * (f : ℝ) * corePhi θ ((U'.card - f : ℕ) : ℝ) < ((inducedEdgeFinset G U').card : ℝ)))
    (F : Finset {x : V // x ∈ U}) (hF : F.card ≤ f)
    (hconn : (deleteVerts (G.induce (U : Set V)) F).Connected)
    (x₀ y₀ : {z : {x : V // x ∈ U} // z ∉ F})
    (hdist : Daux n < (deleteVerts (G.induce (U : Set V)) F).dist x₀ y₀) : False := by
  classical
  have hlogn : (1.6094 : ℝ) < Real.log (n : ℝ) := log_gt_of_five_le hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hDge : 77 ≤ Daux n := Daux_ge_of_five_le hn
  set r : ℕ := Daux n / 2
  have hr_pos : 0 < r := by omega
  have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  set v : ℕ := U.card
  set u : ℕ := v - f
  let J := G.induce (U : Set V)
  let H := deleteVerts J F
  have hconnH : H.Connected := hconn
  have hdistH : Daux n < H.dist x₀ y₀ := hdist
  have h2r_lt : 2 * r < H.dist x₀ y₀ := by omega
  have hdisj := disjoint_closedBall_of_dist hconnH h2r_lt
  have hsum_balls : (closedBall H x₀ r).card + (closedBall H y₀ r).card ≤ v := by
    have h1 : (closedBall H x₀ r).card + (closedBall H y₀ r).card ≤
        Fintype.card {z : {x : V // x ∈ U} // z ∉ F} := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    have h2 : Fintype.card {z : {x : V // x ∈ U} // z ∉ F} ≤ v := by
      have hcardJ : Fintype.card {x : V // x ∈ U} = v := Fintype.card_coe U
      rw [← hcardJ]
      exact Fintype.card_subtype_le _
    omega
  have hpick : ∃ z₀ z₁ : {z : {x : V // x ∈ U} // z ∉ F},
      2 * r < H.dist z₀ z₁ ∧ 2 * (closedBall H z₀ r).card ≤ v := by
    by_cases hle : (closedBall H x₀ r).card ≤ (closedBall H y₀ r).card
    · exact ⟨x₀, y₀, h2r_lt, by omega⟩
    · exact ⟨y₀, x₀, by rw [SimpleGraph.dist_comm]; exact h2r_lt, by omega⟩
  rcases hpick with ⟨z₀, z₁, hz_dist, hsmall_r⟩
  let nk : ℕ → ℕ := fun k => (closedBall H z₀ k).card
  have hn0 : nk 0 = 1 := closedBall_zero_card hconnH z₀
  have hnk_pos : ∀ k, 1 ≤ nk k := fun k => closedBall_card_pos H z₀ k
  have hv_posR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  let ψ : ℕ → ℝ := fun k => Real.log ((v : ℝ) / (nk k : ℝ))
  have hψ0_eq : ψ 0 = Real.log (v : ℝ) := by simp [ψ, hn0]
  have hψ0_nonneg : 0 ≤ ψ 0 := by
    rw [hψ0_eq]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ v by omega))
  have hψ0_le : ψ 0 ≤ Real.log (n : ℝ) := by
    rw [hψ0_eq]
    exact Real.log_le_log hv_posR (by exact_mod_cast hv_le_n)
  have hψr_ge : Real.log 2 ≤ ψ r := by
    refine Real.log_le_log (by norm_num) ?_
    have hnr_pos : (0 : ℝ) < (nk r : ℝ) := by exact_mod_cast hnk_pos r
    rw [le_div_iff₀ hnr_pos]
    exact_mod_cast hsmall_r
  have hbound_decay : Real.exp (-((r : ℝ) * θ)) * ψ 0 ≤ ψ r := by
    have hrθ : (r : ℝ) * θ = 2 * Real.log (Real.log (n : ℝ)) := by
      rw [hθ_eq]
      field_simp [hrR_pos.ne']
    have hexp_eq : Real.exp (-((r : ℝ) * θ)) = (Real.log (n : ℝ) ^ 2)⁻¹ := by
      rw [hrθ, Real.exp_neg, show (2 : ℝ) * Real.log (Real.log (n : ℝ)) =
          ((2 : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)) by norm_num,
        Real.exp_nat_mul, Real.exp_log hlogn_pos]
    have h1 : (Real.log (n : ℝ) ^ 2)⁻¹ * ψ 0 ≤ (Real.log (n : ℝ) ^ 2)⁻¹ * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hψ0_le (by positivity)
    have h2 : (Real.log (n : ℝ) ^ 2)⁻¹ * Real.log (n : ℝ) = 1 / Real.log (n : ℝ) := by
      field_simp [hlogn_pos.ne']
    have h3 : 1 / Real.log (n : ℝ) < Real.log 2 := by
      have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      rw [div_lt_iff₀ hlogn_pos]
      nlinarith
    rw [hexp_eq]
    linarith
  obtain ⟨j, hjr, hdrop_ψ⟩ :=
    exists_log_drop_le_of_decay hr_pos hθ_lt1 hψ0_nonneg hbound_decay
  let B_H := closedBall H z₀ j
  let L_H := closedBall H z₀ (j + 1) \ B_H
  have hBsub : B_H ⊆ closedBall H z₀ (j + 1) := closedBall_mono H z₀ (Nat.le_succ j)
  set a : ℕ := B_H.card
  set d : ℕ := L_H.card
  have ha_pos : 1 ≤ a := closedBall_card_pos H z₀ j
  have ha_posR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have had_eq : a + d = nk (j + 1) := by
    have h := Finset.card_sdiff_add_card_eq_card hBsub
    dsimp only [a, d, nk, B_H, L_H] at *
    omega
  have had_posR : (0 : ℝ) < (nk (j + 1) : ℝ) := by exact_mod_cast hnk_pos (j + 1)
  have ha_le_ad : (a : ℝ) ≤ (nk (j + 1) : ℝ) := by exact_mod_cast (show a ≤ nk (j + 1) by omega)
  have hdiff_eq : ψ j - ψ (j + 1) = Real.log ((nk (j + 1) : ℝ) / (a : ℝ)) := by
    dsimp only [ψ, a, nk, B_H]
    rw [Real.log_div hv_posR.ne' ha_posR.ne', Real.log_div hv_posR.ne' had_posR.ne',
      Real.log_div had_posR.ne' ha_posR.ne']
    ring
  have hdiff_nonneg : 0 ≤ ψ j - ψ (j + 1) := by
    rw [hdiff_eq]
    exact Real.log_nonneg ((one_le_div ha_posR).mpr ha_le_ad)
  have hψj_le : ψ j ≤ Real.log (n : ℝ) := by
    have h1 : ψ j ≤ ψ 0 := by
      dsimp only [ψ]
      refine Real.log_le_log (div_pos hv_posR ha_posR) ?_
      rw [hn0, Nat.cast_one, div_one]
      exact div_le_self hv_posR.le (by exact_mod_cast ha_pos)
    exact le_trans h1 hψ0_le
  have hdiff_half : ψ j - ψ (j + 1) ≤ 1 / 2 := by
    have : θ * ψ j ≤ θ * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hψj_le hθ_pos.le
    linarith
  have hd_bound : (d : ℝ) ≤ 2 * θ * (a : ℝ) * Real.log ((v : ℝ) / (a : ℝ)) := by
    have hexp := exp_sub_one_le_two_mul hdiff_nonneg hdiff_half
    rw [hdiff_eq, Real.exp_log (div_pos had_posR ha_posR)] at hexp
    have hratio : (nk (j + 1) : ℝ) / (a : ℝ) - 1 ≤ 2 * θ * ψ j := by linarith [hdiff_eq]
    have hmul := mul_le_mul_of_nonneg_right hratio ha_posR.le
    have hd_cast : (d : ℝ) = (nk (j + 1) : ℝ) - (a : ℝ) := by
      have : (a : ℝ) + (d : ℝ) = (nk (j + 1) : ℝ) := by exact_mod_cast had_eq
      linarith
    have hlhs : ((nk (j + 1) : ℝ) / (a : ℝ) - 1) * (a : ℝ) = (d : ℝ) := by
      rw [hd_cast]; field_simp [ha_posR.ne']
    have hψj_eq : ψ j = Real.log ((v : ℝ) / (a : ℝ)) := rfl
    rw [hψj_eq] at hmul
    linarith
  have hinj_H : Function.Injective (fun z : {x : {y : V // y ∈ U} // x ∉ F} => z.1.1) :=
    fun _ _ h => Subtype.ext (Subtype.ext h)
  let B_V : Finset V := B_H.image (fun z => z.1.1)
  let L_V : Finset V := L_H.image (fun z => z.1.1)
  let F_V : Finset V := F.image Subtype.val
  have hBV_card : B_V.card = a := Finset.card_image_of_injective B_H hinj_H
  have hLV_card : L_V.card = d := Finset.card_image_of_injective L_H hinj_H
  have hFV_card : F_V.card = F.card := Finset.card_image_of_injective F Subtype.val_injective
  have hBV_sub : B_V ⊆ U := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩; exact z.1.2
  have hLV_sub : L_V ⊆ U := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩; exact z.1.2
  have hFV_sub : F_V ⊆ U := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩; exact z.2
  have hBL_disj : Disjoint B_V L_V := by
    rw [Finset.disjoint_left]
    intro x hxB hxL
    rcases Finset.mem_image.mp hxB with ⟨z, hzB, rfl⟩
    rcases Finset.mem_image.mp hxL with ⟨w, hwL, hwz⟩
    exact (Finset.mem_sdiff.mp (hinj_H hwz ▸ hwL)).2 hzB
  have hBF_disj : Disjoint B_V F_V := by
    rw [Finset.disjoint_left]
    intro x hxB hxF
    rcases Finset.mem_image.mp hxB with ⟨z, _, rfl⟩
    rcases Finset.mem_image.mp hxF with ⟨w, hwF, hwz⟩
    exact z.2 (Subtype.ext hwz ▸ hwF)
  have hLF_disj : Disjoint L_V F_V := by
    rw [Finset.disjoint_left]
    intro x hxL hxF
    rcases Finset.mem_image.mp hxL with ⟨z, _, rfl⟩
    rcases Finset.mem_image.mp hxF with ⟨w, hwF, hwz⟩
    exact z.2 (Subtype.ext hwz ▸ hwF)
  let U₁ : Finset V := B_V ∪ L_V ∪ F_V
  let U₂ : Finset V := U \ B_V
  have hU₁_sub : U₁ ⊆ U := Finset.union_subset (Finset.union_subset hBV_sub hLV_sub) hFV_sub
  have hU₂_sub : U₂ ⊆ U := Finset.sdiff_subset
  have hU₁_card : U₁.card = a + d + F.card := by
    dsimp only [U₁]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBF_disj, hLF_disj⟩),
      Finset.card_union_of_disjoint hBL_disj, hBV_card, hLV_card, hFV_card]
  have hU₂_card : U₂.card + a = v := by
    rw [← hBV_card]
    exact Finset.card_sdiff_add_card_eq_card hBV_sub
  have ha_le_half : 2 * a ≤ v := by
    have hle_r : a ≤ (closedBall H z₀ r).card :=
      Finset.card_le_card (closedBall_mono H z₀ (Nat.le_of_lt hjr))
    omega
  have hz1_not_U₁ : z₁.1.1 ∉ U₁ := by
    intro hmem
    have hz1_not_B1 : z₁ ∉ closedBall H z₀ (j + 1) := by rw [mem_closedBall]; omega
    rcases Finset.mem_union.mp hmem with hBL | hFmem
    · rcases Finset.mem_union.mp hBL with hBmem | hLmem
      · rcases Finset.mem_image.mp hBmem with ⟨w, hwB, hwz⟩
        exact hz1_not_B1 (hinj_H hwz ▸ hBsub hwB)
      · rcases Finset.mem_image.mp hLmem with ⟨w, hwL, hwz⟩
        exact hz1_not_B1 (hinj_H hwz ▸ (Finset.mem_sdiff.mp hwL).1)
    · rcases Finset.mem_image.mp hFmem with ⟨w, hwF, hwz⟩
      exact z₁.2 (Subtype.ext hwz ▸ hwF)
  have hU₁_lt : U₁.card < v :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hU₁_sub, fun hEq =>
      hz1_not_U₁ ((Finset.ext_iff.mp hEq z₁.1.1).mpr z₁.1.2)⟩)
  have hU₂_lt : U₂.card < v := by omega
  have hU₂_gt : 2 * f < U₂.card := by omega
  have hdiff_sub : U \ U₂ ⊆ U₁ := by
    intro x hx
    have hxB : x ∈ B_V := by
      rcases Finset.mem_sdiff.mp hx with ⟨hxU, hxNotU₂⟩
      by_contra hxNotB
      exact hxNotU₂ (Finset.mem_sdiff.mpr ⟨hxU, hxNotB⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hxB)
  have hcov : ∀ e ∈ inducedEdgeFinset G U,
      e ∈ inducedEdgeFinset G U₁ ∨ e ∈ inducedEdgeFinset G U₂ := by
    intro e he
    induction e using Sym2.ind with
    | _ p q =>
      rcases mem_inducedEdgeFinset.mp he with ⟨hadj_mem, hU_pq⟩
      have hadj : G.Adj p q := hadj_mem
      have hpU : p ∈ U := hU_pq p (Sym2.mem_mk_left p q)
      have hqU : q ∈ U := hU_pq q (Sym2.mem_mk_right p q)
      have hstep_adj : ∀ {x y : V}, x ∈ B_V → y ∈ U → G.Adj x y → y ∈ U₁ := by
        intro x y hxB hyU hxy
        by_cases hyF : y ∈ F_V
        · exact Finset.mem_union_right _ hyF
        · rcases Finset.mem_image.mp hxB with ⟨zx, hzxB, rfl⟩
          have hyNotF : (⟨y, hyU⟩ : {w : V // w ∈ U}) ∉ F := fun h =>
            hyF (Finset.mem_image_of_mem Subtype.val h)
          let zy : {w : {t : V // t ∈ U} // w ∉ F} := ⟨⟨y, hyU⟩, hyNotF⟩
          have hadjH : H.Adj zx zy := hxy
          have htri : H.dist z₀ zy ≤ H.dist z₀ zx + 1 := by
            have ht := hconnH.dist_triangle (u := z₀) (v := zx) (w := zy)
            have had1 : H.dist zx zy = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadjH
            omega
          have hzy1 : zy ∈ closedBall H z₀ (j + 1) :=
            mem_closedBall.mpr (by have := mem_closedBall.mp hzxB; omega)
          by_cases hzyB : zy ∈ B_H
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨zy, hzyB, rfl⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨zy, Finset.mem_sdiff.mpr ⟨hzy1, hzyB⟩, rfl⟩))
      by_cases hpB : p ∈ B_V
      · left
        rw [mem_inducedEdgeFinset]
        refine ⟨hadj_mem, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hpB)
        · exact hstep_adj hpB hqU hadj
      · by_cases hqB : q ∈ B_V
        · left
          rw [mem_inducedEdgeFinset]
          refine ⟨hadj_mem, fun z hz => ?_⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact hstep_adj hqB hpU hadj.symm
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hqB)
        · right
          rw [mem_inducedEdgeFinset]
          refine ⟨hadj_mem, fun z hz => ?_⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨hpU, hpB⟩
          · exact Finset.mem_sdiff.mpr ⟨hqU, hqB⟩
  by_cases hU₁_le : U₁.card ≤ 2 * f
  · exact dense_core_small_U1_contra G f θ hθ_pos hU_dense hU_min hU₂_sub hdiff_sub
      hU₂_lt hU₂_gt hU₁_le hf hcov
  · push Not at hU₁_le
    set u₁ : ℕ := U₁.card - f
    set u₂ : ℕ := U₂.card - f
    have hu₁_ge1 : (1 : ℝ) ≤ (u₁ : ℝ) := by exact_mod_cast (show 1 ≤ u₁ by omega)
    have hu₁_le_ad : (u₁ : ℝ) ≤ (a : ℝ) + (d : ℝ) := by
      have : u₁ ≤ a + d := by omega
      exact_mod_cast this
    have had_le_n : a + d ≤ n := by
      have h1 : (B_V ∪ L_V).card = a + d := by
        rw [Finset.card_union_of_disjoint hBL_disj, hBV_card, hLV_card]
      have h2 : (B_V ∪ L_V).card ≤ U.card :=
        Finset.card_le_card (Finset.union_subset hBV_sub hLV_sub)
      omega
    have hu₂_eq : u₂ = u - a := by omega
    have hu₂_pos : 1 ≤ u₂ := by omega
    have hu₂_cast : (u₂ : ℝ) = (u : ℝ) - (a : ℝ) := by
      rw [hu₂_eq, Nat.cast_sub (by omega)]
    have hφ_u1_diff : corePhi θ (u₁ : ℝ) - corePhi θ (a : ℝ) ≤
        (d : ℝ) * (1 + 8 * θ * (Real.log (n : ℝ) + 1)) := by
      have hmono : corePhi θ (u₁ : ℝ) ≤ corePhi θ ((a : ℝ) + (d : ℝ)) :=
        corePhi_mono hθ_pos hu₁_ge1 hu₁_le_ad
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hmvt := mul_log_sub_le ha_posR hd_nn
      have hlog_ad : Real.log ((a : ℝ) + (d : ℝ)) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by linarith) (by exact_mod_cast had_le_n)
      have hstep : corePhi θ ((a : ℝ) + (d : ℝ)) - corePhi θ (a : ℝ) ≤
          (d : ℝ) * (1 + 8 * θ * (Real.log (n : ℝ) + 1)) := by
        unfold corePhi
        have h1 : 8 * θ * (((a : ℝ) + (d : ℝ)) * Real.log ((a : ℝ) + (d : ℝ)) -
            (a : ℝ) * Real.log (a : ℝ)) ≤
            8 * θ * ((d : ℝ) * (Real.log ((a : ℝ) + (d : ℝ)) + 1)) :=
          mul_le_mul_of_nonneg_left hmvt (by positivity)
        have h2 : 8 * θ * ((d : ℝ) * (Real.log ((a : ℝ) + (d : ℝ)) + 1)) ≤
            8 * θ * ((d : ℝ) * (Real.log (n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by linarith only [hlog_ad]) hd_nn) (by positivity)
        have hident :
            corePhi θ ((a : ℝ) + (d : ℝ)) - corePhi θ (a : ℝ) =
              (d : ℝ) + 8 * θ * (((a : ℝ) + (d : ℝ)) * Real.log ((a : ℝ) + (d : ℝ)) -
                (a : ℝ) * Real.log (a : ℝ)) := by
          unfold corePhi; ring
        have hident2 :
            (d : ℝ) + 8 * θ * ((d : ℝ) * (Real.log (n : ℝ) + 1)) =
              (d : ℝ) * (1 + 8 * θ * (Real.log (n : ℝ) + 1)) := by ring
        linarith only [h1, h2, hident, hident2]
      linarith only [hmono, hstep]
    have hφ_split : corePhi θ (a : ℝ) + corePhi θ (u₂ : ℝ) - corePhi θ (u : ℝ) ≤
        -8 * θ * (a : ℝ) * Real.log ((u : ℝ) / (a : ℝ)) := by
      have hu_posR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
      have hu2_posR : (0 : ℝ) < (u₂ : ℝ) := by exact_mod_cast hu₂_pos
      have hlog_ua : Real.log ((u : ℝ) / (a : ℝ)) = Real.log (u : ℝ) - Real.log (a : ℝ) :=
        Real.log_div hu_posR.ne' ha_posR.ne'
      have hlog_uu2 : Real.log ((u : ℝ) / (u₂ : ℝ)) = Real.log (u : ℝ) - Real.log (u₂ : ℝ) :=
        Real.log_div hu_posR.ne' hu2_posR.ne'
      have hlog_uu2_nn : 0 ≤ Real.log ((u : ℝ) / (u₂ : ℝ)) :=
        Real.log_nonneg ((one_le_div hu2_posR).mpr (by linarith only [hu₂_cast, ha_posR]))
      have hterm_nn : 0 ≤ 8 * θ * (u₂ : ℝ) * (Real.log (u : ℝ) - Real.log (u₂ : ℝ)) := by
        rw [← hlog_uu2]; positivity
      have hident :
          corePhi θ (a : ℝ) + corePhi θ (u₂ : ℝ) - corePhi θ (u : ℝ) +
            8 * θ * (u₂ : ℝ) * (Real.log (u : ℝ) - Real.log (u₂ : ℝ)) =
          -8 * θ * (a : ℝ) * (Real.log (u : ℝ) - Real.log (a : ℝ)) := by
        unfold corePhi
        rw [hu₂_cast]
        ring
      rw [hlog_ua]
      linarith only [hident, hterm_nn]
    have hlog_ua_ge : (0.9 : ℝ) * Real.log ((v : ℝ) / (a : ℝ)) ≤
        Real.log ((u : ℝ) / (a : ℝ)) := by
      have hu_posR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
      have hvu_lt : (v : ℝ) / (u : ℝ) < 18 / 17 := by
        rw [div_lt_div_iff₀ hu_posR (by norm_num)]
        have hnat : v * 17 < 18 * u := by omega
        exact_mod_cast hnat
      have hlog_vu_lt : Real.log ((v : ℝ) / (u : ℝ)) < Real.log (18 / 17 : ℝ) :=
        Real.log_lt_log (div_pos hv_posR hu_posR) hvu_lt
      have hlog_1817 : Real.log (18 / 17 : ℝ) ≤ 1 / 17 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 18 / 17 by norm_num)
        linarith
      have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hlog_va_ge : Real.log 2 ≤ Real.log ((v : ℝ) / (a : ℝ)) := by
        refine Real.log_le_log (by norm_num) ?_
        rw [le_div_iff₀ ha_posR]
        exact_mod_cast ha_le_half
      have hlog_vu_small : Real.log ((v : ℝ) / (u : ℝ)) <
          (0.1 : ℝ) * Real.log ((v : ℝ) / (a : ℝ)) := by linarith
      have hlog_eq : Real.log ((u : ℝ) / (a : ℝ)) =
          Real.log ((v : ℝ) / (a : ℝ)) - Real.log ((v : ℝ) / (u : ℝ)) := by
        rw [Real.log_div hu_posR.ne' ha_posR.ne', Real.log_div hv_posR.ne' ha_posR.ne',
          Real.log_div hv_posR.ne' hu_posR.ne']
        ring
      linarith
    have hfactor_lt : 1 + 8 * θ * (Real.log (n : ℝ) + 1) < 1.8 := by
      have hθ_small : θ < 1 / 30 := by
        have h1 : (1 : ℝ) / (20 * Real.log (n : ℝ)) < 1 / 30 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      linarith
    have hlog_va_pos : 0 < Real.log ((v : ℝ) / (a : ℝ)) := by
      have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hge : Real.log 2 ≤ Real.log ((v : ℝ) / (a : ℝ)) := by
        refine Real.log_le_log (by norm_num) ?_
        rw [le_div_iff₀ ha_posR]
        exact_mod_cast ha_le_half
      linarith
    have hprod_pos : 0 < θ * (a : ℝ) * Real.log ((v : ℝ) / (a : ℝ)) := by positivity
    have hφ_u1_le : corePhi θ (u₁ : ℝ) - corePhi θ (a : ℝ) ≤
        (3.6 : ℝ) * (θ * (a : ℝ) * Real.log ((v : ℝ) / (a : ℝ))) := by
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have h1 : (d : ℝ) * (1 + 8 * θ * (Real.log (n : ℝ) + 1)) ≤ (d : ℝ) * 1.8 :=
        mul_le_mul_of_nonneg_left hfactor_lt.le hd_nn
      have h2 : (d : ℝ) * 1.8 ≤ (2 * θ * (a : ℝ) * Real.log ((v : ℝ) / (a : ℝ))) * 1.8 :=
        mul_le_mul_of_nonneg_right hd_bound (by norm_num)
      linarith
    have hφ_total_lt : corePhi θ (u₁ : ℝ) + corePhi θ (u₂ : ℝ) < corePhi θ (u : ℝ) := by
      have h1 : (7.2 : ℝ) * (θ * (a : ℝ) * Real.log ((v : ℝ) / (a : ℝ))) ≤
          8 * θ * (a : ℝ) * Real.log ((u : ℝ) / (a : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hlog_ua_ge (by positivity : 0 ≤ 8 * θ * (a : ℝ))
        linarith only [hmul]
      linarith only [hφ_u1_le, hφ_split, h1, hprod_pos]
    have hedge_sum : ((inducedEdgeFinset G U).card : ℝ) ≤
        ((inducedEdgeFinset G U₁).card : ℝ) + ((inducedEdgeFinset G U₂).card : ℝ) := by
      exact_mod_cast inducedEdgeFinset_cover_le G hcov
    have he1 : ((inducedEdgeFinset G U₁).card : ℝ) ≤ 10 * (f : ℝ) * corePhi θ (u₁ : ℝ) := by
      by_contra hlt; push Not at hlt
      exact hU_min U₁ hU₁_lt ⟨hU₁_le, hlt⟩
    have he2 : ((inducedEdgeFinset G U₂).card : ℝ) ≤ 10 * (f : ℝ) * corePhi θ (u₂ : ℝ) := by
      by_contra hlt; push Not at hlt
      exact hU_min U₂ hU₂_lt ⟨hU₂_gt, hlt⟩
    have hmul : 10 * (f : ℝ) * (corePhi θ (u₁ : ℝ) + corePhi θ (u₂ : ℝ)) <
        10 * (f : ℝ) * corePhi θ (u : ℝ) :=
      mul_lt_mul_of_pos_left hφ_total_lt (by positivity : (0 : ℝ) < 10 * (f : ℝ))
    have hU_dense' : 10 * (f : ℝ) * corePhi θ (u : ℝ) < ((inducedEdgeFinset G U).card : ℝ) :=
      hU_dense
    linarith only [hU_dense', hedge_sum, he1, he2, hmul]

/-- **Lemma 2.5 (Dense robust-diameter core):**
For `n ≥ 5`, `f ≥ 1`, and a finite graph `G` with `|V| ≤ n` and `e(G) > 20 f |V|`, there exists
`U ⊆ V` such that `J := G.induce (U : Set V)` satisfies `|U| > 18 f`, `deg_J(v) > f` for every
`v ∈ U`, and `IsRobust J (Daux n) f`. -/
theorem exists_dense_robust_core {V : Type*} [Fintype V] [DecidableEq V]
    (n f : ℕ) (G : SimpleGraph V)
    (hn : 5 ≤ n) (hf : 1 ≤ f) (hcard : Fintype.card V ≤ n)
    (hedges : 20 * f * Fintype.card V < Nat.card G.edgeSet) :
    ∃ U : Finset V,
      18 * f < U.card ∧
      (∀ v : {x : V // x ∈ U}, f < Nat.card ((G.induce (U : Set V)).neighborSet v)) ∧
      IsRobust (G.induce (U : Set V)) (Daux n) f := by
  classical
  have hlogn : (1.6094 : ℝ) < Real.log (n : ℝ) := log_gt_of_five_le hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlam : (0.4758 : ℝ) < Real.log (Real.log (n : ℝ)) := log_log_gt_of_five_le hn
  have hlam_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hDge : 77 ≤ Daux n := Daux_ge_of_five_le hn
  have hDceil : 100 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (Daux n : ℝ) :=
    Nat.le_ceil _
  set r : ℕ := Daux n / 2
  have hr_pos : 0 < r := by omega
  have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hr_ge : 40 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (r : ℝ) := by
    have hnat : Daux n ≤ 2 * r + 1 := by omega
    have hR : (Daux n : ℝ) ≤ 2 * (r : ℝ) + 1 := by exact_mod_cast hnat
    nlinarith
  set θ : ℝ := 2 * Real.log (Real.log (n : ℝ)) / (r : ℝ)
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ 1 / (20 * Real.log (n : ℝ)) := by
    dsimp only [θ]
    rw [div_le_div_iff₀ hrR_pos (by positivity)]
    nlinarith
  have hθl : θ * Real.log (n : ℝ) ≤ 1 / 20 := by
    have hmul := mul_le_mul_of_nonneg_left hθ_le hlogn_pos.le
    have hrhs : Real.log (n : ℝ) * (1 / (20 * Real.log (n : ℝ))) = 1 / 20 := by
      field_simp [hlogn_pos.ne']
    linarith
  have hθ_lt1 : θ < 1 := by nlinarith
  let inFam : Finset V → Prop := fun S =>
    2 * f < S.card ∧
    10 * (f : ℝ) * corePhi θ ((S.card - f : ℕ) : ℝ) < ((inducedEdgeFinset G S).card : ℝ)
  have huniv_in : inFam Finset.univ := by
    have he_univ : (inducedEdgeFinset G Finset.univ).card = Nat.card G.edgeSet :=
      inducedEdgeFinset_univ_card G
    have h2e : 2 * (inducedEdgeFinset G Finset.univ).card ≤
        Fintype.card V * (Fintype.card V - 1) := by
      simpa [Finset.card_univ] using two_mul_inducedEdgeFinset_card_le G Finset.univ
    have hV_gt : 40 * f < Fintype.card V := by
      have h40 : 40 * f * Fintype.card V = 2 * (20 * f * Fintype.card V) := by ring
      have hsub : Fintype.card V * (Fintype.card V - 1) ≤ Fintype.card V * Fintype.card V :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h1 : 40 * f * Fintype.card V < Fintype.card V * Fintype.card V := by omega
      by_contra hle
      push Not at hle
      have : Fintype.card V * Fintype.card V ≤ 40 * f * Fintype.card V :=
        Nat.mul_le_mul_right _ hle
      omega
    refine ⟨by simpa [Finset.card_univ] using (by omega : 2 * f < Fintype.card V), ?_⟩
    set u0 : ℕ := Fintype.card V - f
    have hu0_pos : 1 ≤ u0 := by omega
    have hu0_le : u0 ≤ n := by omega
    have hu0_posR : (0 : ℝ) < (u0 : ℝ) := by exact_mod_cast hu0_pos
    have hlog_u0 : Real.log (u0 : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hu0_posR (by exact_mod_cast hu0_le)
    have hφ_le : corePhi θ (u0 : ℝ) < 2 * (Fintype.card V : ℝ) := by
      unfold corePhi
      have h1 : 8 * θ * (u0 : ℝ) * Real.log (u0 : ℝ) ≤ 8 * θ * (u0 : ℝ) * Real.log (n : ℝ) := by
        have hnn : 0 ≤ 8 * θ * (u0 : ℝ) := by positivity
        nlinarith
      have h2 : 8 * θ * (u0 : ℝ) * Real.log (n : ℝ) ≤ (2 / 5 : ℝ) * (u0 : ℝ) := by nlinarith
      have hu0_leV : (u0 : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast (show u0 ≤ Fintype.card V by omega)
      nlinarith
    have hedgesR : (20 : ℝ) * (f : ℝ) * (Fintype.card V : ℝ) <
        ((inducedEdgeFinset G Finset.univ).card : ℝ) := by
      rw [he_univ]
      exact_mod_cast hedges
    have hfR : (0 : ℝ) < (f : ℝ) := by exact_mod_cast hf
    have hcard_univ : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
    rw [hcard_univ]
    nlinarith
  let fam : Finset (Finset V) := Finset.univ.filter inFam
  have hfam_ne : fam.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv_in⟩⟩
  obtain ⟨U, hU_mem_fam, hU_min⟩ := Finset.exists_min_image fam Finset.card hfam_ne
  have hU_in : inFam U := (Finset.mem_filter.mp hU_mem_fam).2
  have hU_not_lt : ∀ U' : Finset V, U'.card < U.card →
      ¬ (2 * f < U'.card ∧
          10 * (f : ℝ) * corePhi θ ((U'.card - f : ℕ) : ℝ) < ((inducedEdgeFinset G U').card : ℝ)) := by
    intro U' hlt hU'
    have hle := hU_min U' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU'⟩)
    omega
  set v : ℕ := U.card
  set u : ℕ := v - f
  have hv_gt_2f : 2 * f < v := hU_in.1
  have hu_pos : 1 ≤ u := by omega
  have hv_le_n : v ≤ n := le_trans (Finset.card_le_univ U) hcard
  have hu_cast : (u : ℝ) = (v : ℝ) - (f : ℝ) := Nat.cast_sub (by omega)
  have hφ_ge_u : (u : ℝ) ≤ corePhi θ (u : ℝ) := by
    unfold corePhi
    have hlog : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg (by exact_mod_cast hu_pos)
    have hnn : 0 ≤ 8 * θ * (u : ℝ) * Real.log (u : ℝ) := by positivity
    linarith
  have hv_gt_18f : 18 * f < v := by
    by_contra hle
    push Not at hle
    have h2e := two_mul_inducedEdgeFinset_card_le G U
    have he_lt : ((inducedEdgeFinset G U).card : ℝ) < (v : ℝ) ^ 2 / 2 := by
      have h1 : (2 : ℝ) * ((inducedEdgeFinset G U).card : ℝ) ≤ (v : ℝ) * ((v : ℝ) - 1) := by
        have hv1 : 1 ≤ v := by omega
        have hcast : ((2 * (inducedEdgeFinset G U).card : ℕ) : ℝ) ≤
            ((v * (v - 1) : ℕ) : ℝ) := by exact_mod_cast h2e
        push_cast [Nat.cast_sub hv1] at hcast
        linarith
      have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
      nlinarith
    have hU_dense : 10 * (f : ℝ) * corePhi θ (u : ℝ) < ((inducedEdgeFinset G U).card : ℝ) :=
      hU_in.2
    have hge : 10 * (f : ℝ) * ((v : ℝ) - (f : ℝ)) < ((inducedEdgeFinset G U).card : ℝ) := by
      have h1 : 10 * (f : ℝ) * ((v : ℝ) - (f : ℝ)) ≤ 10 * (f : ℝ) * corePhi θ (u : ℝ) := by
        rw [← hu_cast]
        exact mul_le_mul_of_nonneg_left hφ_ge_u (by positivity)
      linarith only [h1, hU_dense]
    have hvR_gt : 2 * (f : ℝ) < (v : ℝ) := by exact_mod_cast hv_gt_2f
    have hvR_le : (v : ℝ) ≤ 18 * (f : ℝ) := by exact_mod_cast hle
    have hfR : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
    have hprod_nonpos : ((v : ℝ) - 2 * (f : ℝ)) * ((v : ℝ) - 18 * (f : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hvR_gt]) (by linarith only [hvR_le])
    have hquad_pos : 0 < (v : ℝ) ^ 2 - 20 * (f : ℝ) * (v : ℝ) + 20 * (f : ℝ) ^ 2 := by
      linarith only [he_lt, hge]
    have hf_sq : (0 : ℝ) < (f : ℝ) ^ 2 := by positivity
    linarith only [hprod_nonpos, hquad_pos, hf_sq]
  let J := G.induce (U : Set V)
  have hJ_rob : IsRobust J (Daux n) f := by
    by_contra hnot
    rcases not_isRobust_cases hnot with ⟨F, hF, h2comp⟩ | ⟨F, hF, hconn, x₀, y₀, hdist⟩
    · exact dense_core_caseA G f θ hf hθ_pos hv_gt_18f hU_in.2 hU_not_lt F hF h2comp
    · exact dense_core_caseB G n f θ hn hf rfl hθ_pos hθ_le hθl hθ_lt1
        hv_gt_18f hv_le_n hU_in.2 hU_not_lt F hF hconn x₀ y₀ hdist
  have hdeg : ∀ x : {y : V // y ∈ U}, f < Nat.card (J.neighborSet x) := by
    intro x
    have hcard_J : f + 2 ≤ Fintype.card {y : V // y ∈ U} := by
      rw [Fintype.card_coe]; omega
    exact hJ_rob.degree_gt hcard_J x
  exact ⟨U, hv_gt_18f, hdeg, hJ_rob⟩

/-- Corollary of Lemma 2.5 phrased with `G.edgeFinset.card` and `neighborFinset` when
`[DecidableRel G.Adj]` is available. -/
theorem exists_dense_robust_core_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (n f : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 5 ≤ n) (hf : 1 ≤ f) (hcard : Fintype.card V ≤ n)
    (hedges : 20 * f * Fintype.card V < G.edgeFinset.card) :
    ∃ U : Finset V,
      18 * f < U.card ∧
      (∀ v : {x : V // x ∈ U}, f < ((G.induce (U : Set V)).neighborFinset v).card) ∧
      IsRobust (G.induce (U : Set V)) (Daux n) f := by
  have hedges' : 20 * f * Fintype.card V < Nat.card G.edgeSet := by
    rw [← card_edgeFinset_eq_natCard_edgeSet G]
    exact hedges
  obtain ⟨U, hUcard, hdeg, hrob⟩ := exists_dense_robust_core n f G hn hf hcard hedges'
  refine ⟨U, hUcard, fun v => ?_, hrob⟩
  have h := hdeg v
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree] at h
  exact h

end DenseCore

end SubSqrtToughness
