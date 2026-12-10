import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Metric
import SubSqrtToughness.Defs

/-!
# Robust-Diameter and Plain-Diameter Graph Decompositions

Finite diameter-decomposition theorems and toughness consequences for `SubSqrtToughness`:

1. **Halving robust-diameter decomposition (`exists_robust_decomp_halving`):**
   Every finite graph `K` on at most `n ≥ 2` vertices with nonempty `K - Z₀` admits `Z ⊇ Z₀`
   whose surviving components are `(D, f)`-robust (for `D ≥ 8 ln n`), with
   `|Z| ≤ |Z₀| + f (M - 1) + (6 / ln 2) |V| (ln n)² / D`.
2. **Potential robust-diameter decomposition (`exists_robust_decomp_potential`):**
   For `n ≥ 5` and `D ≥ 30 ln n ln ln n`, the potential `Φ = ∑ |C| ln |C|` sharpens the layer
   cost to `12 ln n ln ln n / D · |V|`.
3. **1-shot plain-diameter ball-carving (`exists_plain_diam_decomp`):**
   For `n ≥ 2` and `D ≥ 8 ln n`, every surviving component has diameter at most `D`
   (`IsRobust _ D 0`) with total deletions `|Z| ≤ |Z₀| + 6 ln n / D · |V|`.
4. **Toughness consequences (`robust_decomp_tough_bounds`):**
   Translates a decomposition bound `|Z| ≤ |Z₀| + f (M - 1) + C_layer` under `IsTough K T`
   (`f < T`) into explicit upper bounds on both `M` and `|Z|`, covering `M = 1` and `M ≥ 2`.
-/

namespace SubSqrtToughness

open SimpleGraph Finset

/-! ## 1. Elementary Real and Logarithm Bounds -/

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

private lemma log_gt_three_halves_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    (3 / 2 : ℝ) < Real.log (n : ℝ) := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hpow : Real.exp (3 : ℝ) < (25 : ℝ) := by
    have h3 : Real.exp (3 : ℝ) = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h3]
    have hcub : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he he_pos.le (by decide)
    linarith [show (2.7182818286 : ℝ) ^ 3 < 25 by norm_num]
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : (25 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hlt : Real.exp (3 : ℝ) < (n : ℝ) ^ 2 := lt_of_lt_of_le hpow hsq
  have hlog := Real.log_lt_log (Real.exp_pos 3) hlt
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma inv_log_lt_log_two_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    1 / Real.log (n : ℝ) < Real.log 2 := by
  have h1 : (3 / 2 : ℝ) < Real.log (n : ℝ) := log_gt_three_halves_of_five_le hn
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hpos : 0 < Real.log (n : ℝ) := by linarith
  rw [div_lt_iff₀ hpos]
  nlinarith

private lemma third_le_log_log_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    (1 / 3 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
  have hlogn : (3 / 2 : ℝ) < Real.log (n : ℝ) := log_gt_three_halves_of_five_le hn
  have hneg : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
  have hexp_pos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
  have hmul : (2 / 3 : ℝ) * Real.exp (1 / 3 : ℝ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hneg hexp_pos.le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have hexp_le : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by linarith
  have hle : Real.exp (1 / 3 : ℝ) ≤ Real.log (n : ℝ) := le_trans hexp_le hlogn.le
  have h := Real.log_le_log hexp_pos hle
  rwa [Real.log_exp] at h

private lemma six_le_of_eight_log {n D : ℕ} (hn : 2 ≤ n)
    (hD : 8 * Real.log (n : ℝ) ≤ (D : ℝ)) : 6 ≤ D := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
  have hgt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h5 : (5 : ℝ) < (D : ℝ) := by linarith
  have h5nat : 5 < D := by exact_mod_cast h5
  omega

private lemma fifteen_le_of_thirty_log_log {n D : ℕ} (hn : 5 ≤ n)
    (hD : 30 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (D : ℝ)) : 15 ≤ D := by
  have h1 : (3 / 2 : ℝ) < Real.log (n : ℝ) := log_gt_three_halves_of_five_le hn
  have h2 : (1 / 3 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := third_le_log_log_of_five_le hn
  have h15 : (15 : ℝ) < (D : ℝ) := by nlinarith
  have h15nat : 15 < D := by exact_mod_cast h15
  omega

private lemma third_le_half_div {D : ℕ} (hD : 2 ≤ D) : (D : ℝ) / 3 ≤ ((D / 2 : ℕ) : ℝ) := by
  have h : D ≤ 3 * (D / 2) := by omega
  have hR : (D : ℝ) ≤ 3 * ((D / 2 : ℕ) : ℝ) := by exact_mod_cast h
  linarith

private lemma prod_ratio_telescope {a : ℕ → ℕ} {r : ℕ} (hpos : ∀ j ≤ r, 0 < a j) :
    ∏ j ∈ Finset.range r, ((a (j + 1) : ℝ) / (a j : ℝ)) = (a r : ℝ) / (a 0 : ℝ) := by
  induction r with
  | zero =>
    have h0 : (a 0 : ℝ) ≠ 0 := by exact_mod_cast (hpos 0 le_rfl).ne'
    simp [div_self h0]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih (fun j hj => hpos j (Nat.le_succ_of_le hj))]
    have hk : (a k : ℝ) ≠ 0 := by exact_mod_cast (hpos k (Nat.le_succ k)).ne'
    field_simp [hk]

private lemma exists_ratio_le_exp_of_bound {a : ℕ → ℕ} {r n : ℕ}
    (hr : 0 < r) (hn : 1 ≤ n) (ha0 : a 0 = 1) (har : a r ≤ n)
    (hpos : ∀ j ≤ r, 0 < a j) :
    ∃ j < r, (a (j + 1) : ℝ) / (a j : ℝ) ≤ Real.exp (Real.log (n : ℝ) / (r : ℝ)) := by
  by_contra hnot
  push Not at hnot
  have hprod_lt :
      ∏ _j ∈ Finset.range r, Real.exp (Real.log (n : ℝ) / (r : ℝ)) <
        ∏ j ∈ Finset.range r, ((a (j + 1) : ℝ) / (a j : ℝ)) := by
    refine Finset.prod_lt_prod_of_nonempty (fun j _ => Real.exp_pos _) ?_
      (Finset.nonempty_range_iff.mpr hr.ne')
    intro j hj
    exact hnot j (Finset.mem_range.mp hj)
  have hlhs : ∏ _j ∈ Finset.range r, Real.exp (Real.log (n : ℝ) / (r : ℝ)) = (n : ℝ) := by
    rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
    have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [mul_div_cancel₀ _ hrR, Real.exp_log hnR]
  have hrhs : ∏ j ∈ Finset.range r, ((a (j + 1) : ℝ) / (a j : ℝ)) = (a r : ℝ) := by
    rw [prod_ratio_telescope hpos, ha0, Nat.cast_one, div_one]
  rw [hlhs, hrhs] at hprod_lt
  have harR : (a r : ℝ) ≤ (n : ℝ) := by exact_mod_cast har
  linarith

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

end RealBounds

/-! ## 2. Graph Component Infrastructure, Potential, and Single-Component Splitting -/

section ComponentInfra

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
  · simpa [Walk.length_copy, Walk.length_map] using hlen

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

/-- For a connected graph, `(D, 0)`-robustness is equivalent to having diameter at most `D`. -/
lemma isRobust_zero_iff_dist_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) (D : ℕ) :
    IsRobust G D 0 ↔ ∀ u v : V, G.dist u v ≤ D := by
  constructor
  · intro h u v
    obtain ⟨p, _, hlen⟩ := h ∅ (by simp) ⟨u, Finset.notMem_empty u⟩ ⟨v, Finset.notMem_empty v⟩
    let q : G.Walk u v := p.map (deleteVertsEmptyIso G).toHom
    calc G.dist u v ≤ q.length := SimpleGraph.dist_le q
      _ = p.length := Walk.length_map _ _
      _ ≤ D := hlen
  · intro h F hF u v
    have hFeq : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hF)
    subst hFeq
    obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist u.1 v.1
    let iso := (deleteVertsEmptyIso G).symm
    refine ⟨(p.map iso.toHom).copy (Subtype.ext rfl) (Subtype.ext rfl), ?_, ?_⟩
    · exact Walk.IsPath.mk' (by rw [Walk.support_copy]; exact (hp.map iso.injective).support_nodup)
    · simpa [Walk.length_copy, Walk.length_map, hlen] using h u.1 v.1

/-- Number of vertices in a connected component. -/
noncomputable def compCard {V : Type*} {G : SimpleGraph V} (C : G.ConnectedComponent) : ℕ :=
  Nat.card C

private lemma compCard_eq_fintype_card {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) [Fintype C] :
    compCard C = Fintype.card C :=
  Nat.card_eq_fintype_card

private lemma compCard_pos {V : Type*} [Finite V] {G : SimpleGraph V}
    (C : G.ConnectedComponent) : 0 < compCard C := by
  have : Nonempty C := ⟨⟨C.out, C.out_eq⟩⟩
  exact Nat.card_pos

private lemma compCard_congr_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {C : G.ConnectedComponent} {D : H.ConnectedComponent}
    (iso : C.toSimpleGraph ≃g D.toSimpleGraph) : compCard C = compCard D :=
  Nat.card_congr iso.toEquiv

private lemma sum_compCard {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    ∑ C : G.ConnectedComponent, compCard C = Fintype.card V := by
  classical
  have hC : ∀ C : G.ConnectedComponent,
      compCard C = (Finset.univ.filter (fun v : V => G.connectedComponentMk v = C)).card := by
    intro C
    let _ : Fintype C := Fintype.ofFinite _
    rw [compCard_eq_fintype_card]
    refine Fintype.card_of_subtype (Finset.univ.filter (fun v : V => G.connectedComponentMk v = C))
      (fun v => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  simp_rw [hC]
  rw [← Finset.card_biUnion]
  · rw [← Finset.card_univ]
    congr 1
    ext v
    simp
  · intro C₁ _ C₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne (((Finset.mem_filter.mp hv₁).2).symm.trans (Finset.mem_filter.mp hv₂).2)

private lemma compCard_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.ConnectedComponent) : compCard C ≤ Fintype.card V := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [← sum_compCard G]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ C)

/-- Entropy-like potential `|C| ln |C|` of a single connected component. -/
noncomputable def compPotential {V : Type*} {G : SimpleGraph V}
    (C : G.ConnectedComponent) : ℝ :=
  (compCard C : ℝ) * Real.log (compCard C : ℝ)

/-- Total potential `∑_C |C| ln |C|` of a finite graph. -/
noncomputable def graphPotential {V : Type*} [Finite V] (G : SimpleGraph V) : ℝ := by
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  exact ∑ C : G.ConnectedComponent, compPotential C

private lemma graphPotential_eq {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    graphPotential G = ∑ C : G.ConnectedComponent, compPotential C := by
  unfold graphPotential
  exact Finset.sum_congr (by congr; exact Subsingleton.elim _ _) (fun _ _ => rfl)

private lemma compPotential_nonneg {V : Type*} [Finite V] {G : SimpleGraph V}
    (C : G.ConnectedComponent) : 0 ≤ compPotential C := by
  unfold compPotential
  have h1 : (1 : ℝ) ≤ (compCard C : ℝ) := by exact_mod_cast compCard_pos C
  exact mul_nonneg (by linarith) (Real.log_nonneg h1)

private lemma graphPotential_nonneg {V : Type*} [Finite V] (G : SimpleGraph V) :
    0 ≤ graphPotential G := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [graphPotential_eq]
  exact Finset.sum_nonneg fun C _ => compPotential_nonneg C

private lemma graphPotential_le_card_mul_log {V : Type*} [Fintype V] (G : SimpleGraph V)
    {n : ℕ} (hcard : Fintype.card V ≤ n) :
    graphPotential G ≤ (Fintype.card V : ℝ) * Real.log (n : ℝ) := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [graphPotential_eq]
  have hsum :
      ∑ C : G.ConnectedComponent, compPotential C ≤
        ∑ C : G.ConnectedComponent, (compCard C : ℝ) * Real.log (n : ℝ) := by
    refine Finset.sum_le_sum fun C _ => ?_
    unfold compPotential
    have hcpos : (0 : ℝ) < (compCard C : ℝ) := by exact_mod_cast compCard_pos C
    have hcn : (compCard C : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (compCard_le_card C) hcard
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hcpos hcn) hcpos.le
  calc ∑ C : G.ConnectedComponent, compPotential C
      ≤ ∑ C : G.ConnectedComponent, (compCard C : ℝ) * Real.log (n : ℝ) := hsum
    _ = (∑ C : G.ConnectedComponent, (compCard C : ℝ)) * Real.log (n : ℝ) :=
        (Finset.sum_mul _ _ _).symm
    _ = (Fintype.card V : ℝ) * Real.log (n : ℝ) := by
        rw [← Nat.cast_sum, sum_compCard]

private lemma graphPotential_deleteVerts_le_self {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    graphPotential (deleteVerts G S) ≤ (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) := by
  classical
  have hsub : Fintype.card {v : V // v ∉ S} ≤ Fintype.card V := Fintype.card_subtype_le _
  have h1 := graphPotential_le_card_mul_log (deleteVerts G S) hsub
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have h0' : Fintype.card {v : V // v ∉ S} = 0 := by omega
    simpa [h0, h0'] using h1
  · have hlog : 0 ≤ Real.log (Fintype.card V : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hpos)
    have hsubR : (Fintype.card {v : V // v ∉ S} : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hsub
    exact le_trans h1 (mul_le_mul_of_nonneg_right hsubR hlog)

/-- Total number of vertices lying in components that fail `IsRobust _ D 0`. -/
private noncomputable def badDiamCard {V : Type*} [Finite V] (G : SimpleGraph V) (D : ℕ) : ℕ := by
  classical
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  exact ∑ C ∈ Finset.univ.filter (fun C : G.ConnectedComponent => ¬ IsRobust C.toSimpleGraph D 0),
    compCard C

private lemma badDiamCard_eq {V : Type*} [Finite V] (G : SimpleGraph V) (D : ℕ)
    [Fintype G.ConnectedComponent] [DecidablePred fun C : G.ConnectedComponent => ¬ IsRobust C.toSimpleGraph D 0] :
    badDiamCard G D =
      ∑ C ∈ Finset.univ.filter (fun C : G.ConnectedComponent => ¬ IsRobust C.toSimpleGraph D 0),
        compCard C := by
  unfold badDiamCard
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext C
  simp

private lemma badDiamCard_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) (D : ℕ) :
    badDiamCard G D ≤ Fintype.card V := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [badDiamCard_eq, ← sum_compCard G]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private lemma badDiamCard_eq_zero_iff {V : Type*} [Finite V] (G : SimpleGraph V) (D : ℕ) :
    badDiamCard G D = 0 ↔ ∀ C : G.ConnectedComponent, IsRobust C.toSimpleGraph D 0 := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [badDiamCard_eq, Finset.sum_eq_zero_iff]
  constructor
  · intro h C
    by_contra hnot
    have hz := h C (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hnot⟩)
    exact (compCard_pos C).ne' hz
  · intro h C hC
    exact ((Finset.mem_filter.mp hC).2 (h C)).elim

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

/-- Lift a walk in `G` whose support avoids `L` to a walk in `deleteVerts G L` of equal length. -/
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

/-- Lift a walk in `G` whose support lies in a component `C` to `C.toSimpleGraph`, keeping length. -/
private def liftWalkToComp {W : Type*} {H : SimpleGraph W} (C : H.ConnectedComponent) :
    ∀ {a b : W} (p : H.Walk a b) (hp : ∀ z ∈ p.support, z ∈ C.supp),
      {q : C.toSimpleGraph.Walk ⟨a, hp a p.start_mem_support⟩ ⟨b, hp b p.end_mem_support⟩ //
        q.length = p.length}
  | _, _, Walk.nil, _ => ⟨Walk.nil, rfl⟩
  | a, _, @Walk.cons _ _ _ c _ hadj p', hp =>
    let hp' : ∀ z ∈ p'.support, z ∈ C.supp := fun z hz => hp z (List.mem_cons_of_mem _ hz)
    let recRes := liftWalkToComp C p' hp'
    let hadj' : C.toSimpleGraph.Adj
        ⟨a, hp a (Walk.cons hadj p').start_mem_support⟩
        ⟨c, hp' c p'.start_mem_support⟩ := hadj
    ⟨Walk.cons hadj' recRes.1, congrArg Nat.succ recRes.2⟩

/-- Deleting a vertex subset `S` inside a single connected component `C₀` of `deleteVerts K Z₀`
replaces `C₀` by the connected components of `deleteVerts C₀.toSimpleGraph S`, leaving all other
components isomorphic. -/
private lemma split_component_equiv {V : Type*} [DecidableEq V]
    (K : SimpleGraph V) (Z₀ : Finset V)
    (C₀ : (deleteVerts K Z₀).ConnectedComponent) (S : Finset C₀) :
    let S' : Finset V := S.image (fun x : C₀ => x.1.1)
    let Z₁ : Finset V := Z₀ ∪ S'
    ∃ e : (deleteVerts K Z₁).ConnectedComponent ≃
        {C : (deleteVerts K Z₀).ConnectedComponent // C ≠ C₀} ⊕
          (deleteVerts C₀.toSimpleGraph S).ConnectedComponent,
      (∀ C' C hne, e C' = Sum.inl ⟨C, hne⟩ → Nonempty (C'.toSimpleGraph ≃g C.toSimpleGraph)) ∧
      (∀ C' D, e C' = Sum.inr D → Nonempty (C'.toSimpleGraph ≃g D.toSimpleGraph)) := by
  classical
  intro S' Z₁
  let G₀ := deleteVerts K Z₀
  let G₁ := deleteVerts K Z₁
  let H := deleteVerts C₀.toSimpleGraph S
  have hmem_S' : ∀ {v : V}, v ∈ S' ↔ ∃ x ∈ S, x.1.1 = v := by
    intro v
    simp [S']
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
  -- Vertex-level map from `G₁` to the sum of components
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
  -- Walk in `G₀` outside `C₀` stays outside `Z₁`, so it yields reachability in `G₁`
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
  -- Walk in `H` lifts directly to reachability in `G₁`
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
          have hreachH : H.Reachable D.out x :=
            ConnectedComponent.exact D.out_eq
          exact ConnectedComponent.sound (hreach_G₁_of_H hreachH)
        · rw [dif_neg hv]
          dsimp only [invFun]
          let v₀ : {x : V // x ∉ Z₀} := ⟨v.1, hnot_Z₀ v⟩
          let C : G₀.ConnectedComponent := G₀.connectedComponentMk v₀
          have hreach0 : G₀.Reachable C.out v₀ :=
            ConnectedComponent.exact C.out_eq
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
          have hsub := Sum.inl.inj h1
          exact congrArg Subtype.val hsub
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
    exact ⟨{ toEquiv := eIso, map_rel_iff' := Iff.rfl }⟩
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
    exact ⟨{ toEquiv := eIso, map_rel_iff' := Iff.rfl }⟩

private lemma split_component_invariants {V : Type*} [Finite V] [DecidableEq V]
    (K : SimpleGraph V) (Z₀ : Finset V)
    (C₀ : (deleteVerts K Z₀).ConnectedComponent) (S : Finset C₀) (D : ℕ) :
    let S' : Finset V := S.image (fun x : C₀ => x.1.1)
    let Z₁ : Finset V := Z₀ ∪ S'
    Disjoint Z₀ S' ∧
    S'.card = S.card ∧
    numComponents (deleteVerts K Z₁) + 1 =
      numComponents (deleteVerts K Z₀) + numComponents (deleteVerts C₀.toSimpleGraph S) ∧
    graphPotential (deleteVerts K Z₁) + compPotential C₀ =
      graphPotential (deleteVerts K Z₀) + graphPotential (deleteVerts C₀.toSimpleGraph S) ∧
    (¬ IsRobust C₀.toSimpleGraph D 0 →
      badDiamCard (deleteVerts K Z₁) D + compCard C₀ =
        badDiamCard (deleteVerts K Z₀) D + badDiamCard (deleteVerts C₀.toSimpleGraph S) D) := by
  classical
  intro S' Z₁
  have hdisj : Disjoint Z₀ S' := by
    rw [Finset.disjoint_left]
    intro v hvZ hvS'
    rcases Finset.mem_image.mp hvS' with ⟨x, _, rfl⟩
    exact x.1.2 hvZ
  have hScard : S'.card = S.card := by
    refine Finset.card_image_of_injective S fun x y hxy => ?_
    exact Subtype.ext (Subtype.ext hxy)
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
      graphPotential (deleteVerts K Z₁) + compPotential C₀ =
        graphPotential (deleteVerts K Z₀) + graphPotential (deleteVerts C₀.toSimpleGraph S) := by
    rw [graphPotential_eq, graphPotential_eq, graphPotential_eq]
    have hsum :
        ∑ C' : (deleteVerts K Z₁).ConnectedComponent, compPotential C' =
          ∑ s : {C : (deleteVerts K Z₀).ConnectedComponent // C ≠ C₀} ⊕
              (deleteVerts C₀.toSimpleGraph S).ConnectedComponent,
            match s with
            | Sum.inl C => compPotential C.1
            | Sum.inr D' => compPotential D' := by
      refine Fintype.sum_equiv e _ _ fun C' => ?_
      cases hs : e C' with
      | inl C =>
        rcases C with ⟨C, hne⟩
        obtain ⟨iso⟩ := he_inl C' C hne hs
        unfold compPotential
        rw [compCard_congr_iso iso]
      | inr D' =>
        obtain ⟨iso⟩ := he_inr C' D' hs
        unfold compPotential
        rw [compCard_congr_iso iso]
    rw [hsum, Fintype.sum_sum_type]
    have hsub :
        (∑ C : {C : (deleteVerts K Z₀).ConnectedComponent // C ≠ C₀}, compPotential C.1) +
          compPotential C₀ =
        ∑ C : (deleteVerts K Z₀).ConnectedComponent, compPotential C := by
      have h1 :
          ∑ C : {C : (deleteVerts K Z₀).ConnectedComponent // C ≠ C₀}, compPotential C.1 =
            ∑ C ∈ Finset.univ.erase C₀, compPotential C := by
        refine Finset.sum_bij (fun C _ => C.1) ?_ ?_ ?_ ?_
        · intro C _
          exact Finset.mem_erase.mpr ⟨C.2, Finset.mem_univ _⟩
        · intro C₁ _ C₂ _ hEq
          exact Subtype.ext hEq
        · intro C hC
          exact ⟨⟨C, (Finset.mem_erase.mp hC).1⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [h1, Finset.sum_erase_add _ _ (Finset.mem_univ C₀)]
    linarith
  have hbad :
      ¬ IsRobust C₀.toSimpleGraph D 0 →
        badDiamCard (deleteVerts K Z₁) D + compCard C₀ =
          badDiamCard (deleteVerts K Z₀) D + badDiamCard (deleteVerts C₀.toSimpleGraph S) D := by
    intro hnotC0
    rw [badDiamCard_eq, badDiamCard_eq, badDiamCard_eq]
    simp_rw [Finset.sum_filter]
    have hsum :
        ∑ C' : (deleteVerts K Z₁).ConnectedComponent,
            (if ¬ IsRobust C'.toSimpleGraph D 0 then compCard C' else 0) =
          ∑ s : {C : (deleteVerts K Z₀).ConnectedComponent // C ≠ C₀} ⊕
              (deleteVerts C₀.toSimpleGraph S).ConnectedComponent,
            match s with
            | Sum.inl C => if ¬ IsRobust C.1.toSimpleGraph D 0 then compCard C.1 else 0
            | Sum.inr D' => if ¬ IsRobust D'.toSimpleGraph D 0 then compCard D' else 0 := by
      refine Fintype.sum_equiv e _ _ fun C' => ?_
      cases hs : e C' with
      | inl C =>
        rcases C with ⟨C, hne⟩
        obtain ⟨iso⟩ := he_inl C' C hne hs
        have hiff : IsRobust C'.toSimpleGraph D 0 ↔ IsRobust C.toSimpleGraph D 0 :=
          ⟨fun h => h.of_iso iso, fun h => h.of_iso iso.symm⟩
        simp only [hiff, compCard_congr_iso iso]
      | inr D' =>
        obtain ⟨iso⟩ := he_inr C' D' hs
        have hiff : IsRobust C'.toSimpleGraph D 0 ↔ IsRobust D'.toSimpleGraph D 0 :=
          ⟨fun h => h.of_iso iso, fun h => h.of_iso iso.symm⟩
        simp only [hiff, compCard_congr_iso iso]
    rw [hsum, Fintype.sum_sum_type]
    dsimp only
    have hsub :
        (∑ C : {C : (deleteVerts K Z₀).ConnectedComponent // C ≠ C₀},
            if ¬ IsRobust C.1.toSimpleGraph D 0 then compCard C.1 else 0) +
          compCard C₀ =
        ∑ C : (deleteVerts K Z₀).ConnectedComponent,
          if ¬ IsRobust C.toSimpleGraph D 0 then compCard C else 0 := by
      have h1 :
          ∑ C : {C : (deleteVerts K Z₀).ConnectedComponent // C ≠ C₀},
              (if ¬ IsRobust C.1.toSimpleGraph D 0 then compCard C.1 else 0) =
            ∑ C ∈ Finset.univ.erase C₀,
              (if ¬ IsRobust C.toSimpleGraph D 0 then compCard C else 0) := by
        refine Finset.sum_bij (fun C _ => C.1) ?_ ?_ ?_ ?_
        · intro C _; exact Finset.mem_erase.mpr ⟨C.2, Finset.mem_univ _⟩
        · intro C₁ _ C₂ _ hEq; exact Subtype.ext hEq
        · intro C hC; exact ⟨⟨C, (Finset.mem_erase.mp hC).1⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [h1]
      have hadd := Finset.sum_erase_add (Finset.univ : Finset (deleteVerts K Z₀).ConnectedComponent)
        (fun C => if ¬ IsRobust C.toSimpleGraph D 0 then compCard C else 0) (Finset.mem_univ C₀)
      simp only [hnotC0, not_false_eq_true, ↓reduceIte] at hadd
      exact hadd
    omega
  exact ⟨hdisj, hScard, hnum, hpot, hbad⟩

end ComponentInfra

/-! ## 3. Closed Balls and Ball-Layer Isolation -/

section BallIsolation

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
connected component of diameter at most `2 * j`, while any vertex `y` at distance `> j + 1`
survives in a different component. -/
private lemma ball_layer_isolation {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hconn : H.Connected) {x y : W} {j : ℕ}
    (hj : j + 1 < H.dist x y) :
    let B := closedBall H x j
    let L := closedBall H x (j + 1) \ B
    ∃ C_ball : (deleteVerts H L).ConnectedComponent,
      compCard C_ball = B.card ∧
      2 ≤ numComponents (deleteVerts H L) ∧
      IsRobust C_ball.toSimpleGraph (2 * j) 0 := by
  intro B L
  have hxB : x ∈ B := mem_closedBall_self H x j
  have hxL : x ∉ L := fun h => (Finset.mem_sdiff.mp h).2 hxB
  have hyB1 : y ∉ closedBall H x (j + 1) := by
    rw [mem_closedBall]; omega
  have hyL : y ∉ L := fun h => hyB1 (Finset.mem_sdiff.mp h).1
  let H' := deleteVerts H L
  let x' : {w : W // w ∉ L} := ⟨x, hxL⟩
  let y' : {w : W // w ∉ L} := ⟨y, hyL⟩
  let C_ball : H'.ConnectedComponent := H'.connectedComponentMk x'
  have hB_not_L : ∀ z ∈ B, z ∉ L := fun z hz hL => (Finset.mem_sdiff.mp hL).2 hz
  -- Every vertex in `B` has a walk from `x'` in `H'` of length ≤ j staying inside `B`
  have hwalk_B : ∀ (w : {z : W // z ∉ L}), w.1 ∈ B →
      ∃ q : H'.Walk x' w, q.length ≤ j ∧ ∀ z ∈ q.support, z.1 ∈ B := by
    intro w hwB
    obtain ⟨p, hplen⟩ := hconn.exists_walk_length_eq_dist x w.1
    have hdist : H.dist x w.1 ≤ j := mem_closedBall.mp hwB
    have hpB : ∀ z ∈ p.support, z ∈ B :=
      walk_support_in_closedBall hconn p (by simpa [hplen] using hdist)
    have hpL : ∀ z ∈ p.support, z ∉ L := fun z hz => hB_not_L z (hpB z hz)
    let res := liftWalkToDelete p hpL
    have hxEq : (⟨x, hpL x p.start_mem_support⟩ : {z : W // z ∉ L}) = x' := Subtype.ext rfl
    have hwEq : (⟨w.1, hpL w.1 p.end_mem_support⟩ : {z : W // z ∉ L}) = w := Subtype.ext rfl
    refine ⟨res.1.copy hxEq hwEq, ?_, ?_⟩
    · rw [Walk.length_copy, res.2, hplen]; exact hdist
    · intro z hz
      rw [Walk.support_copy] at hz
      have hmem : z.1 ∈ p.support := by
        have hmap : ∀ {a b : W} (p₀ : H.Walk a b) (hp₀ : ∀ z ∈ p₀.support, z ∉ L)
            (z₀ : {v : W // v ∉ L}),
            z₀ ∈ (liftWalkToDelete p₀ hp₀).1.support → z₀.1 ∈ p₀.support := by
          intro a b p₀ hp₀ z₀ hz₀
          induction p₀ with
          | nil =>
            simp only [liftWalkToDelete, Walk.support_nil, List.mem_singleton] at hz₀ ⊢
            exact congrArg Subtype.val hz₀
          | cons hadj p₀' ih =>
            change z₀ ∈ (⟨_, _⟩ : {v : W // v ∉ L}) ::
              (liftWalkToDelete p₀' (fun z hz => hp₀ z (List.mem_cons_of_mem _ hz))).1.support at hz₀
            rw [List.mem_cons] at hz₀
            rw [Walk.support_cons, List.mem_cons]
            rcases hz₀ with hEq | htail
            · exact Or.inl (congrArg Subtype.val hEq)
            · exact Or.inr (ih _ htail)
        exact hmap p hpL z hz
      exact hpB z.1 hmem
  -- Exact membership of `C_ball.supp`
  have hsupp_iff : ∀ w : {z : W // z ∉ L}, w ∈ C_ball.supp ↔ w.1 ∈ B := by
    intro w
    rw [ConnectedComponent.mem_supp_iff]
    constructor
    · intro hw
      have hreach : H'.Reachable x' w := ConnectedComponent.exact hw.symm
      obtain ⟨q⟩ := hreach
      suffices ∀ {u v : {z : W // z ∉ L}}, H'.Walk u v → u.1 ∈ B → v.1 ∈ B from this q hxB
      intro u v q' huB
      induction q' with
      | nil => exact huB
      | @cons a b c hadj _ ih =>
        apply ih
        have htri : H.dist x b.1 ≤ H.dist x a.1 + 1 := by
          have ht := hconn.dist_triangle (u := x) (v := a.1) (w := b.1)
          have had : H.dist a.1 b.1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
          omega
        have hb1 : b.1 ∈ closedBall H x (j + 1) :=
          mem_closedBall.mpr (by have := mem_closedBall.mp huB; omega)
        by_contra hbB
        exact b.2 (Finset.mem_sdiff.mpr ⟨hb1, hbB⟩)
    · intro hwB
      obtain ⟨q, _, _⟩ := hwalk_B w hwB
      exact ConnectedComponent.sound q.reachable.symm
  -- Cardinality of `C_ball`
  have hcard : compCard C_ball = B.card := by
    let _ : Fintype C_ball := Fintype.ofFinite _
    rw [compCard_eq_fintype_card, ← Fintype.card_coe B]
    refine Fintype.card_congr
      { toFun := fun w => ⟨w.1.1, (hsupp_iff w.1).mp w.2⟩
        invFun := fun z => ⟨⟨z.1, hB_not_L z.1 z.2⟩, (hsupp_iff _).mpr z.2⟩
        left_inv := fun _ => by ext; rfl
        right_inv := fun _ => by ext; rfl }
  -- At least 2 components (`x'` and `y'` are separated)
  have h2comp : 2 ≤ numComponents H' := by
    rw [two_le_numComponents_iff_not_preconnected]
    intro hpre
    have hyC : y' ∈ C_ball.supp := by
      rw [ConnectedComponent.mem_supp_iff]
      exact ConnectedComponent.sound (hpre y' x')
    have hyB : y ∈ B := (hsupp_iff y').mp hyC
    have := mem_closedBall.mp hyB
    omega
  -- Diameter of `C_ball` is at most `2 * j`
  have hrob : IsRobust C_ball.toSimpleGraph (2 * j) 0 := by
    rw [isRobust_zero_iff_dist_le C_ball.connected_toSimpleGraph]
    have hxC : x' ∈ C_ball.supp := ConnectedComponent.connectedComponentMk_mem
    have hdist_x : ∀ w : C_ball, C_ball.toSimpleGraph.dist ⟨x', hxC⟩ w ≤ j := by
      intro w
      obtain ⟨q, hqlen, hqB⟩ := hwalk_B w.1 ((hsupp_iff w.1).mp w.2)
      have hqC : ∀ z ∈ q.support, z ∈ C_ball.supp := fun z hz => (hsupp_iff z).mpr (hqB z hz)
      let res := liftWalkToComp C_ball q hqC
      have hxEq : (⟨x', hqC x' q.start_mem_support⟩ : C_ball) = ⟨x', hxC⟩ := Subtype.ext rfl
      have hwEq : (⟨w.1, hqC w.1 q.end_mem_support⟩ : C_ball) = w := Subtype.ext rfl
      let qC := res.1.copy hxEq hwEq
      calc C_ball.toSimpleGraph.dist ⟨x', hxC⟩ w ≤ qC.length := SimpleGraph.dist_le qC
        _ = q.length := by rw [Walk.length_copy, res.2]
        _ ≤ j := hqlen
    intro w₁ w₂
    have htri := C_ball.connected_toSimpleGraph.dist_triangle (u := w₁) (v := ⟨x', hxC⟩) (w := w₂)
    rw [SimpleGraph.dist_comm (u := w₁) (v := ⟨x', hxC⟩)] at htri
    have h1 := hdist_x w₁
    have h2 := hdist_x w₂
    omega
  exact ⟨C_ball, hcard, h2comp, hrob⟩

/-- Potential drop when a cut `S` inside a graph `J` produces a component `C_ball` of size `a`
with `2 * a ≤ |V(J)|`. -/
private lemma potential_drop_of_small_component {V : Type*} [Fintype V]
    {J : SimpleGraph V} {S : Finset V}
    (C_ball : (deleteVerts J S).ConnectedComponent)
    (hsmall : 2 * compCard C_ball ≤ Fintype.card V) :
    (compCard C_ball : ℝ) * Real.log ((Fintype.card V : ℝ) / (compCard C_ball : ℝ)) ≤
      (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) -
        graphPotential (deleteVerts J S) := by
  classical
  let _ : Fintype (deleteVerts J S).ConnectedComponent := Fintype.ofFinite _
  set m : ℕ := Fintype.card V
  set a : ℕ := compCard C_ball
  have ha_pos : 0 < a := compCard_pos C_ball
  have hma_pos : 0 < m - a := by omega
  have hma_le : m - a ≤ m := Nat.sub_le m a
  have hm_pos : 0 < m := by omega
  rw [graphPotential_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ C_ball)]
  have hsum_rest_card :
      ∑ C ∈ Finset.univ.erase C_ball, compCard C ≤ m - a := by
    have htot :
        a + ∑ C ∈ Finset.univ.erase C_ball, compCard C =
          Fintype.card {v : V // v ∉ S} := by
      rw [← sum_compCard (deleteVerts J S), Finset.add_sum_erase _ _ (Finset.mem_univ C_ball)]
    have hsub : Fintype.card {v : V // v ∉ S} ≤ m := Fintype.card_subtype_le _
    omega
  have hrest_pot :
      ∑ C ∈ Finset.univ.erase C_ball, compPotential C ≤
        ((m - a : ℕ) : ℝ) * Real.log ((m - a : ℕ) : ℝ) := by
    have hstep1 :
        ∑ C ∈ Finset.univ.erase C_ball, compPotential C ≤
          ∑ C ∈ Finset.univ.erase C_ball, (compCard C : ℝ) * Real.log ((m - a : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun C hC => ?_
      unfold compPotential
      have hcpos : (0 : ℝ) < (compCard C : ℝ) := by exact_mod_cast compCard_pos C
      have hcle : compCard C ≤ m - a :=
        le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hC) hsum_rest_card
      have hcleR : (compCard C : ℝ) ≤ ((m - a : ℕ) : ℝ) := by exact_mod_cast hcle
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hcpos hcleR) hcpos.le
    calc ∑ C ∈ Finset.univ.erase C_ball, compPotential C
        ≤ ∑ C ∈ Finset.univ.erase C_ball, (compCard C : ℝ) * Real.log ((m - a : ℕ) : ℝ) := hstep1
      _ = (∑ C ∈ Finset.univ.erase C_ball, (compCard C : ℝ)) * Real.log ((m - a : ℕ) : ℝ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((m - a : ℕ) : ℝ) * Real.log ((m - a : ℕ) : ℝ) := by
          have hlog0 : 0 ≤ Real.log ((m - a : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hma_pos)
          have hsumR : (∑ C ∈ Finset.univ.erase C_ball, (compCard C : ℝ)) ≤ ((m - a : ℕ) : ℝ) := by
            rw [← Nat.cast_sum]
            exact_mod_cast hsum_rest_card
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
  have hcomp_eq : compPotential C_ball = (a : ℝ) * Real.log (a : ℝ) := rfl
  have hsplit : ((m - a : ℕ) : ℝ) * Real.log (m : ℝ) = ((m : ℝ) - (a : ℝ)) * Real.log (m : ℝ) := by
    rw [hma_cast]
  rw [hlog_div, hcomp_eq]
  linarith

end BallIsolation

/-! ## 4. Unified Potential-Guided Robust Decomposition Engine -/

section RobustEngine

/-- Master inductive engine for potential-guided robust-diameter decompositions. -/
private lemma exists_robust_decomp_of_step {V : Type*} [Fintype V]
    (K : SimpleGraph V) (Z₀ : Finset V) (D f : ℕ) (c_step : ℝ)
    (hne : Nonempty {v : V // v ∉ Z₀})
    (hstep : ∀ (Z : Finset V), Z₀ ⊆ Z →
      ∀ C₀ : (deleteVerts K Z).ConnectedComponent,
        ¬ IsRobust C₀.toSimpleGraph D f →
        ∃ S : Finset C₀,
          2 ≤ numComponents (deleteVerts C₀.toSimpleGraph S) ∧
          (S.card : ℝ) ≤
            (f : ℝ) + c_step * (compPotential C₀ - graphPotential (deleteVerts C₀.toSimpleGraph S))) :
    ∃ Z : Finset V,
      Z₀ ⊆ Z ∧
      (∀ C : (deleteVerts K Z).ConnectedComponent, IsRobust C.toSimpleGraph D f) ∧
      numComponents (deleteVerts K Z₀) ≤ numComponents (deleteVerts K Z) ∧
      (Z.card : ℝ) ≤ (Z₀.card : ℝ) +
        (f : ℝ) * ((numComponents (deleteVerts K Z) : ℝ) -
          (numComponents (deleteVerts K Z₀) : ℝ)) +
        c_step * (graphPotential (deleteVerts K Z₀) - graphPotential (deleteVerts K Z)) := by
  classical
  suffices hmain : ∀ (k : ℕ) (Z₁ : Finset V),
      Z₀ ⊆ Z₁ →
      Fintype.card {v : V // v ∉ Z₁} = k →
      Nonempty {v : V // v ∉ Z₁} →
      ∃ Z : Finset V,
        Z₁ ⊆ Z ∧
        (∀ C : (deleteVerts K Z).ConnectedComponent, IsRobust C.toSimpleGraph D f) ∧
        numComponents (deleteVerts K Z₁) ≤ numComponents (deleteVerts K Z) ∧
        (Z.card : ℝ) ≤ (Z₁.card : ℝ) +
          (f : ℝ) * ((numComponents (deleteVerts K Z) : ℝ) -
            (numComponents (deleteVerts K Z₁) : ℝ)) +
          c_step * (graphPotential (deleteVerts K Z₁) - graphPotential (deleteVerts K Z)) by
    exact hmain (Fintype.card {v : V // v ∉ Z₀}) Z₀ (Subset.refl _) rfl hne
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro Z₁ hsub hk hne₁
    by_cases hall : ∀ C : (deleteVerts K Z₁).ConnectedComponent, IsRobust C.toSimpleGraph D f
    · exact ⟨Z₁, Subset.refl _, hall, le_rfl, by simp⟩
    · push Not at hall
      rcases hall with ⟨C₀, hnotC0⟩
      obtain ⟨S, hS2, hScost⟩ := hstep Z₁ hsub C₀ hnotC0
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
      have hinv := split_component_invariants K Z₁ C₀ S D
      have hdisj : Disjoint Z₁ S' := hinv.1
      have hS'card : S'.card = S.card := hinv.2.1
      have hnum :
          numComponents (deleteVerts K Z₂) + 1 =
            numComponents (deleteVerts K Z₁) + numComponents (deleteVerts C₀.toSimpleGraph S) :=
        hinv.2.2.1
      have hpot :
          graphPotential (deleteVerts K Z₂) + compPotential C₀ =
            graphPotential (deleteVerts K Z₁) + graphPotential (deleteVerts C₀.toSimpleGraph S) :=
        hinv.2.2.2.1
      have hZ₂_card : Z₂.card = Z₁.card + S.card := by
        rw [Finset.card_union_of_disjoint hdisj, hS'card]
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
      obtain ⟨Z, hZsub, hZrob, hZnum, hZcost⟩ :=
        ih (Fintype.card {v : V // v ∉ Z₂}) hlt Z₂
          (Subset.trans hsub Finset.subset_union_left) rfl hne₂
      refine ⟨Z, Subset.trans Finset.subset_union_left hZsub, hZrob, le_trans (by omega) hZnum, ?_⟩
      have hZ₂_cardR : (Z₂.card : ℝ) = (Z₁.card : ℝ) + (S.card : ℝ) := by exact_mod_cast hZ₂_card
      have hnum_geR :
          (numComponents (deleteVerts K Z₁) : ℝ) + 1 ≤ (numComponents (deleteVerts K Z₂) : ℝ) := by
        exact_mod_cast hnum_ge
      have hf0 : (0 : ℝ) ≤ (f : ℝ) := Nat.cast_nonneg f
      have hpot_diff :
          compPotential C₀ - graphPotential (deleteVerts C₀.toSimpleGraph S) =
            graphPotential (deleteVerts K Z₁) - graphPotential (deleteVerts K Z₂) := by
        linarith
      rw [hpot_diff] at hScost
      nlinarith

/-- Helper: failing `IsRobust J D f` either disconnects `J` with at most `f` deletions, or
produces a connected deletion `H = deleteVerts J F` with two vertices at distance `> D`. -/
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

end RobustEngine

/-! ## 5. Main Decomposition Theorems -/

section MainTheorems

/-- **Halving Robust-Diameter Decomposition (Claim 1):**
For any finite graph `K` on at most `n ≥ 2` vertices, any `Z₀` with `deleteVerts K Z₀` nonempty,
and `D ≥ 8 ln n`, there exists `Z ⊇ Z₀` whose surviving components are `(D, f)`-robust with
`|Z| ≤ |Z₀| + f (M - 1) + (6 / ln 2) · |V| · (ln n)² / D`. -/
theorem exists_robust_decomp_halving {V : Type*} [Fintype V] (K : SimpleGraph V)
    (Z₀ : Finset V) (n D f : ℕ)
    (hn : 2 ≤ n) (hcard : Fintype.card V ≤ n)
    (hne : Nonempty {v : V // v ∉ Z₀})
    (hD : 8 * Real.log (n : ℝ) ≤ (D : ℝ)) :
    ∃ Z : Finset V,
      Z₀ ⊆ Z ∧
      (∀ C : (deleteVerts K Z).ConnectedComponent, IsRobust C.toSimpleGraph D f) ∧
      1 ≤ numComponents (deleteVerts K Z) ∧
      (Z.card : ℝ) ≤ (Z₀.card : ℝ) +
        (f : ℝ) * ((numComponents (deleteVerts K Z) : ℝ) - 1) +
        (6 / Real.log 2) * (Fintype.card V : ℝ) * (Real.log (n : ℝ)) ^ 2 / (D : ℝ) := by
  classical
  have hD6 : 6 ≤ D := six_le_of_eight_log hn hD
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let c_step : ℝ := 6 * Real.log (n : ℝ) / ((D : ℝ) * Real.log 2)
  have hc_nonneg : 0 ≤ c_step := by positivity
  obtain ⟨Z, hZsub, hZrob, hZnum, hZcost⟩ :=
    exists_robust_decomp_of_step K Z₀ D f c_step hne (fun Z₁ _ C₀ hnotC0 => by
      let _ : Fintype C₀ := Fintype.ofFinite _
      let J := C₀.toSimpleGraph
      have hJcard : Fintype.card C₀ ≤ n := by
        have h1 : Fintype.card C₀ = compCard C₀ := (compCard_eq_fintype_card C₀).symm
        have h2 : compCard C₀ ≤ Fintype.card {v : V // v ∉ Z₁} := compCard_le_card C₀
        have h3 : Fintype.card {v : V // v ∉ Z₁} ≤ Fintype.card V := Fintype.card_subtype_le _
        omega
      have hcomp_pot :
          compPotential C₀ = (Fintype.card C₀ : ℝ) * Real.log (Fintype.card C₀ : ℝ) := by
        unfold compPotential
        rw [compCard_eq_fintype_card]
      rcases not_isRobust_cases hnotC0 with ⟨F, hF, h2⟩ | ⟨F, hF, hconn, u, v, hdist⟩
      · refine ⟨F, h2, ?_⟩
        have hle := graphPotential_deleteVerts_le_self J F
        have hFR : (F.card : ℝ) ≤ (f : ℝ) := by exact_mod_cast hF
        rw [hcomp_pot]
        nlinarith
      · let H := deleteVerts J F
        have hconnH : H.Connected := hconn
        have hdistH : D < H.dist u v := hdist
        set r : ℕ := D / 2
        have hr_pos : 0 < r := by omega
        have hr_ge : (D : ℝ) / 3 ≤ (r : ℝ) := third_le_half_div (by omega)
        have h2r_lt : 2 * r < H.dist u v := by omega
        have hdisj := disjoint_closedBall_of_dist hconnH h2r_lt
        have hsum_balls :
            (closedBall H u r).card + (closedBall H v r).card ≤ Fintype.card C₀ := by
          have h1 : (closedBall H u r).card + (closedBall H v r).card ≤
              Fintype.card {x : C₀ // x ∉ F} := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact Finset.card_le_univ _
          exact le_trans h1 (Fintype.card_subtype_le _)
        -- Pick the center with the smaller radius-`r` ball
        have hpick : ∃ x y : {x : C₀ // x ∉ F},
            2 * r < H.dist x y ∧ 2 * (closedBall H x r).card ≤ Fintype.card C₀ := by
          by_cases hle : (closedBall H u r).card ≤ (closedBall H v r).card
          · exact ⟨u, v, h2r_lt, by omega⟩
          · exact ⟨v, u, by rw [SimpleGraph.dist_comm]; exact h2r_lt, by omega⟩
        rcases hpick with ⟨x, y, hxy_dist, hsmall_r⟩
        let a : ℕ → ℕ := fun k => (closedBall H x k).card
        have ha_r_le_n : a r ≤ n := by
          change (closedBall H x r).card ≤ n
          omega
        obtain ⟨j, hjr, hratio⟩ := exists_ratio_le_exp_of_bound hr_pos (by omega : 1 ≤ n)
          (closedBall_zero_card hconnH x) ha_r_le_n (fun k _ => closedBall_card_pos H x k)
        let B := closedBall H x j
        let L := closedBall H x (j + 1) \ B
        have hBsub : B ⊆ closedBall H x (j + 1) := closedBall_mono H x (Nat.le_succ j)
        have hLcard_nat : L.card + B.card = a (j + 1) :=
          Finset.card_sdiff_add_card_eq_card hBsub
        have hLcard_R : (L.card : ℝ) = (a (j + 1) : ℝ) - (B.card : ℝ) := by
          have h : (L.card : ℝ) + (B.card : ℝ) = (a (j + 1) : ℝ) := by exact_mod_cast hLcard_nat
          linarith
        have ht0 : 0 ≤ Real.log (n : ℝ) / (r : ℝ) := by positivity
        have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
        have ht_le : Real.log (n : ℝ) / (r : ℝ) ≤ 3 * Real.log (n : ℝ) / (D : ℝ) := by
          rw [div_le_div_iff₀ hrR_pos hDpos]
          nlinarith
        have ht_half : Real.log (n : ℝ) / (r : ℝ) ≤ 1 / 2 := by
          have : 3 * Real.log (n : ℝ) / (D : ℝ) ≤ 3 / 8 := by
            rw [div_le_div_iff₀ hDpos (by norm_num)]
            linarith
          linarith
        have hexp_le : Real.exp (Real.log (n : ℝ) / (r : ℝ)) - 1 ≤
            6 * Real.log (n : ℝ) / (D : ℝ) := by
          have h1 := exp_sub_one_le_two_mul ht0 ht_half
          have h2 : 2 * (3 * Real.log (n : ℝ) / (D : ℝ)) = 6 * Real.log (n : ℝ) / (D : ℝ) := by ring
          linarith
        have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast closedBall_card_pos H x j
        have hL_bound : (L.card : ℝ) ≤ (6 * Real.log (n : ℝ) / (D : ℝ)) * (B.card : ℝ) := by
          have hdiv : (a (j + 1) : ℝ) ≤ Real.exp (Real.log (n : ℝ) / (r : ℝ)) * (B.card : ℝ) := by
            have := (div_le_iff₀ hBpos).mp hratio
            simpa [B, a] using this
          nlinarith
        have hj_dist : j + 1 < H.dist x y := by omega
        obtain ⟨C_ball, hCcard, h2comp, _⟩ := ball_layer_isolation hconnH hj_dist
        let S : Finset C₀ := F ∪ L.image Subtype.val
        let iso := (deleteVertsDeleteIso J F L).symm
        have h2S : 2 ≤ numComponents (deleteVerts J S) := by
          rw [numComponents_congr iso]; exact h2comp
        let C_ball_S : (deleteVerts J S).ConnectedComponent :=
          iso.symm.connectedComponentEquiv C_ball
        have hC_ball_S_card : compCard C_ball_S = B.card := by
          rw [← hCcard]
          unfold compCard
          exact (Nat.card_congr (ConnectedComponent.isoEquivSupp iso.symm C_ball)).symm
        have hB_le_r : B.card ≤ (closedBall H x r).card :=
          Finset.card_le_card (closedBall_mono H x (Nat.le_of_lt hjr))
        have hsmall_S : 2 * compCard C_ball_S ≤ Fintype.card C₀ := by
          rw [hC_ball_S_card]; omega
        have hdrop := potential_drop_of_small_component C_ball_S hsmall_S
        have hlog2_le : Real.log 2 ≤
            Real.log ((Fintype.card C₀ : ℝ) / (compCard C_ball_S : ℝ)) := by
          refine Real.log_le_log (by norm_num) ?_
          have hposS : (0 : ℝ) < (compCard C_ball_S : ℝ) := by
            exact_mod_cast compCard_pos C_ball_S
          rw [le_div_iff₀ hposS]
          exact_mod_cast hsmall_S
        have hB_le_drop :
            (B.card : ℝ) * Real.log 2 ≤
              compPotential C₀ - graphPotential (deleteVerts J S) := by
          rw [hcomp_pot]
          have h1 : (compCard C_ball_S : ℝ) * Real.log 2 ≤
              (compCard C_ball_S : ℝ) *
                Real.log ((Fintype.card C₀ : ℝ) / (compCard C_ball_S : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg _)
          have h2 := le_trans h1 hdrop
          rwa [hC_ball_S_card] at h2
        have hS_card_le : S.card ≤ f + L.card := by
          calc S.card ≤ F.card + (L.image Subtype.val).card := Finset.card_union_le _ _
            _ ≤ f + L.card := Nat.add_le_add hF Finset.card_image_le
        refine ⟨S, h2S, ?_⟩
        have hS_card_R : (S.card : ℝ) ≤ (f : ℝ) + (L.card : ℝ) := by exact_mod_cast hS_card_le
        have hL_cstep :
            (L.card : ℝ) ≤ c_step * (compPotential C₀ - graphPotential (deleteVerts J S)) := by
          have h1 :
              (6 * Real.log (n : ℝ) / (D : ℝ)) * (B.card : ℝ) =
                c_step * ((B.card : ℝ) * Real.log 2) := by
            dsimp only [c_step]
            field_simp [hDpos.ne', hlog2_pos.ne']
          exact le_trans hL_bound (h1 ▸ mul_le_mul_of_nonneg_left hB_le_drop hc_nonneg)
        linarith)
  have hM0 : 1 ≤ numComponents (deleteVerts K Z₀) :=
    (one_le_numComponents_iff_nonempty _).mpr hne
  have hM0R : (1 : ℝ) ≤ (numComponents (deleteVerts K Z₀) : ℝ) := by exact_mod_cast hM0
  have hpotZ0 : graphPotential (deleteVerts K Z₀) ≤ (Fintype.card V : ℝ) * Real.log (n : ℝ) := by
    have hsub : Fintype.card {v : V // v ∉ Z₀} ≤ n := le_trans (Fintype.card_subtype_le _) hcard
    have h1 := graphPotential_le_card_mul_log (deleteVerts K Z₀) hsub
    have hcard_le : (Fintype.card {v : V // v ∉ Z₀} : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_subtype_le _
    exact le_trans h1 (mul_le_mul_of_nonneg_right hcard_le hlogn_pos.le)
  have hpotZ : 0 ≤ graphPotential (deleteVerts K Z) := graphPotential_nonneg _
  have hf0 : (0 : ℝ) ≤ (f : ℝ) := Nat.cast_nonneg f
  have hc_prod :
      c_step * ((Fintype.card V : ℝ) * Real.log (n : ℝ)) =
        (6 / Real.log 2) * (Fintype.card V : ℝ) * (Real.log (n : ℝ)) ^ 2 / (D : ℝ) := by
    dsimp only [c_step]
    field_simp [hDpos.ne', hlog2_pos.ne']
  refine ⟨Z, hZsub, hZrob, le_trans hM0 hZnum, ?_⟩
  have h1 :
      (f : ℝ) * ((numComponents (deleteVerts K Z) : ℝ) -
        (numComponents (deleteVerts K Z₀) : ℝ)) ≤
      (f : ℝ) * ((numComponents (deleteVerts K Z) : ℝ) - 1) := by
    nlinarith
  have h2 :
      c_step * (graphPotential (deleteVerts K Z₀) - graphPotential (deleteVerts K Z)) ≤
        c_step * ((Fintype.card V : ℝ) * Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc_nonneg
  linarith

/-- **Potential Robust-Diameter Decomposition (Lemma 1(1)):**
For any finite graph `K` on at most `n ≥ 5` vertices, any `Z₀` with `deleteVerts K Z₀` nonempty,
and `D ≥ 30 ln n ln ln n`, there exists `Z ⊇ Z₀` whose surviving components are `(D, f)`-robust
with `|Z| ≤ |Z₀| + f (M - 1) + 12 ln n ln ln n / D · |V|`. -/
theorem exists_robust_decomp_potential {V : Type*} [Fintype V] (K : SimpleGraph V)
    (Z₀ : Finset V) (n D f : ℕ)
    (hn : 5 ≤ n) (hcard : Fintype.card V ≤ n)
    (hne : Nonempty {v : V // v ∉ Z₀})
    (hD : 30 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (D : ℝ)) :
    ∃ Z : Finset V,
      Z₀ ⊆ Z ∧
      (∀ C : (deleteVerts K Z).ConnectedComponent, IsRobust C.toSimpleGraph D f) ∧
      1 ≤ numComponents (deleteVerts K Z) ∧
      (Z.card : ℝ) ≤ (Z₀.card : ℝ) +
        (f : ℝ) * ((numComponents (deleteVerts K Z) : ℝ) - 1) +
        12 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / (D : ℝ) * (Fintype.card V : ℝ) := by
  classical
  have hD15 : 15 ≤ D := fifteen_le_of_thirty_log_log hn hD
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hlogn_gt : (3 / 2 : ℝ) < Real.log (n : ℝ) := log_gt_three_halves_of_five_le hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hloglog_ge : (1 / 3 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := third_le_log_log_of_five_le hn
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  let c_step : ℝ := 12 * Real.log (Real.log (n : ℝ)) / (D : ℝ)
  have hc_nonneg : 0 ≤ c_step := by positivity
  obtain ⟨Z, hZsub, hZrob, hZnum, hZcost⟩ :=
    exists_robust_decomp_of_step K Z₀ D f c_step hne (fun Z₁ _ C₀ hnotC0 => by
      let _ : Fintype C₀ := Fintype.ofFinite _
      let J := C₀.toSimpleGraph
      have hJcard : Fintype.card C₀ ≤ n := by
        have h1 : Fintype.card C₀ = compCard C₀ := (compCard_eq_fintype_card C₀).symm
        have h2 : compCard C₀ ≤ Fintype.card {v : V // v ∉ Z₁} := compCard_le_card C₀
        have h3 : Fintype.card {v : V // v ∉ Z₁} ≤ Fintype.card V := Fintype.card_subtype_le _
        omega
      have hcomp_pot :
          compPotential C₀ = (Fintype.card C₀ : ℝ) * Real.log (Fintype.card C₀ : ℝ) := by
        unfold compPotential
        rw [compCard_eq_fintype_card]
      rcases not_isRobust_cases hnotC0 with ⟨F, hF, h2⟩ | ⟨F, hF, hconn, u, v, hdist⟩
      · refine ⟨F, h2, ?_⟩
        have hle := graphPotential_deleteVerts_le_self J F
        have hFR : (F.card : ℝ) ≤ (f : ℝ) := by exact_mod_cast hF
        rw [hcomp_pot]
        nlinarith
      · let H := deleteVerts J F
        have hconnH : H.Connected := hconn
        have hdistH : D < H.dist u v := hdist
        set r : ℕ := D / 2
        have hr_pos : 0 < r := by omega
        have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
        have hr_ge : (D : ℝ) / 3 ≤ (r : ℝ) := third_le_half_div (by omega)
        have h2r_lt : 2 * r < H.dist u v := by omega
        have hdisj := disjoint_closedBall_of_dist hconnH h2r_lt
        have hsum_balls :
            (closedBall H u r).card + (closedBall H v r).card ≤ Fintype.card C₀ := by
          have h1 : (closedBall H u r).card + (closedBall H v r).card ≤
              Fintype.card {x : C₀ // x ∉ F} := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact Finset.card_le_univ _
          exact le_trans h1 (Fintype.card_subtype_le _)
        have hpick : ∃ x y : {x : C₀ // x ∉ F},
            2 * r < H.dist x y ∧ 2 * (closedBall H x r).card ≤ Fintype.card C₀ := by
          by_cases hle : (closedBall H u r).card ≤ (closedBall H v r).card
          · exact ⟨u, v, h2r_lt, by omega⟩
          · exact ⟨v, u, by rw [SimpleGraph.dist_comm]; exact h2r_lt, by omega⟩
        rcases hpick with ⟨x, y, hxy_dist, hsmall_r⟩
        let a : ℕ → ℕ := fun k => (closedBall H x k).card
        have ha0 : a 0 = 1 := closedBall_zero_card hconnH x
        let mJ : ℕ := Fintype.card C₀
        have hmJ_ge2 : 2 ≤ mJ := by
          have := closedBall_card_pos H x r
          omega
        have hmJ_pos : (0 : ℝ) < (mJ : ℝ) := by exact_mod_cast (show 0 < mJ by omega)
        let xv : ℕ → ℝ := fun k => Real.log ((mJ : ℝ) / (a k : ℝ))
        let α : ℝ := 2 * Real.log (Real.log (n : ℝ)) / (r : ℝ)
        have hα_pos : 0 < α := by positivity
        have hα_logn : α * Real.log (n : ℝ) ≤ 1 / 5 := by
          have hprod_pos : 0 < Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
            mul_pos hlogn_pos hloglog_pos
          have h1 : 2 * Real.log (Real.log (n : ℝ)) * Real.log (n : ℝ) / (r : ℝ) ≤
              6 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / (D : ℝ) := by
            rw [div_le_div_iff₀ hrR_pos hDpos]
            nlinarith [mul_comm (Real.log (n : ℝ)) (Real.log (Real.log (n : ℝ)))]
          have h2 : 6 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / (D : ℝ) ≤ 1 / 5 := by
            rw [div_le_div_iff₀ hDpos (by norm_num)]
            linarith
          have hαeq : α * Real.log (n : ℝ) =
              2 * Real.log (Real.log (n : ℝ)) * Real.log (n : ℝ) / (r : ℝ) := by
            dsimp only [α]; ring
          linarith
        have hα_lt1 : α < 1 := by nlinarith
        have hx0_eq : xv 0 = Real.log (mJ : ℝ) := by
          simp [xv, ha0]
        have hx0_nonneg : 0 ≤ xv 0 := by
          rw [hx0_eq]
          exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ mJ by omega))
        have hx0_le : xv 0 ≤ Real.log (n : ℝ) := by
          rw [hx0_eq]
          exact Real.log_le_log hmJ_pos (by exact_mod_cast hJcard)
        have hxr_ge : Real.log 2 ≤ xv r := by
          refine Real.log_le_log (by norm_num) ?_
          have har_pos : (0 : ℝ) < (a r : ℝ) := by exact_mod_cast closedBall_card_pos H x r
          rw [le_div_iff₀ har_pos]
          exact_mod_cast hsmall_r
        have hbound_decay : Real.exp (-((r : ℝ) * α)) * xv 0 ≤ xv r := by
          have hrα : (r : ℝ) * α = 2 * Real.log (Real.log (n : ℝ)) := by
            dsimp only [α]
            field_simp [hrR_pos.ne']
          have hexp_eq : Real.exp (-((r : ℝ) * α)) = (Real.log (n : ℝ) ^ 2)⁻¹ := by
            rw [hrα, Real.exp_neg, show (2 : ℝ) * Real.log (Real.log (n : ℝ)) =
                ((2 : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)) by norm_num,
              Real.exp_nat_mul, Real.exp_log hlogn_pos]
          have hinv_lt : 1 / Real.log (n : ℝ) < Real.log 2 := inv_log_lt_log_two_of_five_le hn
          rw [hexp_eq]
          have h1 : (Real.log (n : ℝ) ^ 2)⁻¹ * xv 0 ≤ (Real.log (n : ℝ) ^ 2)⁻¹ * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_left hx0_le (by positivity)
          have h2 : (Real.log (n : ℝ) ^ 2)⁻¹ * Real.log (n : ℝ) = 1 / Real.log (n : ℝ) := by
            field_simp [hlogn_pos.ne']
          linarith
        obtain ⟨j, hjr, hdrop_x⟩ :=
          exists_log_drop_le_of_decay hr_pos hα_lt1 hx0_nonneg hbound_decay
        let B := closedBall H x j
        let L := closedBall H x (j + 1) \ B
        have hBsub : B ⊆ closedBall H x (j + 1) := closedBall_mono H x (Nat.le_succ j)
        have hBpos_nat : 0 < B.card := closedBall_card_pos H x j
        have ha1_pos_nat : 0 < a (j + 1) := closedBall_card_pos H x (j + 1)
        have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hBpos_nat
        have ha1_pos : (0 : ℝ) < (a (j + 1) : ℝ) := by exact_mod_cast ha1_pos_nat
        have hB_le_a1 : (B.card : ℝ) ≤ (a (j + 1) : ℝ) := by
          exact_mod_cast Finset.card_le_card hBsub
        have hdiff_eq : xv j - xv (j + 1) = Real.log ((a (j + 1) : ℝ) / (B.card : ℝ)) := by
          dsimp only [xv, B, a]
          rw [Real.log_div hmJ_pos.ne' hBpos.ne', Real.log_div hmJ_pos.ne' ha1_pos.ne',
            Real.log_div ha1_pos.ne' hBpos.ne']
          ring
        have hdiff_nonneg : 0 ≤ xv j - xv (j + 1) := by
          rw [hdiff_eq]
          exact Real.log_nonneg ((one_le_div hBpos).mpr hB_le_a1)
        have hxj_le : xv j ≤ Real.log (n : ℝ) := by
          have h1 : xv j ≤ xv 0 := by
            dsimp only [xv]
            refine Real.log_le_log (div_pos hmJ_pos hBpos) ?_
            rw [ha0, Nat.cast_one, div_one]
            exact div_le_self hmJ_pos.le (by exact_mod_cast hBpos_nat)
          exact le_trans h1 hx0_le
        have hdiff_half : xv j - xv (j + 1) ≤ 1 / 2 := by
          have : α * xv j ≤ α * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hxj_le hα_pos.le
          linarith
        have hLcard_nat : L.card + B.card = a (j + 1) :=
          Finset.card_sdiff_add_card_eq_card hBsub
        have hLcard_R : (L.card : ℝ) = (a (j + 1) : ℝ) - (B.card : ℝ) := by
          have h : (L.card : ℝ) + (B.card : ℝ) = (a (j + 1) : ℝ) := by exact_mod_cast hLcard_nat
          linarith
        have hL_bound : (L.card : ℝ) ≤ 2 * α * ((B.card : ℝ) * xv j) := by
          have hexp := exp_sub_one_le_two_mul hdiff_nonneg hdiff_half
          rw [hdiff_eq, Real.exp_log (div_pos ha1_pos hBpos)] at hexp
          have hratio_le : (a (j + 1) : ℝ) / (B.card : ℝ) - 1 ≤ 2 * α * xv j := by
            linarith [hdiff_eq]
          have hmul := mul_le_mul_of_nonneg_right hratio_le hBpos.le
          have hlhs : ((a (j + 1) : ℝ) / (B.card : ℝ) - 1) * (B.card : ℝ) = (L.card : ℝ) := by
            rw [hLcard_R]; field_simp [hBpos.ne']
          linarith
        have h2α_le : 2 * α ≤ c_step := by
          dsimp only [α, c_step]
          have h1 : 2 * (2 * Real.log (Real.log (n : ℝ)) / (r : ℝ)) =
              4 * Real.log (Real.log (n : ℝ)) / (r : ℝ) := by ring
          rw [h1, div_le_div_iff₀ hrR_pos hDpos]
          nlinarith
        have hj_dist : j + 1 < H.dist x y := by omega
        obtain ⟨C_ball, hCcard, h2comp, _⟩ := ball_layer_isolation hconnH hj_dist
        let S : Finset C₀ := F ∪ L.image Subtype.val
        let iso := (deleteVertsDeleteIso J F L).symm
        have h2S : 2 ≤ numComponents (deleteVerts J S) := by
          rw [numComponents_congr iso]; exact h2comp
        let C_ball_S : (deleteVerts J S).ConnectedComponent :=
          iso.symm.connectedComponentEquiv C_ball
        have hC_ball_S_card : compCard C_ball_S = B.card := by
          rw [← hCcard]
          unfold compCard
          exact (Nat.card_congr (ConnectedComponent.isoEquivSupp iso.symm C_ball)).symm
        have hB_le_r : B.card ≤ (closedBall H x r).card :=
          Finset.card_le_card (closedBall_mono H x (Nat.le_of_lt hjr))
        have hsmall_S : 2 * compCard C_ball_S ≤ Fintype.card C₀ := by
          rw [hC_ball_S_card]; omega
        have hdrop := potential_drop_of_small_component C_ball_S hsmall_S
        have hBxj_nonneg : 0 ≤ (B.card : ℝ) * xv j := by
          have hle_mJ : (B.card : ℝ) ≤ (mJ : ℝ) := by exact_mod_cast (show B.card ≤ mJ by omega)
          exact mul_nonneg hBpos.le (Real.log_nonneg ((one_le_div hBpos).mpr hle_mJ))
        have hS_card_le : S.card ≤ f + L.card := by
          calc S.card ≤ F.card + (L.image Subtype.val).card := Finset.card_union_le _ _
            _ ≤ f + L.card := Nat.add_le_add hF Finset.card_image_le
        refine ⟨S, h2S, ?_⟩
        have hS_card_R : (S.card : ℝ) ≤ (f : ℝ) + (L.card : ℝ) := by exact_mod_cast hS_card_le
        have hdrop' : (B.card : ℝ) * xv j ≤
            compPotential C₀ - graphPotential (deleteVerts J S) := by
          rw [hcomp_pot]
          simpa [xv, a, mJ, B, hC_ball_S_card] using hdrop
        have hL_cstep :
            (L.card : ℝ) ≤ c_step * (compPotential C₀ - graphPotential (deleteVerts J S)) := by
          calc (L.card : ℝ) ≤ 2 * α * ((B.card : ℝ) * xv j) := hL_bound
            _ ≤ c_step * ((B.card : ℝ) * xv j) := mul_le_mul_of_nonneg_right h2α_le hBxj_nonneg
            _ ≤ c_step * (compPotential C₀ - graphPotential (deleteVerts J S)) :=
                mul_le_mul_of_nonneg_left hdrop' hc_nonneg
        linarith)
  have hM0 : 1 ≤ numComponents (deleteVerts K Z₀) :=
    (one_le_numComponents_iff_nonempty _).mpr hne
  have hM0R : (1 : ℝ) ≤ (numComponents (deleteVerts K Z₀) : ℝ) := by exact_mod_cast hM0
  have hpotZ0 : graphPotential (deleteVerts K Z₀) ≤ (Fintype.card V : ℝ) * Real.log (n : ℝ) := by
    have hsub : Fintype.card {v : V // v ∉ Z₀} ≤ n := le_trans (Fintype.card_subtype_le _) hcard
    have h1 := graphPotential_le_card_mul_log (deleteVerts K Z₀) hsub
    have hcard_le : (Fintype.card {v : V // v ∉ Z₀} : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_subtype_le _
    exact le_trans h1 (mul_le_mul_of_nonneg_right hcard_le hlogn_pos.le)
  have hpotZ : 0 ≤ graphPotential (deleteVerts K Z) := graphPotential_nonneg _
  have hf0 : (0 : ℝ) ≤ (f : ℝ) := Nat.cast_nonneg f
  have hc_prod :
      c_step * ((Fintype.card V : ℝ) * Real.log (n : ℝ)) =
        12 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / (D : ℝ) * (Fintype.card V : ℝ) := by
    dsimp only [c_step]
    ring
  refine ⟨Z, hZsub, hZrob, le_trans hM0 hZnum, ?_⟩
  have h1 :
      (f : ℝ) * ((numComponents (deleteVerts K Z) : ℝ) -
        (numComponents (deleteVerts K Z₀) : ℝ)) ≤
      (f : ℝ) * ((numComponents (deleteVerts K Z) : ℝ) - 1) := by
    nlinarith
  have h2 :
      c_step * (graphPotential (deleteVerts K Z₀) - graphPotential (deleteVerts K Z)) ≤
        c_step * ((Fintype.card V : ℝ) * Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc_nonneg
  linarith

/-- **1-Shot Plain-Diameter Ball-Carving (Lemma 1(2)):**
For any finite graph `K` on at most `n ≥ 2` vertices, any `Z₀` with `deleteVerts K Z₀` nonempty,
and `D ≥ 8 ln n`, there exists `Z ⊇ Z₀` such that `deleteVerts K Z` is nonempty, every connected
component has diameter at most `D` (`IsRobust _ D 0`), and
`|Z| ≤ |Z₀| + 6 ln n / D · |V|`. -/
theorem exists_plain_diam_decomp {V : Type*} [Fintype V] (K : SimpleGraph V)
    (Z₀ : Finset V) (n D : ℕ)
    (hn : 2 ≤ n) (hcard : Fintype.card V ≤ n)
    (hne : Nonempty {v : V // v ∉ Z₀})
    (hD : 8 * Real.log (n : ℝ) ≤ (D : ℝ)) :
    ∃ Z : Finset V,
      Z₀ ⊆ Z ∧
      Nonempty {v : V // v ∉ Z} ∧
      (∀ C : (deleteVerts K Z).ConnectedComponent, IsRobust C.toSimpleGraph D 0) ∧
      (Z.card : ℝ) ≤ (Z₀.card : ℝ) +
        6 * Real.log (n : ℝ) / (D : ℝ) * (Fintype.card V : ℝ) := by
  classical
  have hD6 : 6 ≤ D := six_le_of_eight_log hn hD
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  set rate : ℝ := 6 * Real.log (n : ℝ) / (D : ℝ)
  have hrate_nonneg : 0 ≤ rate := by positivity
  suffices hmain : ∀ (b : ℕ) (Z₁ : Finset V),
      Z₀ ⊆ Z₁ →
      badDiamCard (deleteVerts K Z₁) D = b →
      Nonempty {v : V // v ∉ Z₁} →
      ∃ Z : Finset V,
        Z₁ ⊆ Z ∧
        Nonempty {v : V // v ∉ Z} ∧
        (∀ C : (deleteVerts K Z).ConnectedComponent, IsRobust C.toSimpleGraph D 0) ∧
        (Z.card : ℝ) ≤ (Z₁.card : ℝ) + rate * (b : ℝ) by
    obtain ⟨Z, hZsub, hZne, hZrob, hZcost⟩ :=
      hmain (badDiamCard (deleteVerts K Z₀) D) Z₀ (Subset.refl _) rfl hne
    have hbad_le : badDiamCard (deleteVerts K Z₀) D ≤ Fintype.card V :=
      le_trans (badDiamCard_le_card (deleteVerts K Z₀) D) (Fintype.card_subtype_le _)
    have hbad_leR : (badDiamCard (deleteVerts K Z₀) D : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hbad_le
    refine ⟨Z, hZsub, hZne, hZrob, ?_⟩
    have := mul_le_mul_of_nonneg_left hbad_leR hrate_nonneg
    linarith
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro Z₁ hsub hb hne₁
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · refine ⟨Z₁, Subset.refl _, hne₁, (badDiamCard_eq_zero_iff _ D).mp hb, by simp⟩
    · have hnotall : ¬ ∀ C : (deleteVerts K Z₁).ConnectedComponent, IsRobust C.toSimpleGraph D 0 :=
        fun hall => hbpos.ne' (hb.symm.trans ((badDiamCard_eq_zero_iff _ D).mpr hall))
      push Not at hnotall
      rcases hnotall with ⟨C₀, hnotC0⟩
      let _ : Fintype C₀ := Fintype.ofFinite _
      let J := C₀.toSimpleGraph
      have hconn : J.Connected := C₀.connected_toSimpleGraph
      have hJcard : Fintype.card C₀ ≤ n := by
        have h1 : Fintype.card C₀ = compCard C₀ := (compCard_eq_fintype_card C₀).symm
        have h2 : compCard C₀ ≤ Fintype.card {v : V // v ∉ Z₁} := compCard_le_card C₀
        have h3 : Fintype.card {v : V // v ∉ Z₁} ≤ Fintype.card V := Fintype.card_subtype_le _
        omega
      have hex_dist : ∃ u v : C₀, D < J.dist u v := by
        rw [isRobust_zero_iff_dist_le hconn] at hnotC0
        push Not at hnotC0
        exact hnotC0
      rcases hex_dist with ⟨u, v, huv_dist⟩
      set r : ℕ := D / 2
      have hr_pos : 0 < r := by omega
      have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
      have hr_ge : (D : ℝ) / 3 ≤ (r : ℝ) := third_le_half_div (by omega)
      let a : ℕ → ℕ := fun k => (closedBall J u k).card
      have har_le_n : a r ≤ n := le_trans (Finset.card_le_univ _) hJcard
      obtain ⟨j, hjr, hratio⟩ := exists_ratio_le_exp_of_bound hr_pos (by omega : 1 ≤ n)
        (closedBall_zero_card hconn u) har_le_n (fun k _ => closedBall_card_pos J u k)
      let B := closedBall J u j
      let L := closedBall J u (j + 1) \ B
      have hBsub : B ⊆ closedBall J u (j + 1) := closedBall_mono J u (Nat.le_succ j)
      have hLcard_nat : L.card + B.card = a (j + 1) :=
        Finset.card_sdiff_add_card_eq_card hBsub
      have hLcard_R : (L.card : ℝ) = (a (j + 1) : ℝ) - (B.card : ℝ) := by
        have h : (L.card : ℝ) + (B.card : ℝ) = (a (j + 1) : ℝ) := by exact_mod_cast hLcard_nat
        linarith
      have ht0 : 0 ≤ Real.log (n : ℝ) / (r : ℝ) := by positivity
      have ht_le : Real.log (n : ℝ) / (r : ℝ) ≤ 3 * Real.log (n : ℝ) / (D : ℝ) := by
        rw [div_le_div_iff₀ hrR_pos hDpos]
        nlinarith
      have ht_half : Real.log (n : ℝ) / (r : ℝ) ≤ 1 / 2 := by
        have : 3 * Real.log (n : ℝ) / (D : ℝ) ≤ 3 / 8 := by
          rw [div_le_div_iff₀ hDpos (by norm_num)]
          linarith
        linarith
      have hexp_le : Real.exp (Real.log (n : ℝ) / (r : ℝ)) - 1 ≤ rate := by
        have h1 := exp_sub_one_le_two_mul ht0 ht_half
        have h2 : 2 * (3 * Real.log (n : ℝ) / (D : ℝ)) = rate := by dsimp only [rate]; ring
        linarith
      have hBpos_nat : 0 < B.card := closedBall_card_pos J u j
      have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hBpos_nat
      have hL_bound : (L.card : ℝ) ≤ rate * (B.card : ℝ) := by
        have hdiv : (a (j + 1) : ℝ) ≤ Real.exp (Real.log (n : ℝ) / (r : ℝ)) * (B.card : ℝ) := by
          have := (div_le_iff₀ hBpos).mp hratio
          simpa [B, a] using this
        nlinarith
      have hj_dist : j + 1 < J.dist u v := by omega
      obtain ⟨C_ball, hCcard, h2comp, hCrob_2j⟩ := ball_layer_isolation hconn hj_dist
      have hCrob_D : IsRobust C_ball.toSimpleGraph D 0 := by
        intro F hF x₁ x₂
        obtain ⟨p, hp, hlen⟩ := hCrob_2j F hF x₁ x₂
        exact ⟨p, hp, le_trans hlen (by omega)⟩
      -- Bound `badDiamCard (deleteVerts J L) D` by excluding the good component `C_ball`
      have hbad_JL : badDiamCard (deleteVerts J L) D + B.card ≤ compCard C₀ := by
        let _ : Fintype (deleteVerts J L).ConnectedComponent := Fintype.ofFinite _
        rw [badDiamCard_eq]
        have hsub_erase :
            Finset.univ.filter
                (fun C : (deleteVerts J L).ConnectedComponent => ¬ IsRobust C.toSimpleGraph D 0) ⊆
              Finset.univ.erase C_ball := by
          intro C hC
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ C⟩
          rintro rfl
          exact (Finset.mem_filter.mp hC).2 hCrob_D
        have h1 :
            ∑ C ∈ Finset.univ.filter
                (fun C : (deleteVerts J L).ConnectedComponent => ¬ IsRobust C.toSimpleGraph D 0),
                compCard C ≤
              ∑ C ∈ Finset.univ.erase C_ball, compCard C :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_erase fun _ _ _ => Nat.zero_le _
        have h2 :
            B.card + ∑ C ∈ Finset.univ.erase C_ball, compCard C =
              Fintype.card {x : C₀ // x ∉ L} := by
          rw [← hCcard, ← sum_compCard (deleteVerts J L),
            Finset.add_sum_erase _ _ (Finset.mem_univ C_ball)]
        have h3 : Fintype.card {x : C₀ // x ∉ L} ≤ compCard C₀ := by
          rw [compCard_eq_fintype_card]
          exact Fintype.card_subtype_le _
        omega
      let L' : Finset V := L.image (fun x : C₀ => x.1.1)
      let Z₂ : Finset V := Z₁ ∪ L'
      have hinv := split_component_invariants K Z₁ C₀ L D
      have hdisj : Disjoint Z₁ L' := hinv.1
      have hL'card : L'.card = L.card := hinv.2.1
      have hnum :
          numComponents (deleteVerts K Z₂) + 1 =
            numComponents (deleteVerts K Z₁) + numComponents (deleteVerts J L) := hinv.2.2.1
      have hbad_eq :
          badDiamCard (deleteVerts K Z₂) D + compCard C₀ =
            badDiamCard (deleteVerts K Z₁) D + badDiamCard (deleteVerts J L) D :=
        hinv.2.2.2.2 hnotC0
      have h2comp' : 2 ≤ numComponents (deleteVerts J L) := h2comp
      have hbad_drop : badDiamCard (deleteVerts K Z₂) D + B.card ≤ b := by omega
      have hbad_lt : badDiamCard (deleteVerts K Z₂) D < b := by omega
      have hne₂ : Nonempty {v : V // v ∉ Z₂} := by
        rw [← one_le_numComponents_iff_nonempty (deleteVerts K Z₂)]
        have hpos1 : 1 ≤ numComponents (deleteVerts K Z₁) :=
          (one_le_numComponents_iff_nonempty _).mpr hne₁
        omega
      obtain ⟨Z, hZsub, hZne, hZrob, hZcost⟩ :=
        ih (badDiamCard (deleteVerts K Z₂) D) hbad_lt Z₂
          (Subset.trans hsub Finset.subset_union_left) rfl hne₂
      have hZ₂_card : Z₂.card = Z₁.card + L.card := by
        rw [Finset.card_union_of_disjoint hdisj, hL'card]
      have hZ₂_cardR : (Z₂.card : ℝ) = (Z₁.card : ℝ) + (L.card : ℝ) := by exact_mod_cast hZ₂_card
      have hbad_dropR : (badDiamCard (deleteVerts K Z₂) D : ℝ) + (B.card : ℝ) ≤ (b : ℝ) := by
        exact_mod_cast hbad_drop
      refine ⟨Z, Subset.trans Finset.subset_union_left hZsub, hZne, hZrob, ?_⟩
      nlinarith

/-- **Toughness Consequences of a Robust-Diameter Decomposition:**
Given a `T`-tough graph `K`, `f < T`, `M = numComponents (deleteVerts K Z) ≥ 1`, and a deletion
bound `|Z| ≤ |Z₀| + f (M - 1) + C_layer`, bounds both `M` and `|Z|` uniformly across `M = 1`
and `M ≥ 2`. -/
theorem robust_decomp_tough_bounds {V : Type*} {K : SimpleGraph V} {T C_layer : ℝ}
    {Z₀ Z : Finset V} {f : ℕ}
    (hT : IsTough K T) (hfT : (f : ℝ) < T)
    (hM : 1 ≤ numComponents (deleteVerts K Z))
    (hZ : (Z.card : ℝ) ≤
      (Z₀.card : ℝ) + (f : ℝ) * ((numComponents (deleteVerts K Z) : ℝ) - 1) + C_layer) :
    (2 ≤ numComponents (deleteVerts K Z) →
      (T - (f : ℝ)) * (numComponents (deleteVerts K Z) : ℝ) ≤ (Z₀.card : ℝ) + C_layer) ∧
    (numComponents (deleteVerts K Z) : ℝ) ≤
      max 1 (((Z₀.card : ℝ) + C_layer) / (T - (f : ℝ))) ∧
    (Z.card : ℝ) ≤
      (Z₀.card : ℝ) + C_layer + (f : ℝ) * ((Z₀.card : ℝ) + C_layer) / (T - (f : ℝ)) := by
  have hTf : 0 < T - (f : ℝ) := by linarith
  have hf0 : (0 : ℝ) ≤ (f : ℝ) := Nat.cast_nonneg f
  have hpart1 : 2 ≤ numComponents (deleteVerts K Z) →
      (T - (f : ℝ)) * (numComponents (deleteVerts K Z) : ℝ) ≤ (Z₀.card : ℝ) + C_layer := by
    intro h2
    have htough := hT Z h2
    linarith
  refine ⟨hpart1, ?_, ?_⟩
  · by_cases h2 : 2 ≤ numComponents (deleteVerts K Z)
    · have hle : (numComponents (deleteVerts K Z) : ℝ) ≤
          ((Z₀.card : ℝ) + C_layer) / (T - (f : ℝ)) := by
        rw [le_div_iff₀ hTf]
        linarith [hpart1 h2]
      exact le_trans hle (le_max_right _ _)
    · have hM1 : numComponents (deleteVerts K Z) = 1 := by omega
      rw [hM1, Nat.cast_one]
      exact le_max_left _ _
  · by_cases h2 : 2 ≤ numComponents (deleteVerts K Z)
    · have hMle : (numComponents (deleteVerts K Z) : ℝ) ≤
          ((Z₀.card : ℝ) + C_layer) / (T - (f : ℝ)) := by
        rw [le_div_iff₀ hTf]
        linarith [hpart1 h2]
      have hfM :
          (f : ℝ) * ((numComponents (deleteVerts K Z) : ℝ) - 1) ≤
            (f : ℝ) * (((Z₀.card : ℝ) + C_layer) / (T - (f : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hf0
      rw [mul_div_assoc'] at hfM
      linarith
    · have hM1 : numComponents (deleteVerts K Z) = 1 := by omega
      rw [hM1, Nat.cast_one, sub_self, mul_zero, add_zero] at hZ
      have hnonneg : 0 ≤ (Z₀.card : ℝ) + C_layer := le_trans (Nat.cast_nonneg Z.card) hZ
      have hterm : 0 ≤ (f : ℝ) * ((Z₀.card : ℝ) + C_layer) / (T - (f : ℝ)) :=
        div_nonneg (mul_nonneg hf0 hnonneg) hTf.le
      linarith

end MainTheorems

end SubSqrtToughness
