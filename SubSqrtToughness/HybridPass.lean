import Mathlib.Analysis.SpecialFunctions.Log.Base
import SubSqrtToughness.Defs
import SubSqrtToughness.CoreDecomp
import SubSqrtToughness.ReflectionCore
import SubSqrtToughness.HybridSwitch

/-!
# Deterministic Single-Pool Hybrid Pass (Lemma 4.3)

Formalizes **Lemma 4.3 (`exists_hybrid_pass`)** of Section 4.2 of the paper for `SubSqrtToughness`:

1. **Elementary analytic, log, and graph helpers:**
   `exists_max_indepSet_subset`, `n_lt_four_pow_ceil_two_logb`, `D_bounds_of_ge_120_log`,
   `exists_cluster_path_H`, `disjoint_inter_W_of_disjoint_Wroute`.
2. **Same-cluster two-neighbor multi-path absorber:**
   `multiPathAbsorber_of_forward_swap`, `multiPathAbsorber_of_same_cluster_two_nbrs`.
3. **Admissible hybrid supports, persistent state, greedy round, and `r`-round iteration (Claim 1):**
   `IsAdmissibleHybrid`, `HybridState`, `ValidState`, `acceptOne_valid`, `fillRoot`,
   `hybrid_round_list`, `hybrid_round`, `hybrid_pass_iterate`.
4. **Single-round failure bound (Claim 2):**
   `comp_diam_of_deleteVerts`, `comp_count_bound_of_tough`, `auxBipGraph`,
   `contra_of_dense_aux_core`, `hybrid_pass_round_failure_bound`.
5. **Main theorem (`exists_hybrid_pass`):**
   Produces the partition `B = G_out ⊔ B_out` and `m` multi-path absorbers per root `w ∈ G_out`
   satisfying (a)--(d) of Lemma 4.3.
-/

namespace SubSqrtToughness

open SimpleGraph Finset

universe u

/-! ## 1. Elementary Real, Log, and Graph Helpers -/

section Helpers

/-- Extract an independent set `I ⊆ S` of `G` achieving `|I| = α(G[S])`. -/
private lemma exists_max_indepSet_subset {V : Type*} [Finite V] (G : SimpleGraph V) (S : Finset V) :
    ∃ I : Finset V, I ⊆ S ∧ IsIndepSet G I ∧ I.card = indepNum (G.induce (S : Set V)) := by
  obtain ⟨I₀, hI₀, hcard⟩ := exists_max_indepSet (G.induce (S : Set V))
  let I : Finset V := I₀.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨I, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
    exact u.2
  · rw [isIndepSet_iff] at hI₀ ⊢
    intro u hu v hv
    rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
    rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
    exact hI₀ u' hu' v' hv'
  · rw [Finset.card_map, hcard]

/-- For `n ≥ 5` and `r = ⌈2 log₂ n⌉`, we have `1 ≤ r` and `n < 4 ^ r`. -/
private lemma n_lt_four_pow_ceil_two_logb {n : ℕ} (hn : 5 ≤ n) :
    let r : ℕ := Nat.ceil (2 * Real.logb 2 (n : ℝ))
    1 ≤ r ∧ n < 4 ^ r := by
  intro r
  have hlogn : (1.6094 : ℝ) < Real.log (n : ℝ) := log_gt_of_five_le hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogb_eq : Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 := rfl
  have hlogb_pos : 0 < 2 * Real.logb 2 (n : ℝ) := by
    rw [hlogb_eq]; positivity
  have hr_ceil : 2 * Real.logb 2 (n : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_pos : 0 < r := by
    have hrR : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le hlogb_pos hr_ceil
    exact_mod_cast hrR
  have hmul : 2 * Real.log (n : ℝ) ≤ (r : ℝ) * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right hr_ceil hlog2_pos.le
    rw [hlogb_eq] at h1
    have hsimp : 2 * (Real.log (n : ℝ) / Real.log 2) * Real.log 2 = 2 * Real.log (n : ℝ) := by
      field_simp [hlog2_pos.ne']
    linarith
  have hlog_pow : Real.log ((n : ℝ) ^ 2) ≤ Real.log ((2 : ℝ) ^ r) := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    exact hmul
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hn2_leR : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ r :=
    (Real.log_le_log_iff hn2_pos h2r_pos).mp hlog_pow
  have hn2_le : n ^ 2 ≤ 2 ^ r := by exact_mod_cast hn2_leR
  have h2_le_4 : 2 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by omega) r
  have hn_lt_n2 : n < n ^ 2 := by nlinarith
  exact ⟨hr_pos, lt_of_lt_of_le hn_lt_n2 (le_trans hn2_le h2_le_4)⟩

/-- Elementary diameter bounds for `n ≥ 5` and `120 ln n ≤ D`. -/
private lemma D_bounds_of_ge_120_log {n D : ℕ} (hn : 5 ≤ n)
    (hD : (120 : ℝ) * Real.log (n : ℝ) ≤ (D : ℝ)) :
    0 < Real.log (n : ℝ) ∧
    1 ≤ D ∧
    (40 : ℝ) * Real.log (n : ℝ) ≤ (D : ℝ) ∧
    60 * Real.log (n : ℝ) / (D : ℝ) ≤ 1 / 2 := by
  have hlogn : (1.6094 : ℝ) < Real.log (n : ℝ) := log_gt_of_five_le hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hD_gt1 : (1 : ℝ) < (D : ℝ) := by linarith
  have hD_ge1 : 1 ≤ D := by
    have : 1 < D := by exact_mod_cast hD_gt1
    omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  refine ⟨hlogn_pos, hD_ge1, by linarith, ?_⟩
  rw [div_le_iff₀ hD_pos]
  linarith

/-- Extract a simple path of length `≤ D` in `H` inside a bounded-diameter cluster `C`. -/
private lemma exists_cluster_path_H {V : Type*} {H : SimpleGraph V} {D : ℕ} {C : Finset V}
    (hdiam : ∀ a b : {x : V // x ∈ C},
      ∃ p : (H.induce (C : Set V)).Walk a b, p.IsPath ∧ p.length ≤ D)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    ∃ p : H.Walk u v, p.IsPath ∧ p.length ≤ D ∧ ∀ z ∈ p.support, z ∈ C := by
  obtain ⟨p, hp, hplen⟩ := hdiam ⟨u, hu⟩ ⟨v, hv⟩
  let emb : H.induce (C : Set V) ↪g H := Embedding.induce (C : Set V)
  have heu : emb.toHom ⟨u, hu⟩ = u := rfl
  have hev : emb.toHom ⟨v, hv⟩ = v := rfl
  let q : H.Walk u v := (p.map emb.toHom).copy heu hev
  refine ⟨q, isPath_copy_of_isPath (hp.map emb.injective) heu hev, ?_, fun z hz => ?_⟩
  · dsimp only [q]; rw [Walk.length_copy, Walk.length_map]; exact hplen
  · dsimp only [q] at hz
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨y, _, rfl⟩
    exact y.2

/-- Disjoint routing parts with private `W_abs` absorbers on `U_good` imply disjoint `W` parts. -/
private lemma disjoint_inter_W_of_disjoint_Wroute {V : Type*} [DecidableEq V]
    {W_route W_abs U_good : Finset V} {A : V → Finset V}
    (hA_disj : ∀ u ∈ U_good, ∀ v ∈ U_good, u ≠ v → Disjoint (A u) (A v))
    {S₁ S₂ U₁ U₂ : Finset V}
    (hsub₁ : S₁ ∩ W_route ⊆ U_good) (hsub₂ : S₂ ∩ W_route ⊆ U_good)
    (hU₁ : U₁ ⊆ S₁ ∩ W_route) (hU₂ : U₂ ⊆ S₂ ∩ W_route)
    (hWabs₁ : S₁ ∩ W_abs = U₁.biUnion A) (hWabs₂ : S₂ ∩ W_abs = U₂.biUnion A)
    (hdisj_route : Disjoint (S₁ ∩ W_route) (S₂ ∩ W_route)) :
    Disjoint (S₁ ∩ (W_route ∪ W_abs)) (S₂ ∩ (W_route ∪ W_abs)) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rcases Finset.mem_inter.mp hz₁ with ⟨hzS₁, hzW⟩
  rcases Finset.mem_inter.mp hz₂ with ⟨hzS₂, _⟩
  rcases Finset.mem_union.mp hzW with hzR | hzA
  · exact Finset.disjoint_left.mp hdisj_route
      (Finset.mem_inter.mpr ⟨hzS₁, hzR⟩) (Finset.mem_inter.mpr ⟨hzS₂, hzR⟩)
  · have h1 : z ∈ U₁.biUnion A := hWabs₁ ▸ Finset.mem_inter.mpr ⟨hzS₁, hzA⟩
    have h2 : z ∈ U₂.biUnion A := hWabs₂ ▸ Finset.mem_inter.mpr ⟨hzS₂, hzA⟩
    rcases Finset.mem_biUnion.mp h1 with ⟨v₁, hv₁, hzv₁⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨v₂, hv₂, hzv₂⟩
    have hne : v₁ ≠ v₂ := fun hEq =>
      Finset.disjoint_left.mp hdisj_route (hU₁ hv₁) (hEq ▸ hU₂ hv₂)
    exact Finset.disjoint_left.mp
      (hA_disj v₁ (hsub₁ (hU₁ hv₁)) v₂ (hsub₂ (hU₂ hv₂)) hne) hzv₁ hzv₂

end Helpers

/-! ## 2. Same-Cluster Two-Neighbor Multi-Path Absorber (Helper 1) -/

section SameClusterAbsorber

/-- Forward `AbsorberPathPair` extracted from a simple `Absorber H v S`. -/
private noncomputable def forwardAbsorberPair {V : Type*} {H : SimpleGraph V} {v : V} {S : Finset V}
    (h : Absorber H v S) : AbsorberPathPair H :=
  let a := h.2.choose
  let ha := h.2.choose_spec
  let b := ha.choose
  let hb := ha.choose_spec
  let hab := hb.2.2.1
  let Pbase := hb.2.2.2.1.choose
  let hPbase := hb.2.2.2.1.choose_spec
  let Pabs := hb.2.2.2.2.choose
  let hPabs := hb.2.2.2.2.choose_spec
  ⟨a, b, hab, Pbase, Pabs, hPbase.1, hPabs.1⟩

private lemma forwardAbsorberPair_base {V : Type*} {H : SimpleGraph V} {v : V} {S : Finset V}
    (h : Absorber H v S) (x : V) :
    x ∈ (forwardAbsorberPair h).base.support ↔ x ∈ S :=
  h.2.choose_spec.choose_spec.2.2.2.1.choose_spec.2 x

private lemma forwardAbsorberPair_abs {V : Type*} {H : SimpleGraph V} {v : V} {S : Finset V}
    (h : Absorber H v S) (x : V) :
    x ∈ (forwardAbsorberPair h).abs.support ↔ x = v ∨ x ∈ S :=
  h.2.choose_spec.choose_spec.2.2.2.2.choose_spec.2 x

/-- Forward-only multi-path absorber assembly: combines a main path pair spanning
`(V_fixed ∪ U_swap, {w} ∪ V_fixed)` with forward private absorbers on `U_swap`. -/
private lemma multiPathAbsorber_of_forward_swap {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {w : V} {V_fixed U_swap W_abs : Finset V}
    (hw_fixed : w ∉ V_fixed) (hw_swap : w ∉ U_swap) (hw_W : w ∉ W_abs)
    (hdisj_fs : Disjoint V_fixed U_swap)
    (hdisj_fW : Disjoint V_fixed W_abs)
    (hdisj_sW : Disjoint U_swap W_abs)
    (A : V → Finset V)
    (hA_abs : ∀ v ∈ U_swap, Absorber H v (A v))
    (hA_sub : ∀ v ∈ U_swap, A v ⊆ W_abs)
    (hA_disj : ∀ u ∈ U_swap, ∀ v ∈ U_swap, u ≠ v → Disjoint (A u) (A v))
    (mainPair : AbsorberPathPair H)
    (hmain_base : ∀ x, x ∈ mainPair.base.support ↔ x ∈ V_fixed ∨ x ∈ U_swap)
    (hmain_abs : ∀ x, x ∈ mainPair.abs.support ↔ x = w ∨ x ∈ V_fixed) :
    MultiPathAbsorber H w (V_fixed ∪ U_swap ∪ U_swap.biUnion A) := by
  classical
  have hwS : w ∉ V_fixed ∪ U_swap ∪ U_swap.biUnion A := by
    intro hmem
    simp only [Finset.mem_union, Finset.mem_biUnion] at hmem
    rcases hmem with (hf | hs) | ⟨v, hv, hvA⟩
    · exact hw_fixed hf
    · exact hw_swap hs
    · exact hw_W (hA_sub v hv hvA)
  let pairOf : {v : V // v ∈ U_swap} → AbsorberPathPair H :=
    fun v => forwardAbsorberPair (hA_abs v.1 v.2)
  let L : List {v : V // v ∈ U_swap} := U_swap.attach.toList
  have hL_nd : L.Nodup := Finset.nodup_toList _
  have hL_mem : ∀ v : {x : V // x ∈ U_swap}, v ∈ L := fun v => by simp [L]
  refine ⟨hwS, mainPair :: L.map pairOf, ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_cons, List.pairwise_map]
    refine ⟨?_, ?_⟩
    · intro q hq x hxm hxq
      rcases List.mem_map.mp hq with ⟨v, _, rfl⟩
      have hxW := hA_sub v.1 v.2 ((forwardAbsorberPair_base _ x).mp hxq)
      exact ((hmain_base x).mp hxm).elim
        (fun hf => Finset.disjoint_left.mp hdisj_fW hf hxW)
        (fun hs => Finset.disjoint_left.mp hdisj_sW hs hxW)
    · refine hL_nd.imp fun {v₁ v₂} hne x hx1 hx2 =>
        Finset.disjoint_left.mp
          (hA_disj v₁.1 v₁.2 v₂.1 v₂.2 (fun h => hne (Subtype.ext h)))
          ((forwardAbsorberPair_base _ x).mp hx1) ((forwardAbsorberPair_base _ x).mp hx2)
  · rw [List.pairwise_cons, List.pairwise_map]
    refine ⟨?_, ?_⟩
    · intro q hq x hxm hxq
      rcases List.mem_map.mp hq with ⟨v, _, rfl⟩
      have hx_in := (hmain_abs x).mp hxm
      rcases (forwardAbsorberPair_abs _ x).mp hxq with rfl | hxA
      · exact hx_in.elim (fun hw => hw_swap (hw ▸ v.2))
          (fun hf => Finset.disjoint_left.mp hdisj_fs hf v.2)
      · have hxW := hA_sub v.1 v.2 hxA
        exact hx_in.elim (fun hw => hw_W (hw ▸ hxW))
          (fun hf => Finset.disjoint_left.mp hdisj_fW hf hxW)
    · refine hL_nd.imp fun {v₁ v₂} hne x hx1 hx2 => ?_
      have hval_ne : v₁.1 ≠ v₂.1 := fun h => hne (Subtype.ext h)
      rcases (forwardAbsorberPair_abs _ x).mp hx1 with h1 | hxA1 <;>
        rcases (forwardAbsorberPair_abs _ x).mp hx2 with h2 | hxA2
      · exact hval_ne (h1.symm.trans h2)
      · exact Finset.disjoint_left.mp hdisj_sW v₁.2 (hA_sub v₂.1 v₂.2 (h1 ▸ hxA2))
      · exact Finset.disjoint_left.mp hdisj_sW v₂.2 (hA_sub v₁.1 v₁.2 (h2 ▸ hxA1))
      · exact Finset.disjoint_left.mp (hA_disj v₁.1 v₁.2 v₂.1 v₂.2 hval_ne) hxA1 hxA2
  · intro x
    simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_cons, List.mem_map]
    constructor
    · rintro ((hf | hs) | ⟨v, hv, hxA⟩)
      · exact ⟨mainPair, Or.inl rfl, (hmain_base x).mpr (Or.inl hf)⟩
      · exact ⟨mainPair, Or.inl rfl, (hmain_base x).mpr (Or.inr hs)⟩
      · exact ⟨pairOf ⟨v, hv⟩, Or.inr ⟨⟨v, hv⟩, hL_mem _, rfl⟩,
          (forwardAbsorberPair_base _ x).mpr hxA⟩
    · rintro ⟨p, rfl | ⟨v, _, rfl⟩, hxp⟩
      · exact Or.inl ((hmain_base x).mp hxp)
      · exact Or.inr ⟨v.1, v.2, (forwardAbsorberPair_base _ x).mp hxp⟩
  · intro x
    simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_cons, List.mem_map]
    constructor
    · rintro (hxw | (hf | hs) | ⟨v, hv, hxA⟩)
      · exact ⟨mainPair, Or.inl rfl, (hmain_abs x).mpr (Or.inl hxw)⟩
      · exact ⟨mainPair, Or.inl rfl, (hmain_abs x).mpr (Or.inr hf)⟩
      · exact ⟨pairOf ⟨x, hs⟩, Or.inr ⟨⟨x, hs⟩, hL_mem _, rfl⟩,
          (forwardAbsorberPair_abs _ x).mpr (Or.inl rfl)⟩
      · exact ⟨pairOf ⟨v, hv⟩, Or.inr ⟨⟨v, hv⟩, hL_mem _, rfl⟩,
          (forwardAbsorberPair_abs _ x).mpr (Or.inr hxA)⟩
    · rintro ⟨p, rfl | ⟨v, _, rfl⟩, hxp⟩
      · rcases (hmain_abs x).mp hxp with hxw | hf
        · exact Or.inl hxw
        · exact Or.inr (Or.inl (Or.inl hf))
      · rcases (forwardAbsorberPair_abs _ x).mp hxp with rfl | hxA
        · exact Or.inr (Or.inl (Or.inr v.2))
        · exact Or.inr (Or.inr ⟨v.1, v.2, hxA⟩)

/-- **Helper 1 (Same-cluster two-neighbor absorber):** If `w ∈ B` has two distinct neighbors `x, y`
in a bounded-diameter cluster `C ⊆ U_good \ F_route` (`diam ≤ D`), then `w` admits a multi-path
absorber `S` with `S ∩ B = ∅`, `S ∩ W_route ⊆ C` of size `≤ D + 1`, and `S ∩ W_abs = U_swap.biUnion A`. -/
private lemma multiPathAbsorber_of_same_cluster_two_nbrs {V : Type*} [DecidableEq V]
    {d D : ℕ} (hd : 1 ≤ d) {H : SimpleGraph V}
    {B W_route W_abs U_good F_route C : Finset V} {A : V → Finset V}
    (hdisj_BWroute : Disjoint B W_route)
    (hdisj_BWabs : Disjoint B W_abs)
    (hdisj_W : Disjoint W_route W_abs)
    (hUgood_sub : U_good ⊆ W_route)
    (hC_sub : C ⊆ U_good \ F_route)
    (hC_diam : ∀ a b : {z : V // z ∈ C},
      ∃ p : (H.induce (C : Set V)).Walk a b, p.IsPath ∧ p.length ≤ D)
    (hA_abs : ∀ v ∈ U_good, Absorber H v (A v))
    (hA_sub : ∀ v ∈ U_good, A v ⊆ W_abs)
    (hA_disj : ∀ u ∈ U_good, ∀ v ∈ U_good, u ≠ v → Disjoint (A u) (A v))
    {w x y : V} (hw : w ∈ B) (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
    (hwx : H.Adj w x) (hwy : H.Adj w y) :
    ∃ (S U_swap : Finset V),
      S ⊆ (B.erase w) ∪ (W_route ∪ W_abs) ∧
      MultiPathAbsorber H w S ∧
      S ∩ B = ∅ ∧
      S ∩ W_route ⊆ U_good \ F_route ∧
      (S ∩ W_route).card ≤ sroute d D ∧
      U_swap ⊆ S ∩ W_route ∧
      S ∩ W_abs = U_swap.biUnion A := by
  obtain ⟨Q, hQ_path, hQ_len, hQ_mem⟩ := exists_cluster_path_H hC_diam hx hy
  have hC_sub_U : C ⊆ U_good := hC_sub.trans Finset.sdiff_subset
  have hC_sub_W : C ⊆ W_route := hC_sub_U.trans hUgood_sub
  have hw_not_Wroute : w ∉ W_route := Finset.disjoint_left.mp hdisj_BWroute hw
  have hw_not_Wabs : w ∉ W_abs := Finset.disjoint_left.mp hdisj_BWabs hw
  let V_fixed : Finset V := {x, y}
  let VQ : Finset V := Q.support.toFinset
  let U_swap : Finset V := (VQ.erase x).erase y
  let S : Finset V := V_fixed ∪ U_swap ∪ U_swap.biUnion A
  have hVQ_sub_C : VQ ⊆ C := fun z hz => hQ_mem z (List.mem_toFinset.mp hz)
  have hUswap_sub_C : U_swap ⊆ C :=
    (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hVQ_sub_C)
  have hVfixed_sub_C : V_fixed ⊆ C := by
    intro z hz
    simp only [V_fixed, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hVQ_eq : V_fixed ∪ U_swap = VQ := by
    ext z
    simp only [V_fixed, U_swap, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_erase]
    constructor
    · rintro ((rfl | rfl) | ⟨_, _, hz⟩)
      · exact List.mem_toFinset.mpr Q.start_mem_support
      · exact List.mem_toFinset.mpr Q.end_mem_support
      · exact hz
    · intro hz
      by_cases hzx : z = x
      · exact Or.inl (Or.inl hzx)
      · by_cases hzy : z = y
        · exact Or.inl (Or.inr hzy)
        · exact Or.inr ⟨hzy, hzx, hz⟩
  have hPabs_path : (Walk.cons hwx.symm (Walk.cons hwy Walk.nil)).IsPath := by
    have hwy_ne : w ≠ y := hwy.ne
    have hwx_ne : x ≠ w := hwx.ne.symm
    refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hwy_ne])) ?_
    simp [hwx_ne, hxy]
  let mainPair : AbsorberPathPair H :=
    ⟨x, y, hxy, Q, Walk.cons hwx.symm (Walk.cons hwy Walk.nil), hQ_path, hPabs_path⟩
  have hmain_base : ∀ z, z ∈ mainPair.base.support ↔ z ∈ V_fixed ∨ z ∈ U_swap := by
    intro z
    rw [← Finset.mem_union, hVQ_eq]
    exact (List.mem_toFinset).symm
  have hmain_abs : ∀ z, z ∈ mainPair.abs.support ↔ z = w ∨ z ∈ V_fixed := by
    intro z
    simp only [mainPair, V_fixed, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hdisj_fs : Disjoint V_fixed U_swap := by
    rw [Finset.disjoint_left]
    intro z hzf hzs
    simp only [V_fixed, Finset.mem_insert, Finset.mem_singleton] at hzf
    simp only [U_swap, Finset.mem_erase] at hzs
    rcases hzf with rfl | rfl
    · exact hzs.2.1 rfl
    · exact hzs.1 rfl
  have hmpa : MultiPathAbsorber H w S :=
    multiPathAbsorber_of_forward_swap
      (fun h => hw_not_Wroute (hC_sub_W (hVfixed_sub_C h)))
      (fun h => hw_not_Wroute (hC_sub_W (hUswap_sub_C h)))
      hw_not_Wabs hdisj_fs
      (hdisj_W.mono_left (hVfixed_sub_C.trans hC_sub_W))
      (hdisj_W.mono_left (hUswap_sub_C.trans hC_sub_W))
      A
      (fun v hv => hA_abs v (hC_sub_U (hUswap_sub_C hv)))
      (fun v hv => hA_sub v (hC_sub_U (hUswap_sub_C hv)))
      (fun u hu v hv => hA_disj u (hC_sub_U (hUswap_sub_C hu)) v (hC_sub_U (hUswap_sub_C hv)))
      mainPair hmain_base hmain_abs
  have hS_sub_W : S ⊆ W_route ∪ W_abs := by
    intro z hz
    simp only [S, hVQ_eq, Finset.mem_union, Finset.mem_biUnion] at hz
    rcases hz with hzVQ | ⟨v, hv, hzA⟩
    · exact Finset.mem_union_left _ (hC_sub_W (hVQ_sub_C hzVQ))
    · exact Finset.mem_union_right _ (hA_sub v (hC_sub_U (hUswap_sub_C hv)) hzA)
  have hS_inter_Wroute : S ∩ W_route = VQ := by
    ext z
    simp only [S, hVQ_eq, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ⟨hzVQ | ⟨v, hv, hzA⟩, hzR⟩
      · exact hzVQ
      · exact (Finset.disjoint_left.mp hdisj_W hzR (hA_sub v (hC_sub_U (hUswap_sub_C hv)) hzA)).elim
    · intro hzVQ
      exact ⟨Or.inl hzVQ, hC_sub_W (hVQ_sub_C hzVQ)⟩
  have hS_inter_Wabs : S ∩ W_abs = U_swap.biUnion A := by
    ext z
    simp only [S, hVQ_eq, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ⟨hzVQ | hbi, hzA⟩
      · exact (Finset.disjoint_left.mp hdisj_W (hC_sub_W (hVQ_sub_C hzVQ)) hzA).elim
      · exact hbi
    · rintro ⟨v, hv, hzA⟩
      exact ⟨Or.inr ⟨v, hv, hzA⟩, hA_sub v (hC_sub_U (hUswap_sub_C hv)) hzA⟩
  have hVQ_card : VQ.card ≤ sroute d D := by
    have h1 : VQ.card ≤ D + 1 :=
      le_trans (List.toFinset_card_le _) (by rw [Walk.length_support]; omega)
    have hd2 : 1 ≤ d ^ 2 := by nlinarith
    unfold sroute
    exact le_trans h1 (Nat.le_mul_of_pos_left (D + 1) hd2)
  refine ⟨S, U_swap, hS_sub_W.trans Finset.subset_union_right, hmpa, ?_, ?_, ?_, ?_, hS_inter_Wabs⟩
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzS, hzB⟩
    exact Finset.disjoint_left.mp
      (Finset.disjoint_union_right.mpr ⟨hdisj_BWroute, hdisj_BWabs⟩) hzB (hS_sub_W hzS)
  · rw [hS_inter_Wroute]; exact hVQ_sub_C.trans hC_sub
  · rw [hS_inter_Wroute]; exact hVQ_card
  · rw [hS_inter_Wroute]; exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)

end SameClusterAbsorber

/-! ## 3. Admissible Supports, Persistent State, Greedy Round, and `r`-Round Iteration (Claim 1) -/

section GreedyHybridRounds

/-- Union of `B`-projections of a list of supports. -/
private def unionB {V : Type*} [DecidableEq V] (B : Finset V) : List (Finset V) → Finset V
  | [] => ∅
  | S :: rest => (S ∩ B) ∪ unionB B rest

private lemma mem_unionB {V : Type*} [DecidableEq V] {B : Finset V} {L : List (Finset V)} {z : V} :
    z ∈ unionB B L ↔ ∃ S ∈ L, z ∈ S ∩ B := by
  induction L with
  | nil => simp [unionB]
  | cons S rest ih =>
    simp only [unionB, Finset.mem_union, List.mem_cons, ih]
    constructor
    · rintro (hz | ⟨S', hS', hz⟩)
      · exact ⟨S, Or.inl rfl, hz⟩
      · exact ⟨S', Or.inr hS', hz⟩
    · rintro ⟨S', rfl | hS', hz⟩
      · exact Or.inl hz
      · exact Or.inr ⟨S', hS', hz⟩

private lemma unionB_subset {V : Type*} [DecidableEq V] (B : Finset V) (L : List (Finset V)) :
    unionB B L ⊆ B := by
  intro z hz
  rcases mem_unionB.mp hz with ⟨_, _, hzB⟩
  exact (Finset.mem_inter.mp hzB).2

private lemma unionB_append {V : Type*} [DecidableEq V] (B : Finset V) (L₁ L₂ : List (Finset V)) :
    unionB B (L₁ ++ L₂) = unionB B L₁ ∪ unionB B L₂ := by
  ext z
  simp only [mem_unionB, List.mem_append, Finset.mem_union]
  constructor
  · rintro ⟨S, h1 | h2, hz⟩
    · exact Or.inl ⟨S, h1, hz⟩
    · exact Or.inr ⟨S, h2, hz⟩
  · rintro (⟨S, h1, hz⟩ | ⟨S, h2, hz⟩)
    · exact ⟨S, Or.inl h1, hz⟩
    · exact ⟨S, Or.inr h2, hz⟩

private lemma card_unionB_le {V : Type*} [DecidableEq V] (B : Finset V) (c : ℕ)
    (L : List (Finset V)) (hcard : ∀ S ∈ L, (S ∩ B).card ≤ c) :
    (unionB B L).card ≤ L.length * c := by
  induction L with
  | nil => simp [unionB]
  | cons S rest ih =>
    simp only [unionB, List.length_cons, Nat.succ_mul]
    have h1 := Finset.card_union_le (S ∩ B) (unionB B rest)
    have h2 := hcard S List.mem_cons_self
    have h3 := ih (fun S' hS' => hcard S' (List.mem_cons_of_mem _ hS'))
    omega

/-- Admissibility conditions (i)--(iii) of Lemma 4.3 for a candidate hybrid multi-path absorber `S`
of root `w`. -/
private def IsAdmissibleHybrid {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (B W_route W_abs U_good : Finset V) (A : V → Finset V)
    (d D : ℕ) (F_sat F_w F_route : Finset V) (w : V) (S : Finset V) : Prop :=
  S ⊆ (B.erase w) ∪ (W_route ∪ W_abs) ∧
  MultiPathAbsorber H w S ∧
  Disjoint (S ∩ B) F_sat ∧
  Disjoint (S ∩ B) F_w ∧
  (S ∩ B).card ≤ srest d ∧
  S ∩ W_route ⊆ U_good \ F_route ∧
  (S ∩ W_route).card ≤ sroute d D ∧
  ∃ U_swap : Finset V, U_swap ⊆ S ∩ W_route ∧ S ∩ W_abs = U_swap.biUnion A

private lemma IsAdmissibleHybrid.mono {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {B W_route W_abs U_good : Finset V} {A : V → Finset V}
    {d D : ℕ} {F_sat₁ F_sat₂ F_w₁ F_w₂ F_route₁ F_route₂ : Finset V} {w : V} {S : Finset V}
    (h : IsAdmissibleHybrid H B W_route W_abs U_good A d D F_sat₂ F_w₂ F_route₂ w S)
    (hS : F_sat₁ ⊆ F_sat₂) (hW : F_w₁ ⊆ F_w₂) (hR : F_route₁ ⊆ F_route₂) :
    IsAdmissibleHybrid H B W_route W_abs U_good A d D F_sat₁ F_w₁ F_route₁ w S := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨h1, h2, h3.mono_right hS, h4.mono_right hW, h5, ?_, h7, h8⟩
  intro z hz
  rcases Finset.mem_sdiff.mp (h6 hz) with ⟨hzU, hzNot⟩
  exact Finset.mem_sdiff.mpr ⟨hzU, fun hzR => hzNot (hR hzR)⟩

/-- Persistent state carried across roots and rounds of the deterministic hybrid pass. -/
private structure HybridState (V : Type*) where
  𝒮 : V → List (Finset V)
  F_route : Finset V

/-- Global validity invariants maintained by `HybridState`. -/
private structure ValidState {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (B W_route W_abs U_good : Finset V) (A : V → Finset V)
    (d D m : ℕ) (st : HybridState V) : Prop where
  F_route_sub : st.F_route ⊆ U_good
  len_le : ∀ w ∈ B, (st.𝒮 w).length ≤ m
  mem_spec : ∀ w ∈ B, ∀ S ∈ st.𝒮 w,
    S ⊆ (B.erase w) ∪ (W_route ∪ W_abs) ∧
    MultiPathAbsorber H w S ∧
    (S ∩ B).card ≤ srest d ∧
    S ∩ W_route ⊆ st.F_route ∧
    (S ∩ W_route).card ≤ sroute d D ∧
    ∃ U_swap : Finset V, U_swap ⊆ S ∩ W_route ∧ S ∩ W_abs = U_swap.biUnion A
  pw_B : ∀ w ∈ B, (st.𝒮 w).Pairwise (fun S₁ S₂ => Disjoint (S₁ ∩ B) (S₂ ∩ B))
  pw_Wroute : ∀ w ∈ B, (st.𝒮 w).Pairwise (fun S₁ S₂ => Disjoint (S₁ ∩ W_route) (S₂ ∩ W_route))
  cross_Wroute : ∀ w₁ ∈ B, ∀ w₂ ∈ B, w₁ ≠ w₂ →
    ∀ S₁ ∈ st.𝒮 w₁, ∀ S₂ ∈ st.𝒮 w₂, Disjoint (S₁ ∩ W_route) (S₂ ∩ W_route)
  F_route_card : st.F_route.card ≤ (∑ w ∈ B, (st.𝒮 w).length) * sroute d D

/-- Accept a single admissible candidate `S` for root `w ∈ B`, preserving `ValidState`. -/
private lemma acceptOne_valid {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {B W_route W_abs U_good : Finset V} {A : V → Finset V}
    {d D m : ℕ} {st : HybridState V}
    (hvalid : ValidState H B W_route W_abs U_good A d D m st)
    {F_sat : Finset V} {w : V} {S : Finset V}
    (hw : w ∈ B) (hlen : (st.𝒮 w).length < m)
    (hadm : IsAdmissibleHybrid H B W_route W_abs U_good A d D F_sat
      (unionB B (st.𝒮 w)) st.F_route w S) :
    let st' : HybridState V :=
      ⟨fun u => if u = w then S :: st.𝒮 w else st.𝒮 u, st.F_route ∪ (S ∩ W_route)⟩
    ValidState H B W_route W_abs U_good A d D m st' := by
  intro st'
  rcases hadm with ⟨hS_sub, hS_mpa, _, hS_Fw, hS_Bcard, hS_U, hS_Rcard, hS_Wabs⟩
  have hS_disj_Froute : Disjoint (S ∩ W_route) st.F_route :=
    Finset.sdiff_disjoint.mono_left hS_U
  constructor
  · exact Finset.union_subset hvalid.F_route_sub (hS_U.trans Finset.sdiff_subset)
  · intro u hu
    dsimp only [st']
    split_ifs with huw
    · subst huw; simp; omega
    · exact hvalid.len_le u hu
  · intro u hu T hT
    dsimp only [st'] at hT ⊢
    by_cases huw : u = w
    · subst huw
      simp only [↓reduceIte, List.mem_cons] at hT
      rcases hT with rfl | hTold
      · exact ⟨hS_sub, hS_mpa, hS_Bcard, Finset.subset_union_right, hS_Rcard, hS_Wabs⟩
      · rcases hvalid.mem_spec u hu T hTold with ⟨a1, a2, a3, a4, a5, a6⟩
        exact ⟨a1, a2, a3, a4.trans Finset.subset_union_left, a5, a6⟩
    · simp only [huw, ↓reduceIte] at hT
      rcases hvalid.mem_spec u hu T hT with ⟨a1, a2, a3, a4, a5, a6⟩
      exact ⟨a1, a2, a3, a4.trans Finset.subset_union_left, a5, a6⟩
  · intro u hu
    dsimp only [st']
    split_ifs with huw
    · subst huw
      rw [List.pairwise_cons]
      refine ⟨fun T hT => ?_, hvalid.pw_B u hu⟩
      rw [Finset.disjoint_left]
      intro z hzS hzT
      exact Finset.disjoint_left.mp hS_Fw hzS (mem_unionB.mpr ⟨T, hT, hzT⟩)
    · exact hvalid.pw_B u hu
  · intro u hu
    dsimp only [st']
    split_ifs with huw
    · subst huw
      rw [List.pairwise_cons]
      refine ⟨fun T hT => ?_, hvalid.pw_Wroute u hu⟩
      exact hS_disj_Froute.mono_right (hvalid.mem_spec u hu T hT).2.2.2.1
    · exact hvalid.pw_Wroute u hu
  · intro w₁ hw₁ w₂ hw₂ hne S₁ hS₁ S₂ hS₂
    dsimp only [st'] at hS₁ hS₂
    by_cases h1 : w₁ = w
    · subst h1
      have h2 : w₂ ≠ w₁ := hne.symm
      simp only [↓reduceIte, List.mem_cons] at hS₁
      simp only [h2, ↓reduceIte] at hS₂
      rcases hS₁ with rfl | hS₁old
      · exact hS_disj_Froute.mono_right (hvalid.mem_spec w₂ hw₂ S₂ hS₂).2.2.2.1
      · exact hvalid.cross_Wroute w₁ hw₁ w₂ hw₂ hne S₁ hS₁old S₂ hS₂
    · by_cases h2 : w₂ = w
      · subst h2
        simp only [h1, ↓reduceIte] at hS₁
        simp only [↓reduceIte, List.mem_cons] at hS₂
        rcases hS₂ with rfl | hS₂old
        · exact (hS_disj_Froute.mono_right (hvalid.mem_spec w₁ hw₁ S₁ hS₁).2.2.2.1).symm
        · exact hvalid.cross_Wroute w₁ hw₁ w₂ hw₂ hne S₁ hS₁ S₂ hS₂old
      · simp only [h1, ↓reduceIte] at hS₁
        simp only [h2, ↓reduceIte] at hS₂
        exact hvalid.cross_Wroute w₁ hw₁ w₂ hw₂ hne S₁ hS₁ S₂ hS₂
  · have hsum : ∑ u ∈ B, (st'.𝒮 u).length = (∑ u ∈ B, (st.𝒮 u).length) + 1 := by
      have h1 := Finset.add_sum_erase B (fun u => (st'.𝒮 u).length) hw
      have h2 := Finset.add_sum_erase B (fun u => (st.𝒮 u).length) hw
      have hrest : ∑ u ∈ B.erase w, (st'.𝒮 u).length = ∑ u ∈ B.erase w, (st.𝒮 u).length :=
        Finset.sum_congr rfl fun u hu => by
          have huw : u ≠ w := (Finset.mem_erase.mp hu).1
          simp [st', huw]
      have hwlen : (st'.𝒮 w).length = (st.𝒮 w).length + 1 := by simp [st']
      omega
    have hcard : (st.F_route ∪ (S ∩ W_route)).card ≤ st.F_route.card + (S ∩ W_route).card :=
      Finset.card_union_le _ _
    have hprev := hvalid.F_route_card
    dsimp only [st']
    rw [hsum, Nat.add_mul, Nat.one_mul]
    omega

/-- Per-root greedy inner loop adding at most `fuel` admissible hybrid absorbers to root `w ∈ B`. -/
private lemma fillRoot {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (B W_route W_abs U_good : Finset V) (A : V → Finset V)
    (d D m L_max : ℕ) (w : V) (hw : w ∈ B) :
    ∀ (fuel : ℕ) (st : HybridState V) (load : V → ℕ),
      ValidState H B W_route W_abs U_good A d D m st →
      (st.𝒮 w).length + fuel = m →
      (∀ z ∈ B, load z ≤ L_max) →
      ∃ (st' : HybridState V) (Δ_w : List (Finset V)) (load' : V → ℕ),
        ValidState H B W_route W_abs U_good A d D m st' ∧
        st.F_route ⊆ st'.F_route ∧
        st'.𝒮 w = Δ_w ++ st.𝒮 w ∧
        (∀ u, u ≠ w → st'.𝒮 u = st.𝒮 u) ∧
        (∀ z ∈ B, load' z = load z + if z ∈ unionB B Δ_w then 1 else 0) ∧
        (∀ z ∈ B, load' z ≤ L_max) ∧
        ((st'.𝒮 w).length = m ∨
          ((st'.𝒮 w).length < m ∧
            ¬ ∃ S, IsAdmissibleHybrid H B W_route W_abs U_good A d D
              (B.filter (fun z => load' z = L_max)) (unionB B (st'.𝒮 w)) st'.F_route w S)) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro st load hvalid hlen hload
    refine ⟨st, [], load, hvalid, Subset.rfl, rfl, fun _ _ => rfl,
      fun z _ => by simp [unionB], hload, Or.inl (by omega)⟩
  | succ k ih =>
    intro st load hvalid hlen hload
    let F_sat : Finset V := B.filter (fun z => load z = L_max)
    by_cases hex : ∃ S, IsAdmissibleHybrid H B W_route W_abs U_good A d D
        F_sat (unionB B (st.𝒮 w)) st.F_route w S
    · rcases hex with ⟨S, hS_adm⟩
      let st₁ : HybridState V :=
        ⟨fun u => if u = w then S :: st.𝒮 w else st.𝒮 u, st.F_route ∪ (S ∩ W_route)⟩
      have hvalid₁ : ValidState H B W_route W_abs U_good A d D m st₁ :=
        acceptOne_valid hvalid hw (by omega) hS_adm
      let load₁ : V → ℕ := fun z => if z ∈ S ∩ B then load z + 1 else load z
      have hload₁ : ∀ z ∈ B, load₁ z ≤ L_max := by
        intro z hzB
        dsimp only [load₁]
        split_ifs with hzS
        · have hzNotSat : z ∉ F_sat := Finset.disjoint_left.mp hS_adm.2.2.1 hzS
          have hne : load z ≠ L_max := fun hEq =>
            hzNotSat (Finset.mem_filter.mpr ⟨hzB, hEq⟩)
          have hle := hload z hzB
          omega
        · exact hload z hzB
      have hlen₁ : (st₁.𝒮 w).length + k = m := by simp [st₁]; omega
      obtain ⟨st', Δ_rest, load', hvalid', hFsub', hSw', hSother', hload_eq', hload_le', hterm'⟩ :=
        ih st₁ load₁ hvalid₁ hlen₁ hload₁
      let Δ_w : List (Finset V) := Δ_rest ++ [S]
      have hSw_eq : st'.𝒮 w = Δ_w ++ st.𝒮 w := by
        rw [hSw']; simp [st₁, Δ_w, List.append_assoc]
      have hdisj_ΔS : Disjoint (unionB B Δ_rest) (S ∩ B) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases mem_unionB.mp hz1 with ⟨T, hT, hzT⟩
        have hpw := hvalid'.pw_B w hw
        rw [hSw', show st₁.𝒮 w = S :: st.𝒮 w by simp [st₁], List.pairwise_append] at hpw
        exact Finset.disjoint_left.mp (hpw.2.2 T hT S List.mem_cons_self) hzT hz2
      refine ⟨st', Δ_w, load', hvalid', Finset.subset_union_left.trans hFsub', hSw_eq,
        fun u hu => by rw [hSother' u hu]; simp [st₁, hu], ?_, hload_le', hterm'⟩
      intro z hzB
      rw [hload_eq' z hzB]
      have hmem_iff : z ∈ unionB B Δ_w ↔ z ∈ unionB B Δ_rest ∨ z ∈ S ∩ B := by
        simp [Δ_w, unionB_append, unionB]
      dsimp only [load₁]
      by_cases hzS : z ∈ S ∩ B
      · have hzNotR : z ∉ unionB B Δ_rest := fun h => Finset.disjoint_left.mp hdisj_ΔS h hzS
        have hzW : z ∈ unionB B Δ_w := hmem_iff.mpr (Or.inr hzS)
        simp [hzS, hzNotR, hzW]
      · by_cases hzR : z ∈ unionB B Δ_rest
        · have hzW : z ∈ unionB B Δ_w := hmem_iff.mpr (Or.inl hzR)
          simp [hzS, hzR, hzW]
        · have hzNotW : z ∉ unionB B Δ_w := fun h => (hmem_iff.mp h).elim hzR hzS
          simp [hzS, hzR, hzNotW]
    · refine ⟨st, [], load, hvalid, Subset.rfl, rfl, fun _ _ => rfl,
        fun z _ => by simp [unionB], hload, Or.inr ⟨by omega, hex⟩⟩

/-- Single deterministic greedy round processing a duplicate-free list `L` of active roots in `B`,
carrying forward `st₀` and accumulating round-local loads up to `L_max`. -/
private lemma hybrid_round_list {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (B W_route W_abs U_good : Finset V) (A : V → Finset V)
    (d D m L_max : ℕ) (st₀ : HybridState V)
    (hvalid₀ : ValidState H B W_route W_abs U_good A d D m st₀) :
    ∀ L : List V, L.Nodup → (∀ w ∈ L, w ∈ B) →
      ∃ (st : HybridState V) (G_r B_raw : Finset V) (Δ : V → List (Finset V)),
        ValidState H B W_route W_abs U_good A d D m st ∧
        st₀.F_route ⊆ st.F_route ∧
        Disjoint G_r B_raw ∧
        G_r ∪ B_raw = L.toFinset ∧
        (∀ u, st.𝒮 u = Δ u ++ st₀.𝒮 u) ∧
        (∀ u, u ∉ L.toFinset → Δ u = []) ∧
        (∀ w ∈ G_r, (st.𝒮 w).length = m) ∧
        (∀ z ∈ B, (L.toFinset.filter (fun u => z ∈ unionB B (Δ u))).card ≤ L_max) ∧
        (∀ w ∈ B_raw,
          (st.𝒮 w).length < m ∧
          ¬ ∃ S, IsAdmissibleHybrid H B W_route W_abs U_good A d D
            (B.filter (fun z => (L.toFinset.filter (fun u => z ∈ unionB B (Δ u))).card = L_max))
            (unionB B (st.𝒮 w)) st.F_route w S) := by
  classical
  intro L
  induction L with
  | nil =>
    intro _ _
    refine ⟨st₀, ∅, ∅, fun _ => [], hvalid₀, Subset.rfl, Finset.disjoint_empty_left _, by simp,
      fun _ => rfl, fun _ _ => rfl, by simp, fun _ _ => by simp, by simp⟩
  | cons w rest ih =>
    intro hnd hsub
    rcases List.nodup_cons.mp hnd with ⟨hw_not_rest, hrest_nd⟩
    have hwB : w ∈ B := hsub w List.mem_cons_self
    have hrestB : ∀ u ∈ rest, u ∈ B := fun u hu => hsub u (List.mem_cons_of_mem _ hu)
    obtain ⟨st₁, G₁, B₁, Δ₁, hvalid₁, hF₀₁, hGB₁, hunion₁, h𝒮₁, hΔ₁_zero, hG₁_len,
        hload₁_le, hB₁_fail⟩ := ih hrest_nd hrestB
    have hw_not_restF : w ∉ rest.toFinset := fun h => hw_not_rest (List.mem_toFinset.mp h)
    have hw_not_G₁ : w ∉ G₁ := fun h => hw_not_restF (hunion₁ ▸ Finset.mem_union_left _ h)
    have hw_not_B₁ : w ∉ B₁ := fun h => hw_not_restF (hunion₁ ▸ Finset.mem_union_right _ h)
    let load₁ : V → ℕ := fun z => (rest.toFinset.filter (fun u => z ∈ unionB B (Δ₁ u))).card
    have hlen₁_le : (st₁.𝒮 w).length ≤ m := hvalid₁.len_le w hwB
    obtain ⟨st₂, Δ_w, load₂, hvalid₂, hF₁₂, hSw₂, hSother₂, hload₂_eq, hload₂_le, hterm₂⟩ :=
      fillRoot H B W_route W_abs U_good A d D m L_max w hwB
        (m - (st₁.𝒮 w).length) st₁ load₁ hvalid₁ (by omega) hload₁_le
    let Δ₂ : V → List (Finset V) := fun u => if u = w then Δ_w else Δ₁ u
    have h𝒮₂_eq : ∀ u, st₂.𝒮 u = Δ₂ u ++ st₀.𝒮 u := by
      intro u
      by_cases huw : u = w
      · subst huw
        rw [hSw₂, h𝒮₁ u, hΔ₁_zero u hw_not_restF]
        simp [Δ₂]
      · rw [hSother₂ u huw, h𝒮₁ u]
        simp [Δ₂, huw]
    have hΔ₂_zero : ∀ u, u ∉ (w :: rest).toFinset → Δ₂ u = [] := by
      intro u hu
      simp only [List.toFinset_cons, Finset.mem_insert, not_or] at hu
      simp only [Δ₂, hu.1, ↓reduceIte]
      exact hΔ₁_zero u hu.2
    have hload₂_card : ∀ z ∈ B,
        ((w :: rest).toFinset.filter (fun u => z ∈ unionB B (Δ₂ u))).card = load₂ z := by
      intro z hzB
      rw [hload₂_eq z hzB]
      have hfilt : (w :: rest).toFinset.filter (fun u => z ∈ unionB B (Δ₂ u)) =
          if z ∈ unionB B Δ_w then
            insert w (rest.toFinset.filter (fun u => z ∈ unionB B (Δ₁ u)))
          else
            rest.toFinset.filter (fun u => z ∈ unionB B (Δ₁ u)) := by
        split_ifs with hzw
        · ext u
          simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert, Δ₂]
          constructor
          · rintro ⟨rfl | hu, hmem⟩
            · exact Or.inl rfl
            · have huw : u ≠ w := fun h => hw_not_restF (h ▸ hu)
              simp only [huw, ↓reduceIte] at hmem
              exact Or.inr ⟨hu, hmem⟩
          · rintro (rfl | ⟨hu, hmem⟩)
            · exact ⟨Or.inl rfl, by simpa using hzw⟩
            · have huw : u ≠ w := fun h => hw_not_restF (h ▸ hu)
              exact ⟨Or.inr hu, by simpa [huw] using hmem⟩
        · ext u
          simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert, Δ₂]
          constructor
          · rintro ⟨rfl | hu, hmem⟩
            · simp only [↓reduceIte] at hmem; exact (hzw hmem).elim
            · have huw : u ≠ w := fun h => hw_not_restF (h ▸ hu)
              simp only [huw, ↓reduceIte] at hmem
              exact ⟨hu, hmem⟩
          · rintro ⟨hu, hmem⟩
            have huw : u ≠ w := fun h => hw_not_restF (h ▸ hu)
            exact ⟨Or.inr hu, by simpa [huw] using hmem⟩
      rw [hfilt]
      split_ifs with hzw
      · have hwNotF : w ∉ rest.toFinset.filter (fun u => z ∈ unionB B (Δ₁ u)) :=
          fun h => hw_not_restF (Finset.mem_filter.mp h).1
        rw [Finset.card_insert_of_notMem hwNotF]
      · simp [load₁]
    have hFsat_mono :
        B.filter (fun z => load₁ z = L_max) ⊆
        B.filter (fun z => ((w :: rest).toFinset.filter (fun u => z ∈ unionB B (Δ₂ u))).card = L_max) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzB, hzEq⟩
      refine Finset.mem_filter.mpr ⟨hzB, ?_⟩
      rw [hload₂_card z hzB]
      have h1 := hload₂_eq z hzB
      have h2 := hload₂_le z hzB
      omega
    have hB₁_still : ∀ u ∈ B₁,
        (st₂.𝒮 u).length < m ∧
        ¬ ∃ S, IsAdmissibleHybrid H B W_route W_abs U_good A d D
          (B.filter (fun z => ((w :: rest).toFinset.filter (fun x => z ∈ unionB B (Δ₂ x))).card = L_max))
          (unionB B (st₂.𝒮 u)) st₂.F_route u S := by
      intro u hu
      have huw : u ≠ w := fun h => hw_not_B₁ (h ▸ hu)
      rw [hSother₂ u huw]
      refine ⟨(hB₁_fail u hu).1, fun ⟨S, hS⟩ => (hB₁_fail u hu).2 ⟨S, ?_⟩⟩
      exact hS.mono hFsat_mono Subset.rfl hF₁₂
    have hFsat_eq :
        B.filter (fun z => ((w :: rest).toFinset.filter (fun u => z ∈ unionB B (Δ₂ u))).card = L_max) =
        B.filter (fun z => load₂ z = L_max) := by
      ext z
      simp only [Finset.mem_filter]
      exact and_congr_right fun hzB => by rw [hload₂_card z hzB]
    rcases hterm₂ with hw_done | ⟨hw_lt, hw_fail⟩
    · refine ⟨st₂, insert w G₁, B₁, Δ₂, hvalid₂, hF₀₁.trans hF₁₂,
        Finset.disjoint_insert_left.mpr ⟨hw_not_B₁, hGB₁⟩, ?_,
        h𝒮₂_eq, hΔ₂_zero, ?_, fun z hzB => by rw [hload₂_card z hzB]; exact hload₂_le z hzB,
        hB₁_still⟩
      · ext x
        simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
        have hx := Finset.ext_iff.mp hunion₁ x
        simp only [Finset.mem_union] at hx
        tauto
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huG₁
        · exact hw_done
        · rw [hSother₂ u (fun h => hw_not_G₁ (h ▸ huG₁))]
          exact hG₁_len u huG₁
    · refine ⟨st₂, G₁, insert w B₁, Δ₂, hvalid₂, hF₀₁.trans hF₁₂,
        Finset.disjoint_insert_right.mpr ⟨hw_not_G₁, hGB₁⟩, ?_,
        h𝒮₂_eq, hΔ₂_zero, ?_, fun z hzB => by rw [hload₂_card z hzB]; exact hload₂_le z hzB, ?_⟩
      · ext x
        simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
        have hx := Finset.ext_iff.mp hunion₁ x
        simp only [Finset.mem_union] at hx
        tauto
      · intro u huG₁
        rw [hSother₂ u (fun h => hw_not_G₁ (h ▸ huG₁))]
        exact hG₁_len u huG₁
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huB₁
        · rw [hFsat_eq]; exact ⟨hw_lt, hw_fail⟩
        · exact hB₁_still u huB₁

/-- Single greedy round on active set `X_prev ⊆ B` with saturation threshold `4 * m * srest d`,
including the double-counting contraction bound `4 * |F_sat| ≤ |X_prev|`. -/
private lemma hybrid_round {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (B W_route W_abs U_good : Finset V) (A : V → Finset V)
    (d D m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (X_prev : Finset V) (hX_sub : X_prev ⊆ B)
    (st₀ : HybridState V) (hvalid₀ : ValidState H B W_route W_abs U_good A d D m st₀) :
    ∃ (st : HybridState V) (G_r B_raw F_sat : Finset V) (Δ : V → List (Finset V)),
      ValidState H B W_route W_abs U_good A d D m st ∧
      st₀.F_route ⊆ st.F_route ∧
      Disjoint G_r B_raw ∧
      G_r ∪ B_raw = X_prev ∧
      (∀ u, st.𝒮 u = Δ u ++ st₀.𝒮 u) ∧
      (∀ u, u ∉ X_prev → Δ u = []) ∧
      (∀ w ∈ G_r, (st.𝒮 w).length = m) ∧
      (∀ z ∈ B, (X_prev.filter (fun u => z ∈ unionB B (Δ u))).card ≤ 4 * m * srest d) ∧
      4 * F_sat.card ≤ X_prev.card ∧
      (∀ w ∈ B_raw,
        (st.𝒮 w).length < m ∧
        ¬ ∃ S, IsAdmissibleHybrid H B W_route W_abs U_good A d D
          F_sat (unionB B (st.𝒮 w)) st.F_route w S) := by
  classical
  set L_max : ℕ := 4 * m * srest d
  obtain ⟨st, G_r, B_raw, Δ, hvalid, hFsub, hGB, hunion, h𝒮, hΔ_zero, hG_len, hload, hB_fail⟩ :=
    hybrid_round_list H B W_route W_abs U_good A d D m L_max st₀ hvalid₀
      X_prev.toList (Finset.nodup_toList X_prev) (fun w hw => hX_sub (Finset.mem_toList.mp hw))
  rw [Finset.toList_toFinset] at hunion hΔ_zero hload hB_fail
  let F_sat : Finset V := B.filter (fun z => (X_prev.filter (fun u => z ∈ unionB B (Δ u))).card = L_max)
  have hF_sum : F_sat.card * L_max ≤
      ∑ z ∈ B, (X_prev.filter (fun u => z ∈ unionB B (Δ u))).card := by
    calc F_sat.card * L_max
        = ∑ _z ∈ F_sat, L_max := by simp
      _ = ∑ z ∈ F_sat, (X_prev.filter (fun u => z ∈ unionB B (Δ u))).card :=
          Finset.sum_congr rfl fun z hz => ((Finset.mem_filter.mp hz).2).symm
      _ ≤ ∑ z ∈ B, (X_prev.filter (fun u => z ∈ unionB B (Δ u))).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hswap :
      (∑ z ∈ B, (X_prev.filter (fun u => z ∈ unionB B (Δ u))).card) =
      ∑ u ∈ X_prev, (unionB B (Δ u)).card := by
    have h1 : ∀ z : V,
        (X_prev.filter (fun u => z ∈ unionB B (Δ u))).card =
          ∑ u ∈ X_prev, if z ∈ unionB B (Δ u) then 1 else 0 := fun z => Finset.card_filter _ _
    have h2 : ∀ u ∈ X_prev,
        (unionB B (Δ u)).card = ∑ z ∈ B, if z ∈ unionB B (Δ u) then 1 else 0 := fun u _ => by
      rw [← Finset.card_filter]
      congr 1
      ext z
      simp only [Finset.mem_filter]
      exact ⟨fun hz => ⟨unionB_subset B (Δ u) hz, hz⟩, fun h => h.2⟩
    simp_rw [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u hu => (h2 u hu).symm
  have hsum_le : (∑ u ∈ X_prev, (unionB B (Δ u)).card) ≤ X_prev.card * (m * srest d) := by
    calc ∑ u ∈ X_prev, (unionB B (Δ u)).card
        ≤ ∑ u ∈ X_prev, (Δ u).length * srest d := by
          refine Finset.sum_le_sum fun u hu => card_unionB_le B (srest d) (Δ u) fun S hS => ?_
          have hSin : S ∈ st.𝒮 u := h𝒮 u ▸ List.mem_append_left _ hS
          exact (hvalid.mem_spec u (hX_sub hu) S hSin).2.2.1
      _ ≤ ∑ _u ∈ X_prev, m * srest d := by
          refine Finset.sum_le_sum fun u hu => Nat.mul_le_mul_right _ ?_
          have hle := hvalid.len_le u (hX_sub hu)
          rw [h𝒮 u, List.length_append] at hle
          omega
      _ = X_prev.card * (m * srest d) := by simp
  have hms_pos : 0 < m * srest d := by
    have : 1 ≤ srest d := by unfold srest; nlinarith
    exact Nat.mul_pos (by omega) (by omega)
  have h4F : 4 * F_sat.card ≤ X_prev.card := by
    have hmul : (4 * F_sat.card) * (m * srest d) ≤ X_prev.card * (m * srest d) := by
      have heq : (4 * F_sat.card) * (m * srest d) = F_sat.card * L_max := by
        dsimp only [L_max]; ring
      rw [heq]
      omega
    exact Nat.le_of_mul_le_mul_right hmul hms_pos
  exact ⟨st, G_r, B_raw, F_sat, Δ, hvalid, hFsub, hGB, hunion, h𝒮, hΔ_zero, hG_len, hload,
    h4F, hB_fail⟩

/-- `k`-round iteration of the deterministic hybrid pass starting from `X_0 = B`. -/
private lemma hybrid_pass_iterate {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (B W_route W_abs U_good : Finset V) (A : V → Finset V)
    (d D m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) :
    ∀ k : ℕ,
      ∃ (st : HybridState V) (G_acc X_cur : Finset V)
        (Y_rd F_sat_rd F_route_rd : Fin k → Finset V),
        ValidState H B W_route W_abs U_good A d D m st ∧
        Disjoint G_acc X_cur ∧
        (∀ i : Fin k, Disjoint G_acc (Y_rd i)) ∧
        (∀ i : Fin k, Disjoint X_cur (Y_rd i)) ∧
        Pairwise (fun i j : Fin k => Disjoint (Y_rd i) (Y_rd j)) ∧
        G_acc ∪ Finset.univ.biUnion Y_rd ∪ X_cur = B ∧
        (∀ w ∈ G_acc, (st.𝒮 w).length = m) ∧
        (∀ z ∈ B, (B.filter (fun w => z ∈ unionB B (st.𝒮 w))).card ≤ k * (4 * m * srest d)) ∧
        4 ^ k * X_cur.card ≤ B.card ∧
        (∀ i : Fin k,
          Disjoint (Y_rd i) (F_sat_rd i) ∧
          F_route_rd i ⊆ U_good ∧
          (F_route_rd i).card ≤ m * B.card * sroute d D ∧
          ∀ w ∈ Y_rd i, ∃ F_w : Finset V,
            w ∉ F_w ∧ F_w.card ≤ (m - 1) * srest d ∧
            ¬ ∃ S, IsAdmissibleHybrid H B W_route W_abs U_good A d D
              (F_sat_rd i) F_w (F_route_rd i) w S) := by
  classical
  intro k
  induction k with
  | zero =>
    let st₀ : HybridState V := ⟨fun _ => [], ∅⟩
    have hvalid₀ : ValidState H B W_route W_abs U_good A d D m st₀ :=
      ⟨Finset.empty_subset _, fun _ _ => by simp [st₀], by simp [st₀],
        fun _ _ => by simp [st₀], fun _ _ => by simp [st₀], by simp [st₀], by simp [st₀]⟩
    refine ⟨st₀, ∅, B, Fin.elim0, Fin.elim0, Fin.elim0, hvalid₀,
      Finset.disjoint_empty_left _, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, by simp, by simp, fun _ _ => by simp [st₀, unionB],
      by simp, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨st, G_acc, X_cur, Y_rd, F_sat_rd, F_route_rd, hvalid, hGX, hGY, hXY, hYpw, hunion,
        hG_len, hload, hX_decay, hY_spec⟩ := ih
    have hX_sub : X_cur ⊆ B := hunion ▸ Finset.subset_union_right
    obtain ⟨st', G_r, B_raw, F_sat, Δ, hvalid', _, hGB, hstep_union, h𝒮', hΔ_zero, hGr_len,
        hload_r, h4F, hBraw_fail⟩ :=
      hybrid_round H B W_route W_abs U_good A d D m hd hm X_cur hX_sub st hvalid
    let Y_r : Finset V := B_raw \ F_sat
    let X_next : Finset V := B_raw ∩ F_sat
    have hGr_sub : G_r ⊆ X_cur := hstep_union ▸ Finset.subset_union_left
    have hYr_sub : Y_r ⊆ X_cur := Finset.sdiff_subset.trans (hstep_union ▸ Finset.subset_union_right)
    have hXn_sub : X_next ⊆ X_cur := Finset.inter_subset_left.trans (hstep_union ▸ Finset.subset_union_right)
    have hsplit : G_r ∪ Y_r ∪ X_next = X_cur := by
      rw [← hstep_union]; ext x
      simp only [Y_r, X_next, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hGrYr : Disjoint G_r Y_r := hGB.mono_right Finset.sdiff_subset
    have hGrXn : Disjoint G_r X_next := hGB.mono_right Finset.inter_subset_left
    have hYrXn : Disjoint Y_r X_next := Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    let G_new : Finset V := G_acc ∪ G_r
    let Y_new : Fin (k + 1) → Finset V := Fin.lastCases Y_r Y_rd
    let Fsat_new : Fin (k + 1) → Finset V := Fin.lastCases F_sat F_sat_rd
    let Froute_new : Fin (k + 1) → Finset V := Fin.lastCases st'.F_route F_route_rd
    refine ⟨st', G_new, X_next, Y_new, Fsat_new, Froute_new, hvalid',
      Finset.disjoint_union_left.mpr ⟨hGX.mono_right hXn_sub, hGrXn⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [Y_new, Fin.lastCases_last, G_new]
        exact Finset.disjoint_union_left.mpr ⟨hGX.mono_right hYr_sub, hGrYr⟩
      | cast j =>
        simp only [Y_new, Fin.lastCases_castSucc, G_new]
        exact Finset.disjoint_union_left.mpr ⟨hGY j, (hXY j).mono_left hGr_sub⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simp only [Y_new, Fin.lastCases_last]; exact hYrXn.symm
      | cast j => simp only [Y_new, Fin.lastCases_castSucc]; exact (hXY j).mono_left hXn_sub
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact (hij rfl).elim
        | cast j' =>
          simp only [Y_new, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact (hXY j').mono_left hYr_sub
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          simp only [Y_new, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact ((hXY i').mono_left hYr_sub).symm
        | cast j' =>
          simp only [Y_new, Fin.lastCases_castSucc]
          exact hYpw (fun h => hij (congrArg Fin.castSucc h))
    · ext x
      simp only [G_new, Y_new, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      have hx := Finset.ext_iff.mp hunion x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      rw [← hx]
      constructor
      · rintro (((hG | hGr) | ⟨i, hi⟩) | hXn)
        · exact Or.inl (Or.inl hG)
        · exact Or.inr (hGr_sub hGr)
        · induction i using Fin.lastCases with
          | last => simp only [Fin.lastCases_last] at hi; exact Or.inr (hYr_sub hi)
          | cast j => simp only [Fin.lastCases_castSucc] at hi; exact Or.inl (Or.inr ⟨j, hi⟩)
        · exact Or.inr (hXn_sub hXn)
      · rintro ((hG | ⟨j, hj⟩) | hX)
        · exact Or.inl (Or.inl (Or.inl hG))
        · exact Or.inl (Or.inr ⟨j.castSucc, by simpa using hj⟩)
        · rw [← hsplit] at hX
          simp only [Finset.mem_union] at hX
          rcases hX with (hGr | hYr) | hXn
          · exact Or.inl (Or.inl (Or.inr hGr))
          · exact Or.inl (Or.inr ⟨Fin.last k, by simpa using hYr⟩)
          · exact Or.inr hXn
    · intro w hw
      rcases Finset.mem_union.mp hw with hw_acc | hw_r
      · have hwNotX : w ∉ X_cur := Finset.disjoint_left.mp hGX hw_acc
        rw [h𝒮' w, hΔ_zero w hwNotX]
        exact hG_len w hw_acc
      · exact hGr_len w hw_r
    · intro z hzB
      have hsub : B.filter (fun w => z ∈ unionB B (st'.𝒮 w)) ⊆
          B.filter (fun w => z ∈ unionB B (st.𝒮 w)) ∪
          X_cur.filter (fun w => z ∈ unionB B (Δ w)) := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwB, hzw⟩
        rw [h𝒮' w, unionB_append, Finset.mem_union] at hzw
        rcases hzw with hzΔ | hzold
        · have hwX : w ∈ X_cur := by
            by_contra hnot
            rw [hΔ_zero w hnot] at hzΔ
            simp [unionB] at hzΔ
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwX, hzΔ⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwB, hzold⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le
        (B.filter (fun w => z ∈ unionB B (st.𝒮 w)))
        (X_cur.filter (fun w => z ∈ unionB B (Δ w)))
      have h3 := hload z hzB
      have h4 := hload_r z hzB
      rw [Nat.succ_mul]
      omega
    · have hXn_le_F : X_next.card ≤ F_sat.card := Finset.card_le_card Finset.inter_subset_right
      have hstep4 : 4 * X_next.card ≤ X_cur.card := by omega
      calc 4 ^ (k + 1) * X_next.card = 4 ^ k * (4 * X_next.card) := by ring
        _ ≤ 4 ^ k * X_cur.card := Nat.mul_le_mul_left _ hstep4
        _ ≤ B.card := hX_decay
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [Y_new, Fsat_new, Froute_new, Fin.lastCases_last]
        have hFroute_card : st'.F_route.card ≤ m * B.card * sroute d D := by
          have hsum_le : ∑ u ∈ B, (st'.𝒮 u).length ≤ m * B.card := by
            calc ∑ u ∈ B, (st'.𝒮 u).length
                ≤ ∑ _u ∈ B, m := Finset.sum_le_sum fun u hu => hvalid'.len_le u hu
              _ = B.card * m := by simp
              _ = m * B.card := Nat.mul_comm _ _
          exact le_trans hvalid'.F_route_card (Nat.mul_le_mul_right _ hsum_le)
        refine ⟨Finset.sdiff_disjoint, hvalid'.F_route_sub, hFroute_card, fun w hwYr => ?_⟩
        have hwB_raw : w ∈ B_raw := (Finset.mem_sdiff.mp hwYr).1
        have hwB : w ∈ B := hX_sub (hYr_sub hwYr)
        rcases hBraw_fail w hwB_raw with ⟨hlen_lt, hno⟩
        refine ⟨unionB B (st'.𝒮 w), ?_, ?_, hno⟩
        · intro hwmem
          rcases mem_unionB.mp hwmem with ⟨S, hSin, hwSB⟩
          exact (hvalid'.mem_spec w hwB S hSin).2.1.1 (Finset.mem_inter.mp hwSB).1
        · calc (unionB B (st'.𝒮 w)).card
              ≤ (st'.𝒮 w).length * srest d :=
                card_unionB_le B (srest d) (st'.𝒮 w) fun S hS => (hvalid'.mem_spec w hwB S hS).2.2.1
            _ ≤ (m - 1) * srest d := Nat.mul_le_mul_right _ (by omega)
      | cast j =>
        simp only [Y_new, Fsat_new, Froute_new, Fin.lastCases_castSucc]
        exact hY_spec j

end GreedyHybridRounds

/-! ## 4. Single-Round Failure Bound (Helper 3 / Claim 2) -/

section RoundFailureBound

/-- Lift a walk in `deleteVerts K' Z₁_sub` staying in component `q` to a walk in `H[J q]` of the
same length and projected vertex list. -/
private lemma liftCompWalk {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {U_rem : Finset V}
    {Z₁_sub : Finset {x : V // x ∈ U_rem}}
    (q : (deleteVerts (H.induce (U_rem : Set V)) Z₁_sub).ConnectedComponent)
    {a b : {y : {x : V // x ∈ U_rem} // y ∉ Z₁_sub}}
    (p : (deleteVerts (H.induce (U_rem : Set V)) Z₁_sub).Walk a b)
    (ha : (deleteVerts (H.induce (U_rem : Set V)) Z₁_sub).connectedComponentMk a = q) :
    let Jq : Finset V := (compVerts (H.induce (U_rem : Set V)) Z₁_sub q).image Subtype.val
    ∃ (haJ : a.1.1 ∈ Jq) (hbJ : b.1.1 ∈ Jq)
      (p' : (H.induce (Jq : Set V)).Walk ⟨a.1.1, haJ⟩ ⟨b.1.1, hbJ⟩),
      p'.length = p.length ∧
      p'.support.map Subtype.val = p.support.map (fun z => z.1.1) := by
  intro Jq
  induction p with
  | @nil u =>
    have huJ : u.1.1 ∈ Jq := Finset.mem_image.mpr ⟨u.1, mem_compVerts.mpr ⟨u.2, ha⟩, rfl⟩
    exact ⟨huJ, huJ, Walk.nil, rfl, rfl⟩
  | @cons u v w hadj p' ih =>
    have hv : (deleteVerts (H.induce (U_rem : Set V)) Z₁_sub).connectedComponentMk v = q :=
      (ConnectedComponent.sound hadj.reachable).symm.trans ha
    obtain ⟨hvJ, hwJ, q', hlen, hsupp⟩ := ih hv
    have huJ : u.1.1 ∈ Jq := Finset.mem_image.mpr ⟨u.1, mem_compVerts.mpr ⟨u.2, ha⟩, rfl⟩
    have hadj' : (H.induce (Jq : Set V)).Adj ⟨u.1.1, huJ⟩ ⟨v.1.1, hvJ⟩ := hadj
    exact ⟨huJ, hwJ, Walk.cons hadj' q', congrArg (· + 1) hlen, congrArg (u.1.1 :: ·) hsupp⟩

/-- Intrinsic diameter bound `≤ D` on each projected cluster `J q` of `deleteVerts K' Z₁_sub`. -/
private lemma comp_diam_of_deleteVerts {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {D : ℕ} {U_rem : Finset V}
    {Z₁_sub : Finset {x : V // x ∈ U_rem}}
    (hZ₁_diam : ∀ u v : {y : {x : V // x ∈ U_rem} // y ∉ Z₁_sub},
      (deleteVerts (H.induce (U_rem : Set V)) Z₁_sub).Reachable u v →
      ∃ p : (deleteVerts (H.induce (U_rem : Set V)) Z₁_sub).Walk u v, p.IsPath ∧ p.length ≤ D)
    (q : (deleteVerts (H.induce (U_rem : Set V)) Z₁_sub).ConnectedComponent) :
    let Jq : Finset V := (compVerts (H.induce (U_rem : Set V)) Z₁_sub q).image Subtype.val
    ∀ a b : {x : V // x ∈ Jq},
      ∃ p : (H.induce (Jq : Set V)).Walk a b, p.IsPath ∧ p.length ≤ D := by
  intro Jq a b
  rcases Finset.mem_image.mp a.2 with ⟨a₀, ha₀_mem, ha₀_val⟩
  rcases mem_compVerts.mp ha₀_mem with ⟨ha₀_notZ, ha₀_q⟩
  rcases Finset.mem_image.mp b.2 with ⟨b₀, hb₀_mem, hb₀_val⟩
  rcases mem_compVerts.mp hb₀_mem with ⟨hb₀_notZ, hb₀_q⟩
  have hreach : (deleteVerts (H.induce (U_rem : Set V)) Z₁_sub).Reachable
      ⟨a₀, ha₀_notZ⟩ ⟨b₀, hb₀_notZ⟩ :=
    ConnectedComponent.exact (ha₀_q.trans hb₀_q.symm)
  obtain ⟨p, hp_path, hp_len⟩ := hZ₁_diam ⟨a₀, ha₀_notZ⟩ ⟨b₀, hb₀_notZ⟩ hreach
  obtain ⟨haJ, hbJ, q', hq'_len, hq'_supp⟩ := liftCompWalk q p ha₀_q
  have ha_eq : (⟨a₀.1, haJ⟩ : {x : V // x ∈ Jq}) = a := Subtype.ext ha₀_val
  have hb_eq : (⟨b₀.1, hbJ⟩ : {x : V // x ∈ Jq}) = b := Subtype.ext hb₀_val
  have hnodup_map : (q'.support.map Subtype.val).Nodup := by
    rw [hq'_supp]
    exact hp_path.support_nodup.map (fun x y hEq => Subtype.ext (Subtype.ext hEq))
  have hlifted_path : q'.IsPath :=
    Walk.IsPath.mk' (List.Nodup.of_map Subtype.val hnodup_map)
  refine ⟨q'.copy ha_eq hb_eq, isPath_copy_of_isPath hlifted_path ha_eq hb_eq, ?_⟩
  rw [Walk.length_copy, hq'_len]
  exact hp_len

/-- Toughness bound on the component count `M = c(K' - Z₁)` (eq. (6) of Lemma 4.3). -/
private lemma comp_count_bound_of_tough {V : Type*} [Fintype V] [DecidableEq V]
    {n D : ℕ} {T : ℝ} {H : SimpleGraph V}
    {W_route U_good Z_mid F_route : Finset V}
    (hT : 0 < T) (hlogn_pos : 0 < Real.log (n : ℝ)) (hD_pos : 0 < (D : ℝ))
    (hdisj_UZ : Disjoint U_good Z_mid)
    (hUZ_union : U_good ∪ Z_mid = W_route)
    (hWtough : IsTough (H.induce (W_route : Set V)) T)
    (Z₁_sub : Finset {x : V // x ∈ U_good \ F_route})
    (hZ₁_card : (Z₁_sub.card : ℝ) ≤
      (60 * Real.log (n : ℝ) / (D : ℝ)) * (W_route.card : ℝ)) :
    let K' := H.induce ((U_good \ F_route : Finset V) : Set V)
    let M : ℕ := numComponents (deleteVerts K' Z₁_sub)
    let E : ℕ := F_route.card + Z_mid.card
    (M : ℝ) ≤ 1 + ((E : ℝ) + (60 * Real.log (n : ℝ) / (D : ℝ)) * (W_route.card : ℝ)) / T := by
  intro K' M E
  by_cases hM2 : 2 ≤ M
  · let Z₁ : Finset V := Z₁_sub.image Subtype.val
    let S_all : Finset V := F_route ∪ Z_mid ∪ Z₁
    let S_del : Finset {v : V // v ∈ W_route} := S_all.subtype (· ∈ W_route)
    have hUrem_sub_W : U_good \ F_route ⊆ W_route :=
      Finset.sdiff_subset.trans (hUZ_union ▸ Finset.subset_union_left)
    let eVert : {y : {x : V // x ∈ U_good \ F_route} // y ∉ Z₁_sub} ≃
        {w : {v : V // v ∈ W_route} // w ∉ S_del} :=
      { toFun := fun y =>
          ⟨⟨y.1.1, hUrem_sub_W y.1.2⟩, by
            intro hmem
            have hS := Finset.mem_subtype.mp hmem
            simp only [S_all, Z₁, Finset.mem_union, Finset.mem_image] at hS
            rcases Finset.mem_sdiff.mp y.1.2 with ⟨hyU, hyNotF⟩
            rcases hS with (hF | hZ) | ⟨z, hz, hzEq⟩
            · exact hyNotF hF
            · exact Finset.disjoint_left.mp hdisj_UZ hyU hZ
            · exact y.2 (Subtype.ext hzEq ▸ hz)⟩
        invFun := fun w =>
          have hwNotS : w.1.1 ∉ S_all := fun h => w.2 (Finset.mem_subtype.mpr h)
          have hwUrem : w.1.1 ∈ U_good \ F_route := by
            have hwUZ : w.1.1 ∈ U_good ∪ Z_mid := hUZ_union.symm ▸ w.1.2
            rcases Finset.mem_union.mp hwUZ with hwU | hwZ
            · exact Finset.mem_sdiff.mpr ⟨hwU, fun hF =>
                hwNotS (Finset.mem_union_left _ (Finset.mem_union_left _ hF))⟩
            · exact (hwNotS (Finset.mem_union_left _ (Finset.mem_union_right _ hwZ))).elim
          ⟨⟨w.1.1, hwUrem⟩, fun hZ₁ =>
            hwNotS (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨w.1.1, hwUrem⟩, hZ₁, rfl⟩))⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
    let iso : deleteVerts K' Z₁_sub ≃g deleteVerts (H.induce (W_route : Set V)) S_del :=
      { toEquiv := eVert, map_rel_iff' := Iff.rfl }
    have hMc : numComponents (deleteVerts (H.induce (W_route : Set V)) S_del) = M :=
      (numComponents_congr iso).symm
    have htough_M : T * (M : ℝ) ≤ (S_del.card : ℝ) := by
      rw [← hMc]; exact hWtough S_del (hMc.symm ▸ hM2)
    have hSdel_le : S_del.card ≤ E + Z₁_sub.card := by
      have h1 : S_del.card ≤ S_all.card := by
        calc S_del.card = (S_del.image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ S_all.card := Finset.card_le_card fun v hv => by
              rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
              exact Finset.mem_subtype.mp hx
      have h2 : S_all.card ≤ F_route.card + Z_mid.card + Z₁.card :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have h3 : Z₁.card ≤ Z₁_sub.card := Finset.card_image_le
      omega
    have hSdel_leR : (S_del.card : ℝ) ≤
        (E : ℝ) + (60 * Real.log (n : ℝ) / (D : ℝ)) * (W_route.card : ℝ) := by
      have hcast : (S_del.card : ℝ) ≤ (E : ℝ) + (Z₁_sub.card : ℝ) := by exact_mod_cast hSdel_le
      linarith
    have hM_div : (M : ℝ) ≤
        ((E : ℝ) + (60 * Real.log (n : ℝ) / (D : ℝ)) * (W_route.card : ℝ)) / T :=
      (le_div_iff₀ hT).mpr (by linarith)
    linarith
  · have hM1 : (M : ℝ) ≤ 1 := by exact_mod_cast (show M ≤ 1 by omega)
    have hrhs_nn : 0 ≤ ((E : ℝ) + (60 * Real.log (n : ℝ) / (D : ℝ)) * (W_route.card : ℝ)) / T := by
      positivity
    linarith

/-- Bipartite auxiliary graph between independent roots `I` and routing clusters `Comp`, with an
edge `(w, q)` iff some `v ∈ N'' ∩ J q` has `owner v = w`. -/
private def auxBipGraph {V Comp : Type*}
    (I N'' : Finset V) (J : Comp → Finset V) (owner : V → V) :
    SimpleGraph ({x : V // x ∈ I} ⊕ Comp) where
  Adj a b :=
    match a, b with
    | Sum.inl w, Sum.inr q => ∃ v ∈ N'', v ∈ J q ∧ owner v = w.1
    | Sum.inr q, Sum.inl w => ∃ v ∈ N'', v ∈ J q ∧ owner v = w.1
    | _, _ => False
  symm := ⟨fun a b h => by cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun a h => by cases a <;> exact h⟩

/-- When each `w ∈ I` has at most one neighbor in each cluster `J q`, the bipartite auxiliary graph
`auxBipGraph` has exactly `|N''|` edges and `|I| + |Comp| ≤ n` vertices. -/
private lemma auxBipGraph_card_and_edges {V Comp : Type*} [Fintype V] [DecidableEq V]
    [Fintype Comp] [DecidableEq Comp]
    {n : ℕ} {H : SimpleGraph V} {I U_rem N'' : Finset V} {J : Comp → Finset V}
    {owner : V → V}
    (hcard_le : Fintype.card V ≤ n)
    (hdisj_IU : Disjoint I U_rem)
    (hJ_sub : ∀ q, J q ⊆ U_rem)
    (hJ_ne : ∀ q, (J q).Nonempty)
    (hJ_disj : Pairwise (fun q₁ q₂ => Disjoint (J q₁) (J q₂)))
    (howner_mem : ∀ v ∈ N'', owner v ∈ I)
    (howner_adj : ∀ v ∈ N'', H.Adj (owner v) v)
    (hN''_cov : ∀ v ∈ N'', ∃ q : Comp, v ∈ J q)
    (huniq_nbr : ∀ w ∈ I, ∀ q : Comp, ∀ x ∈ J q, ∀ y ∈ J q, H.Adj w x → H.Adj w y → x = y) :
    let G_aux := auxBipGraph I N'' J owner
    Fintype.card ({x : V // x ∈ I} ⊕ Comp) = I.card + Fintype.card Comp ∧
    Fintype.card ({x : V // x ∈ I} ⊕ Comp) ≤ n ∧
    (∀ a b, G_aux.Adj a b → (a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft)) ∧
    Nat.card G_aux.edgeSet = N''.card := by
  classical
  intro G_aux
  have hcard_eq : Fintype.card ({x : V // x ∈ I} ⊕ Comp) = I.card + Fintype.card Comp := by
    rw [Fintype.card_sum, Fintype.card_coe]
  have hM_le_U : Fintype.card Comp ≤ U_rem.card := by
    calc Fintype.card Comp
        = ∑ _q : Comp, 1 := by simp
      _ ≤ ∑ q : Comp, (J q).card := Finset.sum_le_sum fun q _ => Finset.card_pos.mpr (hJ_ne q)
      _ = (Finset.univ.biUnion J).card :=
          (Finset.card_biUnion fun q₁ _ q₂ _ hne => hJ_disj hne).symm
      _ ≤ U_rem.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun q _ => hJ_sub q)
  have hcard_n : Fintype.card ({x : V // x ∈ I} ⊕ Comp) ≤ n := by
    rw [hcard_eq]
    have hIU : I.card + U_rem.card = (I ∪ U_rem).card :=
      (Finset.card_union_of_disjoint hdisj_IU).symm
    have hIU_le : (I ∪ U_rem).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  have hbip : ∀ a b, G_aux.Adj a b → (a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft) := by
    intro a b hadj
    dsimp only [G_aux, auxBipGraph] at hadj
    cases a <;> cases b <;> first | exact hadj.elim | simp
  have hedges : Nat.card G_aux.edgeSet = N''.card := by
    have hcard_ef : Nat.card G_aux.edgeSet = G_aux.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset, Set.toFinset_card]
    rw [hcard_ef]
    symm
    refine Finset.card_bij
      (fun (v : V) (hv : v ∈ N'') =>
        s(Sum.inl ⟨owner v, howner_mem v hv⟩, Sum.inr (hN''_cov v hv).choose)) ?_ ?_ ?_
    · intro v hv
      exact G_aux.mem_edgeFinset.mpr ⟨v, hv, (hN''_cov v hv).choose_spec, rfl⟩
    · intro v₁ hv₁ v₂ hv₂ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have hw_eq : owner v₁ = owner v₂ := congrArg Subtype.val (Sum.inl.inj h1)
        have hq_eq : (hN''_cov v₁ hv₁).choose = (hN''_cov v₂ hv₂).choose := Sum.inr.inj h2
        exact huniq_nbr (owner v₁) (howner_mem v₁ hv₁) (hN''_cov v₁ hv₁).choose
          v₁ (hN''_cov v₁ hv₁).choose_spec v₂ (hq_eq ▸ (hN''_cov v₂ hv₂).choose_spec)
          (howner_adj v₁ hv₁) (hw_eq ▸ howner_adj v₂ hv₂)
      · cases h1
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G_aux.Adj a b := G_aux.mem_edgeFinset.mp he
        cases a with
        | inl w =>
          cases b with
          | inl _ => exact hadj.elim
          | inr q =>
            rcases hadj with ⟨v, hv, hvq, hown⟩
            have hq_eq : (hN''_cov v hv).choose = q := by
              by_contra hne
              exact Finset.disjoint_left.mp (hJ_disj hne) (hN''_cov v hv).choose_spec hvq
            refine ⟨v, hv, ?_⟩
            simp [hq_eq, hown]
        | inr q =>
          cases b with
          | inl w =>
            rcases hadj with ⟨v, hv, hvq, hown⟩
            have hq_eq : (hN''_cov v hv).choose = q := by
              by_contra hne
              exact Finset.disjoint_left.mp (hJ_disj hne) (hN''_cov v hv).choose_spec hvq
            refine ⟨v, hv, ?_⟩
            rw [Sym2.eq_swap]
            simp [hq_eq, hown]
          | inr _ => exact hadj.elim
  exact ⟨hcard_eq, hcard_n, hbip, hedges⟩

/-- If `e(G_aux) > 20 * f_hyb * (|I| + |Comp|)`, Lemma 2.5 + deleting `F_w` + Lemma 4.2 produce an
admissible hybrid multi-path absorber for some root `w₀ ∈ I`, contradicting `hfail`. -/
private lemma contra_of_dense_aux_core {V Comp : Type*} [Fintype V] [DecidableEq V]
    [Fintype Comp] [DecidableEq Comp]
    {n D m : ℕ} {H : SimpleGraph V}
    {B W_route W_abs U_good F_sat F_route Y I N'' : Finset V} {A : V → Finset V}
    {J : Comp → Finset V} {owner : V → V}
    (hn : 5 ≤ n) (hD_ge1 : 1 ≤ D)
    (hdisj_BWroute : Disjoint B W_route) (hdisj_BWabs : Disjoint B W_abs)
    (hdisj_W : Disjoint W_route W_abs) (hUgood_sub : U_good ⊆ W_route)
    (hA_abs : ∀ v ∈ U_good, Absorber H v (A v))
    (hA_sub : ∀ v ∈ U_good, A v ⊆ W_abs)
    (hA_disj : ∀ u ∈ U_good, ∀ v ∈ U_good, u ≠ v → Disjoint (A u) (A v))
    (hY_sub : Y ⊆ B) (hY_Fsat : Disjoint Y F_sat) (hI_sub : I ⊆ Y)
    (hJ_sub : ∀ q, J q ⊆ U_good \ F_route)
    (hJ_ne : ∀ q, (J q).Nonempty)
    (hJ_disj : Pairwise (fun q₁ q₂ => Disjoint (J q₁) (J q₂)))
    (hJ_diam : ∀ (q : Comp) (a b : {x : V // x ∈ J q}),
      ∃ p : (H.induce (J q : Set V)).Walk a b, p.IsPath ∧ p.length ≤ D)
    (howner_adj : ∀ v ∈ N'', H.Adj (owner v) v)
    (hVaux_le_n : Fintype.card ({x : V // x ∈ I} ⊕ Comp) ≤ n)
    (hfail : ∀ w ∈ Y, ∃ F_w : Finset V,
      w ∉ F_w ∧ F_w.card ≤ (m - 1) * srest (Daux n) ∧
      ¬ ∃ S, IsAdmissibleHybrid H B W_route W_abs U_good A (Daux n) D F_sat F_w F_route w S)
    (hedges : 20 * (m * srest (Daux n) + shyb (Daux n)) *
        Fintype.card ({x : V // x ∈ I} ⊕ Comp) <
        Nat.card (auxBipGraph I N'' J owner).edgeSet) :
    False := by
  classical
  set d : ℕ := Daux n
  set f_hyb : ℕ := m * srest d + shyb d
  set G_aux := auxBipGraph I N'' J owner
  have hd : 77 ≤ d := Daux_ge_of_five_le hn
  have hf_pos : 1 ≤ f_hyb := by unfold f_hyb shyb; nlinarith
  obtain ⟨U_aux, hU_card, hU_deg, hU_rob⟩ :=
    exists_dense_robust_core n f_hyb G_aux hn hf_pos hVaux_le_n hedges
  let J_aux := G_aux.induce (U_aux : Set ({x : V // x ∈ I} ⊕ Comp))
  -- Pick a root `w₀ ∈ I_core` from any edge of `J_aux`
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < U_aux.card)
  have hdeg₀ : 0 < Nat.card (J_aux.neighborSet ⟨z₀, hz₀⟩) :=
    lt_of_le_of_lt (Nat.zero_le _) (hU_deg ⟨z₀, hz₀⟩)
  obtain ⟨y₀, hy₀⟩ := (Nat.card_pos_iff.mp hdeg₀).1
  have hadj₀ : G_aux.Adj z₀ y₀.1 := hy₀
  obtain ⟨w₀_sub, hw₀_U⟩ : ∃ w : {x : V // x ∈ I}, Sum.inl w ∈ U_aux := by
    cases hz : z₀ with
    | inl w => exact ⟨w, hz ▸ hz₀⟩
    | inr q =>
      cases hy : y₀.1 with
      | inl w => exact ⟨w, hy ▸ y₀.2⟩
      | inr q' => rw [hz, hy] at hadj₀; exact hadj₀.elim
  obtain ⟨F_w, hw₀_not_Fw, hFw_card, hFw_no⟩ := hfail w₀_sub.1 (hI_sub w₀_sub.2)
  -- Delete `Del := {z ∈ U_aux | z = Sum.inl u with u.1 ∈ F_w}` from `J_aux`
  let Del : Finset {z : {x : V // x ∈ I} ⊕ Comp // z ∈ U_aux} :=
    Finset.univ.filter fun z => match z.1 with | Sum.inl u => u.1 ∈ F_w | Sum.inr _ => False
  have hDel_card : Del.card ≤ m * srest d := by
    have hle_Fw : Del.card ≤ F_w.card := by
      refine Finset.card_le_card_of_injOn
        (fun z => match z.1 with | Sum.inl u => u.1 | Sum.inr _ => w₀_sub.1) ?_ ?_
      · intro z hz
        have hpred := (Finset.mem_filter.mp hz).2
        dsimp only
        cases h : z.1 with
        | inl u => rw [h] at hpred; exact hpred
        | inr _ => rw [h] at hpred; exact hpred.elim
      · intro z₁ hz₁ z₂ hz₂ hEq
        have h1 := (Finset.mem_filter.mp hz₁).2
        have h2 := (Finset.mem_filter.mp hz₂).2
        dsimp only at hEq
        cases hz1 : z₁.1 with
        | inr _ => rw [hz1] at h1; exact h1.elim
        | inl u₁ =>
          cases hz2 : z₂.1 with
          | inr _ => rw [hz2] at h2; exact h2.elim
          | inl u₂ =>
            rw [hz1, hz2] at hEq
            exact Subtype.ext (hz1.trans (congrArg Sum.inl (Subtype.ext hEq) |>.trans hz2.symm))
    have hmono : (m - 1) * srest d ≤ m * srest d := Nat.mul_le_mul_right _ (Nat.sub_le m 1)
    omega
  have hJ'_rob : IsRobust (deleteVerts J_aux Del) d (shyb d) := by
    have hsum : shyb d + m * srest d = f_hyb := by dsimp only [f_hyb]; omega
    exact (hsum ▸ hU_rob).of_deleteVerts hDel_card
  -- Repackage `deleteVerts J_aux Del` onto `{x : V // x ∈ Istar} ⊕ ι`
  let Istar : Finset V := I.filter fun x => ∃ hx : x ∈ I, Sum.inl ⟨x, hx⟩ ∈ U_aux ∧ x ∉ F_w
  let Jstar : Finset Comp := Finset.univ.filter fun q => Sum.inr q ∈ U_aux
  let ι := {q : Comp // q ∈ Jstar}
  have hIstar_sub_I : Istar ⊆ I := Finset.filter_subset _ _
  have hIstar_disj_Fw : Disjoint Istar F_w := Finset.disjoint_left.mpr fun x hx hxF =>
    ((Finset.mem_filter.mp hx).2).choose_spec.2 hxF
  have hw₀_Istar : w₀_sub.1 ∈ Istar :=
    Finset.mem_filter.mpr ⟨w₀_sub.2, w₀_sub.2, hw₀_U, hw₀_not_Fw⟩
  let eIso : {z : {x : {v : V // v ∈ I} ⊕ Comp // x ∈ U_aux} // z ∉ Del} ≃
      {x : V // x ∈ Istar} ⊕ ι :=
    { toFun := fun z =>
        match hz : z.1.1 with
        | Sum.inl u =>
          Sum.inl ⟨u.1, Finset.mem_filter.mpr ⟨u.2, u.2, hz ▸ z.1.2, fun huF =>
            z.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hz, huF]⟩)⟩⟩
        | Sum.inr q =>
          Sum.inr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz ▸ z.1.2⟩⟩
      invFun := fun s =>
        match s with
        | Sum.inl x =>
          have hx := (Finset.mem_filter.mp x.2).2
          ⟨⟨Sum.inl ⟨x.1, hx.choose⟩, hx.choose_spec.1⟩, fun hmem =>
            hx.choose_spec.2 (by simpa [Del] using hmem)⟩
        | Sum.inr q =>
          ⟨⟨Sum.inr q.1, (Finset.mem_filter.mp q.2).2⟩, fun hmem => by simp [Del] at hmem⟩
      left_inv := fun z => by
        rcases z with ⟨⟨v, hvU⟩, hvD⟩
        cases v <;> rfl
      right_inv := fun s => by
        cases s <;> rfl }
  let J'_graph : SimpleGraph ({x : V // x ∈ Istar} ⊕ ι) :=
    SimpleGraph.comap eIso.symm (deleteVerts J_aux Del)
  let iso : deleteVerts J_aux Del ≃g J'_graph :=
    { toEquiv := eIso
      map_rel_iff' := fun {a b} => by simp [J'_graph] }
  have hJ'_graph_rob : IsRobust J'_graph d (shyb d) := hJ'_rob.of_iso iso
  have hJ'_card_ge : shyb d + 2 ≤ Fintype.card ({x : V // x ∈ Istar} ⊕ ι) := by
    rw [← Fintype.card_congr eIso, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe]
    have hshyb_ge : 2 ≤ shyb d := by unfold shyb; nlinarith
    omega
  have hJ'_graph_deg : ∀ z, shyb d < Nat.card (J'_graph.neighborSet z) :=
    hJ'_graph_rob.degree_gt hJ'_card_ge
  have hJ'_bip : ∀ a b, J'_graph.Adj a b → (a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft) := by
    intro a b hadj
    cases a <;> cases b <;> first | exact hadj.elim | simp
  have hadj_iff : ∀ (x : {v : V // v ∈ Istar}) (q : ι),
      J'_graph.Adj (Sum.inl x) (Sum.inr q) ↔
        ∃ v ∈ N'', v ∈ J q.1 ∧ owner v = x.1 := fun _ _ => Iff.rfl
  let π : {x : V // x ∈ Istar} → ι → V := fun x q =>
    if h : J'_graph.Adj (Sum.inl x) (Sum.inr q) then ((hadj_iff x q).mp h).choose else x.1
  have hπ_spec : ∀ (x : {v : V // v ∈ Istar}) (q : ι),
      J'_graph.Adj (Sum.inl x) (Sum.inr q) → π x q ∈ J q.1 ∧ H.Adj x.1 (π x q) := by
    intro x q hadj
    simp only [π, hadj, ↓reduceDIte]
    set v : V := ((hadj_iff x q).mp hadj).choose
    have hs : v ∈ N'' ∧ v ∈ J q.1 ∧ owner v = x.1 := ((hadj_iff x q).mp hadj).choose_spec
    refine ⟨hs.2.1, ?_⟩
    rw [← hs.2.2]
    exact howner_adj v hs.1
  have hπ_inj : ∀ (x₁ x₂ : {v : V // v ∈ Istar}) (q₁ q₂ : ι),
      J'_graph.Adj (Sum.inl x₁) (Sum.inr q₁) → J'_graph.Adj (Sum.inl x₂) (Sum.inr q₂) →
      π x₁ q₁ = π x₂ q₂ → x₁ = x₂ ∧ q₁ = q₂ := by
    intro x₁ x₂ q₁ q₂ h1 h2 hEq
    simp only [π, h1, h2, ↓reduceDIte] at hEq
    have hs1 := ((hadj_iff x₁ q₁).mp h1).choose_spec
    have hs2 := ((hadj_iff x₂ q₂).mp h2).choose_spec
    have hx_eq : x₁ = x₂ := Subtype.ext (hs1.2.2.symm.trans ((congrArg owner hEq).trans hs2.2.2))
    have hq_eq : q₁ = q₂ := Subtype.ext (by
      by_contra hne
      exact Finset.disjoint_left.mp (hJ_disj hne) hs1.2.1 (hEq ▸ hs2.2.1))
    exact ⟨hx_eq, hq_eq⟩
  let U_rem : Finset V := U_good \ F_route
  have hIstar_sub_B : Istar ⊆ B := (hIstar_sub_I.trans hI_sub).trans hY_sub
  have hUrem_sub_W : U_rem ⊆ W_route := Finset.sdiff_subset.trans hUgood_sub
  have hbiJ_sub_Ugood : Finset.univ.biUnion (fun q : ι => J q.1) ⊆ U_good :=
    Finset.biUnion_subset.mpr fun q _ => (hJ_sub q.1).trans Finset.sdiff_subset
  obtain ⟨S_w, U_swap, hmpa, hSw_sub, hSw_Icard, _, hSw_Ucard, hUswap_sub, hSw_Wabs⟩ :=
    exists_hybrid_multipath_switch n D hn hD_ge1 H Istar U_rem W_abs
      (hdisj_BWroute.mono hIstar_sub_B hUrem_sub_W)
      (hdisj_BWabs.mono_left hIstar_sub_B)
      (hdisj_W.mono_left hUrem_sub_W)
      (fun q : ι => J q.1) (fun q => hJ_sub q.1) (fun q => hJ_ne q.1)
      (fun q₁ q₂ hne => hJ_disj (fun h => hne (Subtype.ext h)))
      (fun q => hJ_diam q.1)
      A
      (fun v hv => hA_abs v (hbiJ_sub_Ugood hv))
      (fun v hv => hA_sub v (hbiJ_sub_Ugood hv))
      (fun u hu v hv => hA_disj u (hbiJ_sub_Ugood hu) v (hbiJ_sub_Ugood hv))
      J'_graph hJ'_bip hJ'_graph_rob hJ'_graph_deg π hπ_spec hπ_inj ⟨w₀_sub.1, hw₀_Istar⟩
  have hSw_inter_B : S_w ∩ B = S_w ∩ Istar := by
    ext z
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hzS, hzB⟩
      rcases Finset.mem_union.mp (hSw_sub hzS) with hIU | hzWabs
      · rcases Finset.mem_union.mp hIU with hzIe | hzUrem
        · exact ⟨hzS, (Finset.mem_erase.mp hzIe).2⟩
        · exact (Finset.disjoint_left.mp hdisj_BWroute hzB (hUrem_sub_W hzUrem)).elim
      · exact (Finset.disjoint_left.mp hdisj_BWabs hzB hzWabs).elim
    · rintro ⟨hzS, hzI⟩
      exact ⟨hzS, hIstar_sub_B hzI⟩
  have hSw_inter_Wroute : S_w ∩ W_route = S_w ∩ U_rem := by
    ext z
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hzS, hzR⟩
      rcases Finset.mem_union.mp (hSw_sub hzS) with hIU | hzWabs
      · rcases Finset.mem_union.mp hIU with hzIe | hzUrem
        · exact (Finset.disjoint_left.mp hdisj_BWroute
            (hIstar_sub_B (Finset.mem_erase.mp hzIe).2) hzR).elim
        · exact ⟨hzS, hzUrem⟩
      · exact (Finset.disjoint_left.mp hdisj_W hzR hzWabs).elim
    · rintro ⟨hzS, hzUrem⟩
      exact ⟨hzS, hUrem_sub_W hzUrem⟩
  apply hFw_no
  refine ⟨S_w, ?_, hmpa, ?_, ?_, ?_, ?_, ?_, U_swap, ?_, hSw_Wabs⟩
  · intro z hz
    rcases Finset.mem_union.mp (hSw_sub hz) with hIU | hzWabs
    · rcases Finset.mem_union.mp hIU with hzIe | hzUrem
      · exact Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzIe).1,
            hIstar_sub_B (Finset.mem_erase.mp hzIe).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hUrem_sub_W hzUrem))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hzWabs)
  · rw [hSw_inter_B]
    exact hY_Fsat.mono_left (Finset.inter_subset_right.trans (hIstar_sub_I.trans hI_sub))
  · rw [hSw_inter_B]
    exact hIstar_disj_Fw.mono_left Finset.inter_subset_right
  · rw [hSw_inter_B]; exact hSw_Icard
  · rw [hSw_inter_Wroute]; exact Finset.inter_subset_right
  · rw [hSw_inter_Wroute]; exact hSw_Ucard
  · rw [hSw_inter_Wroute]; exact hUswap_sub

/-- **Helper 3 (Claim 2 of Lemma 4.3):** Single-round failure bound for the unsaturated failure set
`Y` at the end of a greedy round. -/
private lemma hybrid_pass_round_failure_bound {V : Type u} [Fintype V] [DecidableEq V]
    (hLdd : MpxLddHyp.{u})
    (n D m : ℕ) (K P T t : ℝ) (H : SimpleGraph V)
    (B W_route W_abs U_good Z_mid Y F_sat F_route : Finset V) (A : V → Finset V)
    (hn : 5 ≤ n) (hcard : Fintype.card V ≤ n)
    (hD : (120 : ℝ) * Real.log (n : ℝ) ≤ (D : ℝ))
    (hK : 0 < K) (hP : 0 < P) (hT : 0 < T) (ht : 0 < t)
    (hdisj_BWroute : Disjoint B W_route) (hdisj_BWabs : Disjoint B W_abs)
    (hdisj_W : Disjoint W_route W_abs) (hdisj_UZ : Disjoint U_good Z_mid)
    (hUZ_union : U_good ∪ Z_mid = W_route)
    (hA_abs : ∀ v ∈ U_good, Absorber H v (A v))
    (hA_sub : ∀ v ∈ U_good, A v ⊆ W_abs)
    (hA_disj : ∀ u ∈ U_good, ∀ v ∈ U_good, u ≠ v → Disjoint (A u) (A v))
    (hhered : ∀ S : Finset V, S ⊆ B → (S.card : ℝ) ≤ K * (indepNum (H.induce (S : Set V)) : ℝ))
    (hWtough : IsTough (H.induce (W_route : Set V)) T)
    (hWexp : ∀ I : Finset V, I ⊆ B → IsIndepSet H I →
      (1 / 2 : ℝ) * P * t * (I.card : ℝ) ≤ ((extNeighbors H I ∩ W_route).card : ℝ))
    (hPt : (160 * ((m * srest (Daux n) + shyb (Daux n) : ℕ) : ℝ)) ≤ P * t)
    (hTf : (80 * ((m * srest (Daux n) + shyb (Daux n) : ℕ) : ℝ)) ≤ T)
    (hY_sub : Y ⊆ B) (hY_Fsat : Disjoint Y F_sat)
    (hfail : ∀ w ∈ Y, ∃ F_w : Finset V,
      w ∉ F_w ∧ F_w.card ≤ (m - 1) * srest (Daux n) ∧
      ¬ ∃ S, IsAdmissibleHybrid H B W_route W_abs U_good A (Daux n) D F_sat F_w F_route w S) :
    let d : ℕ := Daux n
    let f_hyb : ℕ := m * srest d + shyb d
    let E : ℕ := F_route.card + Z_mid.card
    (Y.card : ℝ) ≤
      (K / (P * t)) *
        (8 * (E : ℝ) + 160 * (f_hyb : ℝ) +
          9600 * (f_hyb : ℝ) * Real.log (n : ℝ) * (W_route.card : ℝ) / ((D : ℝ) * T)) := by
  classical
  intro d f_hyb E
  obtain ⟨hlogn_pos, hD_ge1, hD_ge40, h60_le_half⟩ := D_bounds_of_ge_120_log hn hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hPt_pos : 0 < P * t := mul_pos hP ht
  have hd : 77 ≤ d := Daux_ge_of_five_le hn
  have hUgood_sub : U_good ⊆ W_route := hUZ_union ▸ Finset.subset_union_left
  rcases Y.eq_empty_or_nonempty with rfl | _
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨I, hI_sub, hI_indep, hI_card⟩ := exists_max_indepSet_subset H Y
  have hY_le_KI : (Y.card : ℝ) ≤ K * (I.card : ℝ) := by
    simpa [hI_card] using hhered Y hY_sub
  let U_rem : Finset V := U_good \ F_route
  let N' : Finset V := extNeighbors H I ∩ U_rem
  have hN'_lower : (1 / 2 : ℝ) * P * t * (I.card : ℝ) - (E : ℝ) ≤ (N'.card : ℝ) := by
    have hcov : extNeighbors H I ∩ W_route ⊆ N' ∪ F_route ∪ Z_mid := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvN, hvW⟩
      rcases Finset.mem_union.mp (hUZ_union.symm ▸ hvW) with hvU | hvZ
      · by_cases hvF : v ∈ F_route
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hvF)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨hvN, Finset.mem_sdiff.mpr ⟨hvU, hvF⟩⟩))
      · exact Finset.mem_union_right _ hvZ
    have hcard_cov : (extNeighbors H I ∩ W_route).card ≤ N'.card + E :=
      le_trans (Finset.card_le_card hcov)
        (le_trans (Finset.card_union_le _ _)
          (by have := Finset.card_union_le N' F_route; omega))
    have hcard_covR : ((extNeighbors H I ∩ W_route).card : ℝ) ≤ (N'.card : ℝ) + (E : ℝ) := by
      exact_mod_cast hcard_cov
    have hexp := hWexp I (hI_sub.trans hY_sub) hI_indep
    linarith
  rcases N'.eq_empty_or_nonempty with hN'_empty | hN'_ne
  · rw [hN'_empty, Finset.card_empty, Nat.cast_zero] at hN'_lower
    have hI_le : (I.card : ℝ) ≤ 2 * (E : ℝ) / (P * t) :=
      (le_div_iff₀ hPt_pos).mpr (by linarith)
    have hKI : (Y.card : ℝ) ≤ (K / (P * t)) * (2 * (E : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hI_le hK.le
      have heq : K * (2 * (E : ℝ) / (P * t)) = (K / (P * t)) * (2 * (E : ℝ)) := by ring
      linarith
    have hrest_nn : 0 ≤ (K / (P * t)) *
        (6 * (E : ℝ) + 160 * (f_hyb : ℝ) +
          9600 * (f_hyb : ℝ) * Real.log (n : ℝ) * (W_route.card : ℝ) / ((D : ℝ) * T)) := by
      positivity
    linarith
  · -- Nonempty `N'`: apply `hLdd` to `K' := H[U_rem]`
    let K' := H.induce (U_rem : Set V)
    let N'_sub : Finset {x : V // x ∈ U_rem} := N'.subtype (· ∈ U_rem)
    have hN'_sub_card : N'_sub.card = N'.card := by
      rw [← Finset.card_image_of_injective N'_sub Subtype.val_injective]
      congr 1; ext v
      simp only [N'_sub, Finset.mem_image, Finset.mem_subtype, Subtype.exists]
      exact ⟨by rintro ⟨x, _, hx, rfl⟩; exact hx,
        fun hv => ⟨v, (Finset.mem_inter.mp hv).2, hv, rfl⟩⟩
    have hK'_pos : 1 ≤ Fintype.card {x : V // x ∈ U_rem} := by
      obtain ⟨v, hv⟩ := hN'_ne
      rw [Fintype.card_coe]
      exact Finset.card_pos.mpr ⟨v, (Finset.mem_inter.mp hv).2⟩
    have hK'_le : Fintype.card {x : V // x ∈ U_rem} ≤ n := by
      rw [Fintype.card_coe]
      exact le_trans (Finset.card_le_univ U_rem) hcard
    obtain ⟨Z₁_sub, hZ₁_diam, hZ₁_card_U, hZ₁_N'⟩ :=
      hLdd n D K' N'_sub hn hK'_pos hK'_le
        (Finset.card_pos.mp (hN'_sub_card ▸ Finset.card_pos.mpr hN'_ne)) hD_ge40
    have hUrem_le_W : (Fintype.card {x : V // x ∈ U_rem} : ℝ) ≤ (W_route.card : ℝ) := by
      rw [Fintype.card_coe]
      exact_mod_cast Finset.card_le_card (Finset.sdiff_subset.trans hUgood_sub)
    have hZ₁_card_W : (Z₁_sub.card : ℝ) ≤
        (60 * Real.log (n : ℝ) / (D : ℝ)) * (W_route.card : ℝ) :=
      le_trans hZ₁_card_U (mul_le_mul_of_nonneg_left hUrem_le_W (by positivity))
    let Z₁ : Finset V := Z₁_sub.image Subtype.val
    let N'' : Finset V := N' \ Z₁
    have hZ₁N'_eq : (Z₁ ∩ N').card = (Z₁_sub ∩ N'_sub).card := by
      refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).2⟩)
        ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
      · intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvZ, hvN⟩
        rcases Finset.mem_image.mp hvZ with ⟨z, hz, rfl⟩
        exact Finset.mem_inter.mpr ⟨hz, Finset.mem_subtype.mpr hvN⟩
      · intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzZ, hzN⟩
        exact ⟨z.1, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨z, hzZ, rfl⟩,
          Finset.mem_subtype.mp hzN⟩, Subtype.ext rfl⟩
    have hN''_half : (1 / 2 : ℝ) * (N'.card : ℝ) ≤ (N''.card : ℝ) := by
      have hsplit : N''.card + (Z₁ ∩ N').card = N'.card := by
        rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter N' Z₁
      have hsplitR : (N''.card : ℝ) + ((Z₁ ∩ N').card : ℝ) = (N'.card : ℝ) := by
        exact_mod_cast hsplit
      have hle : ((Z₁ ∩ N').card : ℝ) ≤ (1 / 2 : ℝ) * (N'.card : ℝ) := by
        rw [hZ₁N'_eq]
        calc ((Z₁_sub ∩ N'_sub).card : ℝ)
            ≤ (60 * Real.log (n : ℝ) / (D : ℝ)) * (N'_sub.card : ℝ) := hZ₁_N'
          _ = (60 * Real.log (n : ℝ) / (D : ℝ)) * (N'.card : ℝ) := by rw [hN'_sub_card]
          _ ≤ (1 / 2 : ℝ) * (N'.card : ℝ) :=
              mul_le_mul_of_nonneg_right h60_le_half (Nat.cast_nonneg _)
      linarith
    -- Components `Comp` and clusters `J q`
    let Comp := (deleteVerts K' Z₁_sub).ConnectedComponent
    let _ : Fintype Comp := Fintype.ofFinite _
    set M : ℕ := Fintype.card Comp
    have hM_eq : M = numComponents (deleteVerts K' Z₁_sub) := (numComponents_eq_fintype_card _).symm
    have hM_bound : (M : ℝ) ≤
        1 + ((E : ℝ) + (60 * Real.log (n : ℝ) / (D : ℝ)) * (W_route.card : ℝ)) / T :=
      hM_eq ▸ comp_count_bound_of_tough hT hlogn_pos hD_pos hdisj_UZ hUZ_union hWtough
        Z₁_sub hZ₁_card_W
    let J : Comp → Finset V := fun q => (compVerts K' Z₁_sub q).image Subtype.val
    have hJ_sub : ∀ q, J q ⊆ U_rem := fun q v hv => by
      rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
    have hJ_ne : ∀ q, (J q).Nonempty := fun q => (compVerts_nonempty K' Z₁_sub q).image _
    have hJ_disj : Pairwise (fun q₁ q₂ => Disjoint (J q₁) (J q₂)) := fun q₁ q₂ hne => by
      dsimp only
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rcases Finset.mem_image.mp hv₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨x₂, hx₂, hxEq⟩
      exact Finset.disjoint_left.mp (compVerts_pairwise_disjoint K' Z₁_sub hne)
        hx₁ (Subtype.ext hxEq ▸ hx₂)
    have hJ_diam : ∀ (q : Comp) (a b : {x : V // x ∈ J q}),
        ∃ p : (H.induce (J q : Set V)).Walk a b, p.IsPath ∧ p.length ≤ D :=
      fun q => comp_diam_of_deleteVerts hZ₁_diam q
    have hN''_cov : ∀ v ∈ N'', ∃ q : Comp, v ∈ J q := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvN', hvNotZ₁⟩
      have hvU : v ∈ U_rem := (Finset.mem_inter.mp hvN').2
      have hvNotSub : (⟨v, hvU⟩ : {x : V // x ∈ U_rem}) ∉ Z₁_sub :=
        fun h => hvNotZ₁ (Finset.mem_image.mpr ⟨⟨v, hvU⟩, h, rfl⟩)
      exact ⟨(deleteVerts K' Z₁_sub).connectedComponentMk ⟨⟨v, hvU⟩, hvNotSub⟩,
        Finset.mem_image.mpr ⟨⟨v, hvU⟩, mem_compVerts.mpr ⟨hvNotSub, rfl⟩, rfl⟩⟩
    -- At most one neighbor per `(w ∈ I, q : Comp)` by Helper 1
    have huniq_nbr : ∀ w ∈ I, ∀ q : Comp, ∀ x ∈ J q, ∀ y ∈ J q,
        H.Adj w x → H.Adj w y → x = y := by
      intro w hwI q x hxJ y hyJ hwx hwy
      by_contra hxy
      obtain ⟨F_w, _, _, hno⟩ := hfail w (hI_sub hwI)
      obtain ⟨S, U_swap, hSsub, hSmpa, hSB_emp, hSWr_sub, hSWr_card, hUsw, hSWa⟩ :=
        multiPathAbsorber_of_same_cluster_two_nbrs (by omega : 1 ≤ d) hdisj_BWroute hdisj_BWabs
          hdisj_W hUgood_sub (hJ_sub q) (hJ_diam q) hA_abs hA_sub hA_disj
          (hY_sub (hI_sub hwI)) hxJ hyJ hxy hwx hwy
      exact hno ⟨S, hSsub, hSmpa, hSB_emp ▸ Finset.disjoint_empty_left _,
        hSB_emp ▸ Finset.disjoint_empty_left _, by rw [hSB_emp]; simp,
        hSWr_sub, hSWr_card, U_swap, hUsw, hSWa⟩
    -- Choose one owner `owner v ∈ I` for each `v ∈ N''`
    have hex_own : ∀ v ∈ N'', ∃ w ∈ I, H.Adj w v := fun v hv =>
      (mem_extNeighbors.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1).2
    let owner : V → V := fun v => if hv : v ∈ N'' then (hex_own v hv).choose else v
    have hown_mem : ∀ v ∈ N'', owner v ∈ I := fun v hv => by
      simp only [owner, hv, ↓reduceDIte]; exact (hex_own v hv).choose_spec.1
    have hown_adj : ∀ v ∈ N'', H.Adj (owner v) v := fun v hv => by
      simp only [owner, hv, ↓reduceDIte]; exact (hex_own v hv).choose_spec.2
    obtain ⟨hVaux_eq, hVaux_le_n, _, hGaux_edges⟩ :=
      auxBipGraph_card_and_edges hcard
        (hdisj_BWroute.mono (hI_sub.trans hY_sub) (Finset.sdiff_subset.trans hUgood_sub))
        hJ_sub hJ_ne hJ_disj hown_mem hown_adj hN''_cov huniq_nbr
    -- Upper bound `e(G_aux) ≤ 20 * f_hyb * (|I| + M)` by `contra_of_dense_aux_core`
    have hN''_le : N''.card ≤ 20 * f_hyb * (I.card + M) := by
      by_contra hgt
      push Not at hgt
      have hedges : 20 * f_hyb * Fintype.card ({x : V // x ∈ I} ⊕ Comp) <
          Nat.card (auxBipGraph I N'' J owner).edgeSet := by
        rw [hGaux_edges, hVaux_eq]; exact hgt
      exact contra_of_dense_aux_core hn hD_ge1 hdisj_BWroute hdisj_BWabs hdisj_W hUgood_sub
        hA_abs hA_sub hA_disj hY_sub hY_Fsat hI_sub hJ_sub hJ_ne hJ_disj hJ_diam hown_adj
        hVaux_le_n hfail hedges
    -- Combine bounds in `ℝ`
    have hN'_upper : (N'.card : ℝ) ≤ 40 * (f_hyb : ℝ) * ((I.card : ℝ) + (M : ℝ)) := by
      have hN''_leR : (N''.card : ℝ) ≤ 20 * (f_hyb : ℝ) * ((I.card : ℝ) + (M : ℝ)) := by
        exact_mod_cast hN''_le
      linarith
    have h40_Pt : 40 * (f_hyb : ℝ) ≤ (1 / 4 : ℝ) * P * t := by linarith
    have h40_T : 40 * (f_hyb : ℝ) / T ≤ 1 / 2 := (div_le_iff₀ hT).mpr (by linarith)
    have hM_mul : 40 * (f_hyb : ℝ) * (M : ℝ) ≤
        40 * (f_hyb : ℝ) + (E : ℝ) +
          2400 * (f_hyb : ℝ) * Real.log (n : ℝ) * (W_route.card : ℝ) / ((D : ℝ) * T) := by
      have h1 := mul_le_mul_of_nonneg_left hM_bound (by positivity : (0 : ℝ) ≤ 40 * (f_hyb : ℝ))
      have h2 : 40 * (f_hyb : ℝ) *
          (1 + ((E : ℝ) + (60 * Real.log (n : ℝ) / (D : ℝ)) * (W_route.card : ℝ)) / T) =
          40 * (f_hyb : ℝ) + (40 * (f_hyb : ℝ) / T) * (E : ℝ) +
            2400 * (f_hyb : ℝ) * Real.log (n : ℝ) * (W_route.card : ℝ) / ((D : ℝ) * T) := by
        field_simp [hD_pos.ne', hT.ne']
        ring
      have h3 : (40 * (f_hyb : ℝ) / T) * (E : ℝ) ≤ (E : ℝ) := by
        have hEnn : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg _
        nlinarith
      linarith
    have h40I : 40 * (f_hyb : ℝ) * (I.card : ℝ) ≤ (1 / 4 : ℝ) * P * t * (I.card : ℝ) :=
      mul_le_mul_of_nonneg_right h40_Pt (Nat.cast_nonneg _)
    have hquarter : (1 / 4 : ℝ) * P * t * (I.card : ℝ) ≤
        2 * (E : ℝ) + 40 * (f_hyb : ℝ) +
          2400 * (f_hyb : ℝ) * Real.log (n : ℝ) * (W_route.card : ℝ) / ((D : ℝ) * T) := by
      linarith
    have hI_final : (I.card : ℝ) ≤
        (1 / (P * t)) *
          (8 * (E : ℝ) + 160 * (f_hyb : ℝ) +
            9600 * (f_hyb : ℝ) * Real.log (n : ℝ) * (W_route.card : ℝ) / ((D : ℝ) * T)) := by
      have hmul := mul_le_mul_of_nonneg_left hquarter (show (0 : ℝ) ≤ 4 / (P * t) by positivity)
      have hL : (4 / (P * t)) * ((1 / 4 : ℝ) * P * t * (I.card : ℝ)) = (I.card : ℝ) := by
        field_simp [hPt_pos.ne']
      have hR : (4 / (P * t)) *
          (2 * (E : ℝ) + 40 * (f_hyb : ℝ) +
            2400 * (f_hyb : ℝ) * Real.log (n : ℝ) * (W_route.card : ℝ) / ((D : ℝ) * T)) =
          (1 / (P * t)) *
            (8 * (E : ℝ) + 160 * (f_hyb : ℝ) +
              9600 * (f_hyb : ℝ) * Real.log (n : ℝ) * (W_route.card : ℝ) / ((D : ℝ) * T)) := by
        field_simp [hPt_pos.ne', hD_pos.ne', hT.ne']
        ring
      linarith
    have hK_mul := mul_le_mul_of_nonneg_left hI_final hK.le
    have hK_eq : K * ((1 / (P * t)) *
        (8 * (E : ℝ) + 160 * (f_hyb : ℝ) +
          9600 * (f_hyb : ℝ) * Real.log (n : ℝ) * (W_route.card : ℝ) / ((D : ℝ) * T))) =
        (K / (P * t)) *
          (8 * (E : ℝ) + 160 * (f_hyb : ℝ) +
            9600 * (f_hyb : ℝ) * Real.log (n : ℝ) * (W_route.card : ℝ) / ((D : ℝ) * T)) := by
      ring
    linarith

end RoundFailureBound

/-! ## 5. Main Theorem: Lemma 4.3 (`exists_hybrid_pass`) -/

/-- **Lemma 4.3 (Deterministic hybrid pass):**
Runs `r = ⌈2 log₂ n⌉` deterministic greedy rounds on `B` with persistent routing reservations
`F_route ⊆ U_good` and private absorbers `A v ⊆ W_abs`, producing a partition `B = G_out ⊔ B_out`
and `m` hybrid multi-path absorbers per root `w ∈ G_out` satisfying (a)--(d). -/
theorem exists_hybrid_pass {V : Type u} [Fintype V] [DecidableEq V]
    (hLdd : MpxLddHyp.{u})
    (n D m : ℕ) (K P T t : ℝ) (H : SimpleGraph V)
    (B W_route W_abs U_good Z_mid : Finset V) (A : V → Finset V)
    (hn : 5 ≤ n) (hcard : Fintype.card V ≤ n)
    (hD : (120 : ℝ) * Real.log (n : ℝ) ≤ (D : ℝ))
    (hm : 1 ≤ m) (hK : 0 < K) (hP : 0 < P) (hT : 0 < T) (ht : 0 < t)
    (hdisj_BWroute : Disjoint B W_route)
    (hdisj_BWabs : Disjoint B W_abs)
    (hdisj_W : Disjoint W_route W_abs)
    (hdisj_UZ : Disjoint U_good Z_mid)
    (hUZ_union : U_good ∪ Z_mid = W_route)
    (hA_abs : ∀ v ∈ U_good, Absorber H v (A v))
    (hA_sub : ∀ v ∈ U_good, A v ⊆ W_abs)
    (hA_disj : ∀ u ∈ U_good, ∀ v ∈ U_good, u ≠ v → Disjoint (A u) (A v))
    (hhered : ∀ Y : Finset V, Y ⊆ B → (Y.card : ℝ) ≤ K * (indepNum (H.induce (Y : Set V)) : ℝ))
    (hWtough : IsTough (H.induce (W_route : Set V)) T)
    (hWexp : ∀ I : Finset V, I ⊆ B → IsIndepSet H I →
      (1 / 2 : ℝ) * P * t * (I.card : ℝ) ≤ ((extNeighbors H I ∩ W_route).card : ℝ)) :
    let d : ℕ := Daux n
    let f_hyb : ℕ := m * srest d + shyb d
    let r : ℕ := Nat.ceil (2 * Real.logb 2 (n : ℝ))
    let W : Finset V := W_route ∪ W_abs
    (160 * (f_hyb : ℝ)) ≤ P * t →
    (80 * (f_hyb : ℝ)) ≤ T →
    ∃ (G_out B_out : Finset V) (𝒮 : V → Fin m → Finset V),
      Disjoint G_out B_out ∧
      G_out ∪ B_out = B ∧
      (∀ w ∈ G_out, ∀ j : Fin m,
        𝒮 w j ⊆ (B.erase w) ∪ W ∧ MultiPathAbsorber H w (𝒮 w j)) ∧
      (∀ w ∈ G_out,
        Pairwise (fun j₁ j₂ : Fin m => Disjoint (𝒮 w j₁ ∩ B) (𝒮 w j₂ ∩ B)) ∧
        ∀ j : Fin m, (𝒮 w j ∩ B).card ≤ srest d) ∧
      (∀ z ∈ B, (G_out.filter (fun w => ∃ j : Fin m, z ∈ 𝒮 w j ∩ B)).card ≤ 4 * r * m * srest d) ∧
      (∀ w₁ ∈ G_out, ∀ j₁ : Fin m, ∀ w₂ ∈ G_out, ∀ j₂ : Fin m,
        (w₁ ≠ w₂ ∨ j₁ ≠ j₂) → Disjoint (𝒮 w₁ j₁ ∩ W) (𝒮 w₂ j₂ ∩ W)) ∧
      (B_out.card : ℝ) ≤
        ((r : ℝ) * K / (P * t)) *
          (8 * (m : ℝ) * (B.card : ℝ) * (srest d : ℝ) * ((D : ℝ) + 1) +
            8 * (Z_mid.card : ℝ) + 160 * (f_hyb : ℝ) +
            9600 * (f_hyb : ℝ) * Real.log (n : ℝ) * (W_route.card : ℝ) / ((D : ℝ) * T)) := by
  classical
  intro d f_hyb r W hPt hTf
  have hd : 77 ≤ d := Daux_ge_of_five_le hn
  obtain ⟨_, hn_lt_4r⟩ := n_lt_four_pow_ceil_two_logb hn
  obtain ⟨st, G_out, X_r, Y_rd, F_sat_rd, F_route_rd, hvalid, _, hGY, _, _, hunion,
      hG_len, hload, hXr_decay, hY_spec⟩ :=
    hybrid_pass_iterate H B W_route W_abs U_good A d D m (by omega) hm r
  have hXr_empty : X_r = ∅ := by
    have hB_le_n : B.card ≤ n := le_trans (Finset.card_le_univ B) hcard
    have hn_lt : n < 4 ^ r := hn_lt_4r
    have hXr_zero : X_r.card = 0 := by
      by_contra hne
      have hpos : 1 ≤ X_r.card := Nat.pos_of_ne_zero hne
      have hmul : 4 ^ r ≤ 4 ^ r * X_r.card := Nat.le_mul_of_pos_right _ hpos
      omega
    exact Finset.card_eq_zero.mp hXr_zero
  let B_out : Finset V := Finset.univ.biUnion Y_rd
  have hunion_out : G_out ∪ B_out = B := by simpa [B_out, hXr_empty] using hunion
  have hdisj_out : Disjoint G_out B_out := by
    rw [Finset.disjoint_biUnion_right]
    intro i _
    exact hGY i
  have hG_sub_B : G_out ⊆ B := hunion_out ▸ Finset.subset_union_left
  let 𝒮 : V → Fin m → Finset V := fun w j =>
    if h : j.val < (st.𝒮 w).length then (st.𝒮 w)[j.val] else ∅
  have h𝒮_get : ∀ (w : V) (hw : w ∈ G_out) (j : Fin m),
      𝒮 w j = (st.𝒮 w)[j.val]'(by rw [hG_len w hw]; exact j.isLt) := by
    intro w hw j
    have hj : j.val < (st.𝒮 w).length := by rw [hG_len w hw]; exact j.isLt
    simp [𝒮, hj]
  have h𝒮_mem : ∀ w ∈ G_out, ∀ j : Fin m, 𝒮 w j ∈ st.𝒮 w := by
    intro w hw j
    rw [h𝒮_get w hw j]
    exact List.getElem_mem _
  refine ⟨G_out, B_out, 𝒮, hdisj_out, hunion_out, ?_, ?_, ?_, ?_, ?_⟩
  · -- Support containment and `MultiPathAbsorber`
    intro w hw j
    have hspec := hvalid.mem_spec w (hG_sub_B hw) (𝒮 w j) (h𝒮_mem w hw j)
    exact ⟨hspec.1, hspec.2.1⟩
  · -- Condition (a): pairwise disjoint `B`-projections of size `≤ srest d`
    intro w hw
    refine ⟨fun j₁ j₂ hne => ?_, fun j => (hvalid.mem_spec w (hG_sub_B hw) (𝒮 w j) (h𝒮_mem w hw j)).2.2.1⟩
    dsimp only
    have hpw := List.pairwise_iff_getElem.mp (hvalid.pw_B w (hG_sub_B hw))
    have hne_val : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
    rw [h𝒮_get w hw j₁, h𝒮_get w hw j₂]
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · exact hpw j₁.val j₂.val (by rw [hG_len w hw]; exact j₁.isLt) (by rw [hG_len w hw]; exact j₂.isLt) hlt
    · exact (hpw j₂.val j₁.val (by rw [hG_len w hw]; exact j₂.isLt) (by rw [hG_len w hw]; exact j₁.isLt) hgt).symm
  · -- Condition (b): `B`-load bound `≤ 4 * r * m * srest d`
    intro z hzB
    have hsub : G_out.filter (fun w => ∃ j : Fin m, z ∈ 𝒮 w j ∩ B) ⊆
        B.filter (fun w => z ∈ unionB B (st.𝒮 w)) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwG, j, hzj⟩
      exact Finset.mem_filter.mpr ⟨hG_sub_B hwG, mem_unionB.mpr ⟨𝒮 w j, h𝒮_mem w hwG j, hzj⟩⟩
    have hle := le_trans (Finset.card_le_card hsub) (hload z hzB)
    have hcomm : r * (4 * m * srest d) = 4 * r * m * srest d := by ring
    omega
  · -- Condition (c): global pairwise disjointness of `W`-parts
    intro w₁ hw₁ j₁ w₂ hw₂ j₂ hne
    have hspec₁ := hvalid.mem_spec w₁ (hG_sub_B hw₁) (𝒮 w₁ j₁) (h𝒮_mem w₁ hw₁ j₁)
    have hspec₂ := hvalid.mem_spec w₂ (hG_sub_B hw₂) (𝒮 w₂ j₂) (h𝒮_mem w₂ hw₂ j₂)
    rcases hspec₁.2.2.2.2.2 with ⟨U₁, hU₁, hWabs₁⟩
    rcases hspec₂.2.2.2.2.2 with ⟨U₂, hU₂, hWabs₂⟩
    have hdisj_route : Disjoint (𝒮 w₁ j₁ ∩ W_route) (𝒮 w₂ j₂ ∩ W_route) := by
      rcases hne with hw_ne | hj_ne
      · exact hvalid.cross_Wroute w₁ (hG_sub_B hw₁) w₂ (hG_sub_B hw₂) hw_ne
          (𝒮 w₁ j₁) (h𝒮_mem w₁ hw₁ j₁) (𝒮 w₂ j₂) (h𝒮_mem w₂ hw₂ j₂)
      · by_cases hw_eq : w₁ = w₂
        · subst hw_eq
          have hpw := List.pairwise_iff_getElem.mp (hvalid.pw_Wroute w₁ (hG_sub_B hw₁))
          have hne_val : j₁.val ≠ j₂.val := fun h => hj_ne (Fin.ext h)
          rw [h𝒮_get w₁ hw₁ j₁, h𝒮_get w₁ hw₁ j₂]
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · exact hpw j₁.val j₂.val (by rw [hG_len w₁ hw₁]; exact j₁.isLt)
              (by rw [hG_len w₁ hw₁]; exact j₂.isLt) hlt
          · exact (hpw j₂.val j₁.val (by rw [hG_len w₁ hw₁]; exact j₂.isLt)
              (by rw [hG_len w₁ hw₁]; exact j₁.isLt) hgt).symm
        · exact hvalid.cross_Wroute w₁ (hG_sub_B hw₁) w₂ (hG_sub_B hw₂) hw_eq
            (𝒮 w₁ j₁) (h𝒮_mem w₁ hw₁ j₁) (𝒮 w₂ j₂) (h𝒮_mem w₂ hw₂ j₂)
    exact disjoint_inter_W_of_disjoint_Wroute hA_disj
      (hspec₁.2.2.2.1.trans hvalid.F_route_sub) (hspec₂.2.2.2.1.trans hvalid.F_route_sub)
      hU₁ hU₂ hWabs₁ hWabs₂ hdisj_route
  · -- Condition (d): sum Claim 2 over `i : Fin r`
    have hPt_pos : 0 < P * t := mul_pos hP ht
    have hB_sum : (B_out.card : ℝ) ≤ ∑ i : Fin r, ((Y_rd i).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : B_out.card ≤ ∑ i : Fin r, (Y_rd i).card)
    have hYi_bound : ∀ i : Fin r,
        ((Y_rd i).card : ℝ) ≤
          (K / (P * t)) *
            (8 * (m : ℝ) * (B.card : ℝ) * (srest d : ℝ) * ((D : ℝ) + 1) +
              8 * (Z_mid.card : ℝ) + 160 * (f_hyb : ℝ) +
              9600 * (f_hyb : ℝ) * Real.log (n : ℝ) * (W_route.card : ℝ) / ((D : ℝ) * T)) := by
      intro i
      rcases hY_spec i with ⟨hY_Fsat, _, hFr_card, hY_fail⟩
      have hYi_sub : Y_rd i ⊆ B := by
        intro x hx
        rw [← hunion_out]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
      have h1 := hybrid_pass_round_failure_bound hLdd n D m K P T t H
        B W_route W_abs U_good Z_mid (Y_rd i) (F_sat_rd i) (F_route_rd i) A
        hn hcard hD hK hP hT ht hdisj_BWroute hdisj_BWabs hdisj_W hdisj_UZ hUZ_union
        hA_abs hA_sub hA_disj hhered hWtough hWexp hPt hTf hYi_sub hY_Fsat hY_fail
      have hE_le : (((F_route_rd i).card + Z_mid.card : ℕ) : ℝ) ≤
          (m : ℝ) * (B.card : ℝ) * (srest d : ℝ) * ((D : ℝ) + 1) + (Z_mid.card : ℝ) := by
        have hnat : (F_route_rd i).card + Z_mid.card ≤ m * B.card * (srest d * (D + 1)) + Z_mid.card := by
          have : sroute d D = srest d * (D + 1) := rfl
          rw [← this]; omega
        have hcast : (((F_route_rd i).card + Z_mid.card : ℕ) : ℝ) ≤
            ((m * B.card * (srest d * (D + 1)) + Z_mid.card : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast ⊢
        linarith
      have hKP_nn : 0 ≤ K / (P * t) := by positivity
      have h2 := mul_le_mul_of_nonneg_left (show
          8 * (((F_route_rd i).card + Z_mid.card : ℕ) : ℝ) + 160 * (f_hyb : ℝ) +
            9600 * (f_hyb : ℝ) * Real.log (n : ℝ) * (W_route.card : ℝ) / ((D : ℝ) * T) ≤
          8 * (m : ℝ) * (B.card : ℝ) * (srest d : ℝ) * ((D : ℝ) + 1) +
            8 * (Z_mid.card : ℝ) + 160 * (f_hyb : ℝ) +
            9600 * (f_hyb : ℝ) * Real.log (n : ℝ) * (W_route.card : ℝ) / ((D : ℝ) * T) by linarith) hKP_nn
      exact le_trans h1 h2
    calc (B_out.card : ℝ)
        ≤ ∑ i : Fin r, ((Y_rd i).card : ℝ) := hB_sum
      _ ≤ ∑ _i : Fin r,
            (K / (P * t)) *
              (8 * (m : ℝ) * (B.card : ℝ) * (srest d : ℝ) * ((D : ℝ) + 1) +
                8 * (Z_mid.card : ℝ) + 160 * (f_hyb : ℝ) +
                9600 * (f_hyb : ℝ) * Real.log (n : ℝ) * (W_route.card : ℝ) / ((D : ℝ) * T)) :=
          Finset.sum_le_sum fun i _ => hYi_bound i
      _ = ((r : ℝ) * K / (P * t)) *
            (8 * (m : ℝ) * (B.card : ℝ) * (srest d : ℝ) * ((D : ℝ) + 1) +
              8 * (Z_mid.card : ℝ) + 160 * (f_hyb : ℝ) +
              9600 * (f_hyb : ℝ) * Real.log (n : ℝ) * (W_route.card : ℝ) / ((D : ℝ) * T)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

end SubSqrtToughness
