import SubSqrtToughness.BootstrapCascade
import SubSqrtToughness.ClosureAndAssembly
import SubSqrtToughness.Defs
import SubSqrtToughness.FixedPoint
import SubSqrtToughness.HybridPass
import SubSqrtToughness.ParameterSchedule

/-!
# End-to-End Deterministic Hierarchical Composition (Lemma 5.4, Theorem 1.1, Corollary 1.2)

Wires the deterministic components of the `1 + n^{2/9} (ln n)^{18}` Hamilton-connectedness proof
across the three-stage sampling filtration:

1. **Graph-induction & Haxell helpers**: isomorphism invariance and nested induced-subgraph
   reduction for `indepNum`, simple-absorber Haxell packing (`pack_simple_by_haxell`, Claim 1(a)
   of Lemma 5.4), and the dyadic cardinality bound `card_le_two_pow_ceil_logb2`.
2. **Stage 1 → Tier-0 & Stage 2 deterministic constructions**:
   - `build_tier0_output`: applies Lemma 3.2 (`exists_bootstrap_cascade`) across all `k + 3`
     Stage-1 parts (`V_rest`, `V_bad`, `V_mid 0, …, V_mid (k - 1)`, `V_bad_mid`).
   - `build_stage2_det_output`: applies `pack_simple_by_haxell` on each middle host, iterates
     Lemma 4.3 (`exists_hybrid_pass`) `k` times on `V_rest` and once on `V_bad`, and applies
     Proposition 4.4 (`hierarchical_fixed_point_contraction_finset`) to obtain `|B_k| ≤ e M_* n / t³`
     and `|B_bad1| ≤ (2 C₁ M₀ + C₂ + C₃) n / t^{5/2}`.
3. **Stage 3 → `SamplingWitness` → Theorem 1.1 & Corollary 1.2**:
   - `samplingWitness_of_stage3_event`: converts a `Stage3Event` plus `ParamScheduleValid` into a
     full `SamplingWitness G u v` via `SamplingWitness.ofPaperMargins`.
   - `theorem_1_1_of_probabilistic_sampling` and `corollary_1_2_of_probabilistic_sampling`:
     end-to-end Hamilton-connectedness and varying-`j` `j`-Hamilton-connectedness theorems
     conditioned on the four classical combinatorial hypotheses, the vertex-cut clustering
     hypothesis `MpxLddHyp` (Lemma 4.1), and the three-stage sampling interface
     `ThreeStageSamplingHyp`.
-/

namespace SubSqrtToughness

open SimpleGraph

universe u

/-! ## 1. Graph-Induction & Simple-Absorber Haxell Helpers -/

section Helpers

/-- Graph isomorphism preserves an upper bound on independence number. -/
private lemma indepNum_le_of_iso {α β : Type*} [Finite α] [Finite β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β} (iso : G₁ ≃g G₂) :
    indepNum G₁ ≤ indepNum G₂ := by
  obtain ⟨I, hI, hcard⟩ := exists_max_indepSet G₁
  let I' : Finset β := I.map iso.toEquiv.toEmbedding
  have hI' : IsIndepSet G₂ I' := by
    rw [isIndepSet_iff] at hI ⊢
    intro x hx y hy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    simpa [iso.map_rel_iff] using hI a ha b hb
  calc indepNum G₁ = I.card := hcard.symm
    _ = I'.card := (Finset.card_map _).symm
    _ ≤ indepNum G₂ := card_le_indepNum hI'

/-- Independence number is invariant under graph isomorphism. -/
lemma indepNum_congr {α β : Type*} [Finite α] [Finite β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β} (iso : G₁ ≃g G₂) :
    indepNum G₁ = indepNum G₂ :=
  le_antisymm (indepNum_le_of_iso iso) (indepNum_le_of_iso iso.symm)

/-- Taking a nested induced subgraph on `Y ⊆ W` preserves independence number. -/
lemma indepNum_induce_nested {α : Type*} [Finite α] [DecidableEq α]
    (H : SimpleGraph α) {W Y : Finset α} (hYW : Y ⊆ W) :
    indepNum ((H.induce (W : Set α)).induce ((Y.subtype (· ∈ W)) : Set {x : α // x ∈ W})) =
      indepNum (H.induce (Y : Set α)) := by
  let e : {z : {x : α // x ∈ W} // z ∈ (Y.subtype (· ∈ W) : Set {x : α // x ∈ W})} ≃
      {x : α // x ∈ (Y : Set α)} :=
    { toFun := fun z => ⟨z.1.1, Finset.mem_subtype.mp z.2⟩
      invFun := fun x => ⟨⟨x.1, hYW x.2⟩, Finset.mem_subtype.mpr x.2⟩
      left_inv := fun z => by ext; rfl
      right_inv := fun x => by ext; rfl }
  let iso : (H.induce (W : Set α)).induce ((Y.subtype (· ∈ W)) : Set {x : α // x ∈ W}) ≃g
      H.induce (Y : Set α) :=
    { toEquiv := e
      map_rel_iff' := fun {_ _} => Iff.rfl }
  exact indepNum_congr iso

/-- **Simple-absorber Haxell packing (Claim 1(a) of Lemma 5.4):**
Given `m_orig` pairwise disjoint simple absorber supports `𝒜 v i` of size `2 ≤ |·| ≤ s_max`
for each `v ∈ U_good` with at least `m_surv` supports inside `W_abs` and host load at most `L_load`,
the strict margin `(2 * s_max - 1) * L_load < m_surv` yields pairwise disjoint private absorbers
`A v ⊆ W_abs` for all `v ∈ U_good`. -/
theorem pack_simple_by_haxell {α : Type u} [DecidableEq α]
    (hHax : HaxellBoundedRankHyp.{u})
    (H : SimpleGraph α)
    (U_good W_abs : Finset α)
    (s_max m_orig L_load m_surv : ℕ)
    (𝒜 : α → Fin m_orig → Finset α)
    (h𝒜_pw : ∀ v ∈ U_good, Pairwise (fun i j : Fin m_orig => Disjoint (𝒜 v i) (𝒜 v j)))
    (h𝒜_prop : ∀ v ∈ U_good, ∀ i : Fin m_orig,
      2 ≤ (𝒜 v i).card ∧ (𝒜 v i).card ≤ s_max ∧ Absorber H v (𝒜 v i))
    (hSurv : ∀ v ∈ U_good,
      m_surv ≤ (Finset.univ.filter (fun i : Fin m_orig => 𝒜 v i ⊆ W_abs)).card)
    (hLoad : ∀ z ∈ W_abs,
      (U_good.filter (fun v => ∃ i : Fin m_orig, z ∈ 𝒜 v i)).card ≤ L_load)
    (hArith : (2 * s_max - 1) * L_load < m_surv) :
    ∃ A : α → Finset α,
      (∀ v ∈ U_good, A v ⊆ W_abs ∧ Absorber H v (A v)) ∧
      (∀ v₁ ∈ U_good, ∀ v₂ ∈ U_good, v₁ ≠ v₂ → Disjoint (A v₁) (A v₂)) := by
  classical
  let survIdx : α → Finset (Fin m_orig) := fun v =>
    Finset.univ.filter (fun i : Fin m_orig => 𝒜 v i ⊆ W_abs)
  let survFam : α → Finset (Finset α) := fun v => (survIdx v).image (𝒜 v)
  let E : α → Set (Finset α) := fun v => (survFam v : Set (Finset α))
  have h𝒜_inj : ∀ v ∈ U_good, Function.Injective (𝒜 v) := by
    intro v hv i j hEq
    by_contra hne
    have hdisj : Disjoint (𝒜 v i) (𝒜 v j) := h𝒜_pw v hv hne
    rw [hEq] at hdisj
    have hne_card : 0 < (𝒜 v j).card := by have := (h𝒜_prop v hv j).1; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hne_card
    exact Finset.disjoint_left.mp hdisj hx hx
  have hfam_card : ∀ v ∈ U_good, m_surv ≤ (survFam v).card := by
    intro v hv
    dsimp only [survFam]
    rw [Finset.card_image_of_injective _ (h𝒜_inj v hv)]
    exact hSurv v hv
  have hfam_pw : ∀ v ∈ U_good, ∀ S₁ ∈ survFam v, ∀ S₂ ∈ survFam v, S₁ ≠ S₂ → Disjoint S₁ S₂ := by
    intro v hv S₁ hS₁ S₂ hS₂ hne
    rcases Finset.mem_image.mp hS₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨i₂, _, rfl⟩
    have hine : i₁ ≠ i₂ := fun h => hne (congrArg (𝒜 v) h)
    exact h𝒜_pw v hv hine
  have hHax_rank : ∀ v ∈ U_good, ∀ S ∈ E v, S ⊆ W_abs ∧ S.card ≤ s_max := by
    intro v hv S hS
    rcases Finset.mem_image.mp hS with ⟨i, hi, rfl⟩
    exact ⟨(Finset.mem_filter.mp hi).2, (h𝒜_prop v hv i).2.1⟩
  have hHax_trans : ∀ U : Finset α, U ⊆ U_good → U.Nonempty →
      ∀ W : Finset α, W ⊆ W_abs → W.card ≤ (2 * s_max - 1) * (U.card - 1) →
        ∃ v ∈ U, ∃ S ∈ E v, Disjoint S W := by
    intro U hU hUne W hWsub hWcard
    by_contra hno
    push Not at hno
    have hper_v : ∀ v ∈ U, (survFam v).card ≤ (W.filter (fun z => ∃ S ∈ survFam v, z ∈ S)).card := by
      intro v hv
      have hhit : ∀ S ∈ survFam v, ∃ z ∈ W, z ∈ S := by
        intro S hS
        have hnotd : ¬ Disjoint S W := hno v hv S hS
        rw [Finset.not_disjoint_iff] at hnotd
        rcases hnotd with ⟨z, hzS, hzW⟩
        exact ⟨z, hzW, hzS⟩
      let pick : Finset α → α := fun S => if h : S ∈ survFam v then (hhit S h).choose else v
      have hpick_mem : ∀ S ∈ survFam v, pick S ∈ W.filter (fun z => ∃ S' ∈ survFam v, z ∈ S') := by
        intro S hS
        dsimp only [pick]
        rw [dif_pos hS]
        exact Finset.mem_filter.mpr ⟨(hhit S hS).choose_spec.1, S, hS, (hhit S hS).choose_spec.2⟩
      have hpick_inj : Set.InjOn pick (survFam v : Set (Finset α)) := by
        intro S₁ hS₁ S₂ hS₂ hEq
        have hS₁' : S₁ ∈ survFam v := hS₁
        have hS₂' : S₂ ∈ survFam v := hS₂
        by_contra hne
        have hz1 : pick S₁ ∈ S₁ := by
          dsimp only [pick]; rw [dif_pos hS₁']; exact (hhit S₁ hS₁').choose_spec.2
        have hz2 : pick S₁ ∈ S₂ := by
          rw [hEq]; dsimp only [pick]; rw [dif_pos hS₂']; exact (hhit S₂ hS₂').choose_spec.2
        exact Finset.disjoint_left.mp (hfam_pw v (hU hv) S₁ hS₁' S₂ hS₂' hne) hz1 hz2
      calc (survFam v).card
          = ((survFam v).image pick).card := (Finset.card_image_of_injOn hpick_inj).symm
        _ ≤ (W.filter (fun z => ∃ S ∈ survFam v, z ∈ S)).card :=
            Finset.card_le_card (fun z hz => by
              rcases Finset.mem_image.mp hz with ⟨S, hS, rfl⟩
              exact hpick_mem S hS)
    have hlow : U.card * m_surv ≤ ∑ v ∈ U, (W.filter (fun z => ∃ S ∈ survFam v, z ∈ S)).card := by
      calc U.card * m_surv
          = ∑ _v ∈ U, m_surv := by simp
        _ ≤ ∑ v ∈ U, (survFam v).card := Finset.sum_le_sum fun v hv => hfam_card v (hU hv)
        _ ≤ ∑ v ∈ U, (W.filter (fun z => ∃ S ∈ survFam v, z ∈ S)).card := Finset.sum_le_sum hper_v
    have hswap : ∑ v ∈ U, (W.filter (fun z => ∃ S ∈ survFam v, z ∈ S)).card =
        ∑ z ∈ W, (U.filter (fun v => ∃ S ∈ survFam v, z ∈ S)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hhigh : ∑ z ∈ W, (U.filter (fun v => ∃ S ∈ survFam v, z ∈ S)).card ≤ W.card * L_load := by
      calc ∑ z ∈ W, (U.filter (fun v => ∃ S ∈ survFam v, z ∈ S)).card
          ≤ ∑ z ∈ W, (U_good.filter (fun v => ∃ i : Fin m_orig, z ∈ 𝒜 v i)).card := by
            refine Finset.sum_le_sum fun z _ => Finset.card_le_card ?_
            intro v hv
            rcases Finset.mem_filter.mp hv with ⟨hvU, S, hS, hzS⟩
            rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
            exact Finset.mem_filter.mpr ⟨hU hvU, i, hzS⟩
        _ ≤ ∑ _z ∈ W, L_load := Finset.sum_le_sum fun z hz => hLoad z (hWsub hz)
        _ = W.card * L_load := by simp
    have hUpos : 1 ≤ U.card := Finset.card_pos.mpr hUne
    have hWle : W.card ≤ (2 * s_max - 1) * U.card :=
      le_trans hWcard (Nat.mul_le_mul_left _ (Nat.sub_le U.card 1))
    have hcontra : U.card * m_surv ≤ U.card * ((2 * s_max - 1) * L_load) := by
      calc U.card * m_surv
          ≤ W.card * L_load := le_trans (hswap ▸ hlow) hhigh
        _ ≤ ((2 * s_max - 1) * U.card) * L_load := Nat.mul_le_mul_right L_load hWle
        _ = U.card * ((2 * s_max - 1) * L_load) := by ring
    have hlt : U.card * ((2 * s_max - 1) * L_load) < U.card * m_surv :=
      Nat.mul_lt_mul_of_pos_left hArith hUpos
    omega
  obtain ⟨A, hA_mem, hA_disj⟩ := hHax U_good W_abs s_max E hHax_rank hHax_trans
  refine ⟨A, ?_, hA_disj⟩
  intro v hv
  rcases Finset.mem_image.mp (hA_mem v hv) with ⟨i, hi, hEq⟩
  rw [← hEq]
  exact ⟨(Finset.mem_filter.mp hi).2, (h𝒜_prop v hv i).2.2⟩

/-- Dyadic cardinality bound `n ≤ 2 ^ ⌈log₂ n⌉` for `n ≥ 1` (used for `S4`). -/
lemma card_le_two_pow_ceil_logb2 {n : ℕ} (hn : 1 ≤ n) :
    n ≤ 2 ^ Nat.ceil (Real.logb 2 (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hceil : Real.logb 2 (n : ℝ) ≤ (Nat.ceil (Real.logb 2 (n : ℝ)) : ℝ) := Nat.le_ceil _
  have hreal : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (n : ℝ))) := by
    calc (n : ℝ) = (2 : ℝ) ^ (Real.logb 2 (n : ℝ)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
      _ ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (n : ℝ)) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
      _ = (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (n : ℝ))) := Real.rpow_natCast 2 _
  exact_mod_cast hreal

end Helpers

/-! ## 2. Three-Stage Filtration Structures & Deterministic Constructions -/

section FiltrationAndDeterministic

/-- Stage 1 vertex partition of `H := G - {u, v}` into `k + 3` pairwise disjoint parts:
`V_rest`, `V_bad`, `V_mid 0, …, V_mid (k - 1)`, and `V_bad_mid`. -/
structure Stage1Partition {V_H : Type u} [Fintype V_H] [DecidableEq V_H] (k : ℕ) where
  V_rest : Finset V_H
  V_bad : Finset V_H
  V_mid : Fin k → Finset V_H
  V_bad_mid : Finset V_H
  hdisj_rest_bad : Disjoint V_rest V_bad
  hdisj_rest_mid : ∀ j : Fin k, Disjoint V_rest (V_mid j)
  hdisj_rest_badMid : Disjoint V_rest V_bad_mid
  hdisj_bad_mid : ∀ j : Fin k, Disjoint V_bad (V_mid j)
  hdisj_bad_badMid : Disjoint V_bad V_bad_mid
  hdisj_mid_pw : Pairwise (fun i j : Fin k => Disjoint (V_mid i) (V_mid j))
  hdisj_mid_badMid : ∀ j : Fin k, Disjoint (V_mid j) V_bad_mid
  hcover : V_rest ∪ V_bad ∪ Finset.univ.biUnion V_mid ∪ V_bad_mid = Finset.univ

/-- Stage 1 good-part predicate: `H[W]` is `(a₁ t)`-tough with `(1/2) p₀ n ≤ |W| ≤ 2 p₀ n`. -/
def Stage1PartOk (η₁ : ℝ) (n : ℕ) {V_H : Type u} [Fintype V_H] [DecidableEq V_H]
    (H : SimpleGraph V_H) (W : Finset V_H) : Prop :=
  IsTough (H.induce (W : Set V_H)) (psA1 η₁ n * psT n) ∧
    (1 / 2 : ℝ) * psP0 n * (n : ℝ) ≤ (W.card : ℝ) ∧
    (W.card : ℝ) ≤ 2 * psP0 n * (n : ℝ)

/-- Stage 1 event `E₁` (Lemma 5.4): all `k + 3` Stage-1 parts satisfy `Stage1PartOk`. -/
structure E1Event (η₁ : ℝ) (n : ℕ) {V_H : Type u} [Fintype V_H] [DecidableEq V_H]
    (H : SimpleGraph V_H) (s1 : Stage1Partition (V_H := V_H) (psK n)) : Prop where
  hRest : Stage1PartOk η₁ n H s1.V_rest
  hBad : Stage1PartOk η₁ n H s1.V_bad
  hMid : ∀ j : Fin (psK n), Stage1PartOk η₁ n H (s1.V_mid j)
  hBadMid : Stage1PartOk η₁ n H s1.V_bad_mid

/-- Tier-0 deterministic bootstrap-cascade output on a single middle host `W` (`V_mid j` or
`V_bad_mid`), lifted into `Finset V_H`. -/
structure MidTier0Output (η₁ : ℝ) (n : ℕ) {V_H : Type u} [Fintype V_H] [DecidableEq V_H]
    (H : SimpleGraph V_H) (W : Finset V_H) where
  G_mid : Finset V_H
  B_mid_ex : Finset V_H
  𝒜_mid : V_H → Fin (psM n) → Finset V_H
  hdisj : Disjoint G_mid B_mid_ex
  hunion : G_mid ∪ B_mid_ex = W
  h𝒜_valid : ∀ w ∈ G_mid,
    Pairwise (fun i j : Fin (psM n) => Disjoint (𝒜_mid w i) (𝒜_mid w j)) ∧
    ∀ i : Fin (psM n),
      𝒜_mid w i ⊆ W ∧ 2 ≤ (𝒜_mid w i).card ∧ (𝒜_mid w i).card ≤ sDoubleStar n ∧
      Absorber H w (𝒜_mid w i)
  hload : ∀ z ∈ W,
    (G_mid.filter (fun w => ∃ i : Fin (psM n), z ∈ 𝒜_mid w i)).card ≤ psR n * psLmaxBad n
  hB_card : (B_mid_ex.card : ℝ) ≤ psM0 η₁ n * (n : ℝ) / (psT n) ^ 2

/-- Combined `ℱ₁`-measurable deterministic Tier-0 output across all `k + 3` Stage-1 parts. -/
structure Tier0Output (η₁ : ℝ) (n : ℕ) {V_H : Type u} [Fintype V_H] [DecidableEq V_H]
    (H : SimpleGraph V_H) (s1 : Stage1Partition (V_H := V_H) (psK n)) where
  G_rest0 : Finset V_H
  B_rest0 : Finset V_H
  𝒜_rest : V_H → Fin (psM n) → Finset V_H
  hrest_disj : Disjoint G_rest0 B_rest0
  hrest_union : G_rest0 ∪ B_rest0 = s1.V_rest
  hrest_valid : ∀ w ∈ G_rest0,
    Pairwise (fun i j : Fin (psM n) => Disjoint (𝒜_rest w i) (𝒜_rest w j)) ∧
    ∀ i : Fin (psM n),
      𝒜_rest w i ⊆ s1.V_rest ∧ 2 ≤ (𝒜_rest w i).card ∧ (𝒜_rest w i).card ≤ sDoubleStar n ∧
      Absorber H w (𝒜_rest w i)
  hrest_load : ∀ z ∈ s1.V_rest,
    (G_rest0.filter (fun w => ∃ i : Fin (psM n), z ∈ 𝒜_rest w i)).card ≤ 12 * psLmax n
  hrest_B_card : (B_rest0.card : ℝ) ≤ psM0 η₁ n * (n : ℝ) / (psT n) ^ 2
  hrest_hered : ∀ Y : Finset V_H, Y ⊆ B_rest0 →
    (Y.card : ℝ) ≤ psKhered n * (indepNum (H.induce (Y : Set V_H)) : ℝ)
  G_bad0 : Finset V_H
  B_bad0 : Finset V_H
  𝒜_bad : V_H → Fin (psM n) → Finset V_H
  hbad_disj : Disjoint G_bad0 B_bad0
  hbad_union : G_bad0 ∪ B_bad0 = s1.V_bad
  hbad_valid : ∀ w ∈ G_bad0,
    Pairwise (fun i j : Fin (psM n) => Disjoint (𝒜_bad w i) (𝒜_bad w j)) ∧
    ∀ i : Fin (psM n),
      𝒜_bad w i ⊆ s1.V_bad ∧ 2 ≤ (𝒜_bad w i).card ∧ (𝒜_bad w i).card ≤ sDoubleStar n ∧
      Absorber H w (𝒜_bad w i)
  hbad_load : ∀ z ∈ s1.V_bad,
    (G_bad0.filter (fun w => ∃ i : Fin (psM n), z ∈ 𝒜_bad w i)).card ≤ 2 * psR n * psLmaxBad n
  hbad_B_card : (B_bad0.card : ℝ) ≤ psM0 η₁ n * (n : ℝ) / (psT n) ^ 2
  hbad_hered : ∀ Y : Finset V_H, Y ⊆ B_bad0 →
    (Y.card : ℝ) ≤ psKhered n * (indepNum (H.induce (Y : Set V_H)) : ℝ)
  mid : ∀ j : Fin (psK n), MidTier0Output η₁ n H (s1.V_mid j)
  badMid : MidTier0Output η₁ n H s1.V_bad_mid

/-- Run Lemma 3.2 (`exists_bootstrap_cascade`) on an induced part `H[W]` and lift the output
cleanly into `Finset V_H`. -/
private lemma run_tier0_on_part {η₁ : ℝ} {n : ℕ} {V_H : Type u} [Fintype V_H] [DecidableEq V_H]
    (hP : ParamScheduleValid η₁ n) (hcard_le : Fintype.card V_H ≤ n)
    (H : SimpleGraph V_H) (W : Finset V_H) (hW : Stage1PartOk η₁ n H W)
    (r₁ r₂ L_max : ℕ) (hr₁ : 1 ≤ r₁) (hL_max : 1 ≤ L_max)
    (hβ : ((psM n * sDoubleStar n : ℝ) / (L_max : ℝ)) ≤ 1 / 2)
    (hHbd :
      (2 * ((psM n * sDoubleStar n : ℝ) / (L_max : ℝ))) ^ r₁ * (2 * psP0 n * (n : ℝ)) +
        ((1 / 3) * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) *
          (∑ i ∈ Finset.range r₁, (2 * ((psM n * sDoubleStar n : ℝ) / (L_max : ℝ))) ^ i) ≤
      psM0 η₁ n * (n : ℝ) / (psT n) ^ 2)
    (hr₂_cond : 0 < r₂ →
      ((psM n * sDoubleStar n : ℝ) / (L_max : ℝ)) ^ r₂ *
        min (W.card : ℝ) (psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) < 1) :
    ∃ (G_out B_out : Finset V_H) (𝒜_out : V_H → Fin (psM n) → Finset V_H),
      Disjoint G_out B_out ∧
      G_out ∪ B_out = W ∧
      (∀ w ∈ G_out,
        Pairwise (fun i j : Fin (psM n) => Disjoint (𝒜_out w i) (𝒜_out w j)) ∧
        ∀ i : Fin (psM n),
          𝒜_out w i ⊆ W ∧ 2 ≤ (𝒜_out w i).card ∧ (𝒜_out w i).card ≤ sDoubleStar n ∧
          Absorber H w (𝒜_out w i)) ∧
      (∀ z ∈ W, (G_out.filter (fun w => ∃ i : Fin (psM n), z ∈ 𝒜_out w i)).card ≤ (r₁ + r₂) * L_max) ∧
      (B_out.card : ℝ) ≤ psM0 η₁ n * (n : ℝ) / (psT n) ^ 2 ∧
      (0 < r₂ → ∀ Y : Finset V_H, Y ⊆ B_out →
        Y.card ≤ 6 * r₂ * psG n * indepNum (H.induce (Y : Set V_H))) := by
  let W_sub := {x : V_H // x ∈ (W : Set V_H)}
  have hcardW : Fintype.card W_sub = W.card := Fintype.card_coe W
  have hW_ge_2m1 : 2 * psM n + 1 ≤ Fintype.card W_sub := by
    rw [hcardW]
    have hR : ((2 * psM n + 1 : ℕ) : ℝ) ≤ (W.card : ℝ) := by
      have h1 : ((2 * psM n + 1 : ℕ) : ℝ) = (2 * psM n + 1 : ℝ) := by push_cast; rfl
      rw [h1]
      exact le_trans hP.hStage1_complete hW.2.1
    exact_mod_cast hR
  have hcardW_pos : 1 ≤ Fintype.card W_sub := by omega
  have hcardW_le : Fintype.card W_sub ≤ n := by
    rw [hcardW]
    exact le_trans (Finset.card_le_univ W) hcard_le
  set β : ℝ := (psM n * sDoubleStar n : ℝ) / (L_max : ℝ)
  set Δ_W : ℝ :=
    660 * (psG n : ℝ) * ((psF0 n + 1 : ℕ) : ℝ) * (psF n : ℝ) * (Fintype.card W_sub : ℝ) /
      (psA1 η₁ n * psT n) ^ 2
  set H_bd_W : ℝ :=
    (2 * β) ^ r₁ * (Fintype.card W_sub : ℝ) + Δ_W * ∑ i ∈ Finset.range r₁, (2 * β) ^ i
  have hβ_nn : 0 ≤ β := by dsimp only [β]; positivity
  have hΔ_le : Δ_W ≤ (1 / 3) * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2 := by
    have hW_le : (Fintype.card W_sub : ℝ) ≤ 2 * psP0 n * (n : ℝ) := by
      rw [hcardW]; exact hW.2.2
    have hcoeff_nn :
        0 ≤ 660 * (psG n : ℝ) * ((psF0 n + 1 : ℕ) : ℝ) * (psF n : ℝ) := by positivity
    have hden_nn : 0 ≤ (psA1 η₁ n * psT n) ^ 2 := by positivity
    refine le_trans ?_ hP.hTier0_delta
    dsimp only [Δ_W]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW_le hcoeff_nn) hden_nn
  have hHbd_le : H_bd_W ≤ psM0 η₁ n * (n : ℝ) / (psT n) ^ 2 := by
    have hW_le : (Fintype.card W_sub : ℝ) ≤ 2 * psP0 n * (n : ℝ) := by
      rw [hcardW]; exact hW.2.2
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range r₁, (2 * β) ^ i :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h1 : (2 * β) ^ r₁ * (Fintype.card W_sub : ℝ) ≤ (2 * β) ^ r₁ * (2 * psP0 n * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hW_le (by positivity)
    have h2 : Δ_W * ∑ i ∈ Finset.range r₁, (2 * β) ^ i ≤
        ((1 / 3) * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) * ∑ i ∈ Finset.range r₁, (2 * β) ^ i :=
      mul_le_mul_of_nonneg_right hΔ_le hsum_nn
    dsimp only [H_bd_W]
    linarith
  have hr₂_sub : 0 < r₂ → β ^ r₂ * min (Fintype.card W_sub : ℝ) H_bd_W < 1 := by
    intro hr₂_pos
    have hmin_le : min (Fintype.card W_sub : ℝ) H_bd_W ≤
        min (W.card : ℝ) (psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) := by
      rw [hcardW]
      exact min_le_min le_rfl hHbd_le
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmin_le (pow_nonneg hβ_nn r₂)) (hr₂_cond hr₂_pos)
  obtain ⟨G_sub, B_sub, 𝒜_sub, hGB_disj, hGB_union, h𝒜_valid, h𝒜_load, hB_le, hB_hered⟩ :=
    exists_bootstrap_cascade n r₁ r₂ L_max (psM n) (psA1 η₁ n) (psT n)
      (H.induce (W : Set V_H)) (by have := hP.hn8; omega) hr₁ hL_max hP.hm_ge1
      hP.hA1_pos hP.hT_pos hcardW_pos hcardW_le hW.1
      hβ hP.hTier0_a1t (Or.inr hW_ge_2m1) hr₂_sub
  let emb : H.induce (W : Set V_H) ↪g H := Embedding.induce (W : Set V_H)
  let G_out : Finset V_H := G_sub.map emb.toEmbedding
  let B_out : Finset V_H := B_sub.map emb.toEmbedding
  let 𝒜_out : V_H → Fin (psM n) → Finset V_H := fun w i =>
    if hw : w ∈ W then (𝒜_sub ⟨w, hw⟩ i).map emb.toEmbedding else ∅
  have hmap_disj : ∀ {A B : Finset W_sub}, Disjoint A B →
      Disjoint (A.map emb.toEmbedding) (B.map emb.toEmbedding) := by
    intro A B hAB
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_map.mp hxA with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hxB with ⟨b, hb, hba⟩
    exact Finset.disjoint_left.mp hAB ha (emb.injective hba ▸ hb)
  have hG_sub_W : G_out ⊆ W := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
    exact a.2
  have hB_sub_W : B_out ⊆ W := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
    exact a.2
  refine ⟨G_out, B_out, 𝒜_out, hmap_disj hGB_disj, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [G_out, B_out, Finset.mem_union, Finset.mem_map]
    constructor
    · rintro (⟨a, _, rfl⟩ | ⟨b, _, rfl⟩)
      · exact a.2
      · exact b.2
    · intro hxW
      have hmem : (⟨x, hxW⟩ : W_sub) ∈ G_sub ∪ B_sub := by
        rw [hGB_union]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp hmem with hG | hB
      · exact Or.inl ⟨⟨x, hxW⟩, hG, rfl⟩
      · exact Or.inr ⟨⟨x, hxW⟩, hB, rfl⟩
  · intro w hw
    rcases Finset.mem_map.mp hw with ⟨w', hw', rfl⟩
    have hval := h𝒜_valid w' hw'
    have hw'W : w'.1 ∈ W := Finset.mem_coe.mp w'.2
    have h𝒜_eq : ∀ i : Fin (psM n), 𝒜_out (emb.toEmbedding w') i = (𝒜_sub w' i).map emb.toEmbedding := by
      intro i
      change (if hw : w'.1 ∈ W then (𝒜_sub ⟨w'.1, hw⟩ i).map emb.toEmbedding else ∅) = _
      rw [dif_pos hw'W]
    refine ⟨?_, ?_⟩
    · intro i j hij
      rw [h𝒜_eq i, h𝒜_eq j]
      exact hmap_disj (hval.1 hij)
    · intro i
      rw [h𝒜_eq i]
      have hi := hval.2 i
      refine ⟨?_, by rw [Finset.card_map]; exact hi.1, by rw [Finset.card_map]; exact hi.2.1,
        hi.2.2.map_embedding emb⟩
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
      exact a.2
  · intro z hz
    have hbij : (G_out.filter (fun w => ∃ i : Fin (psM n), z ∈ 𝒜_out w i)).card =
        (G_sub.filter (fun w' => ∃ i : Fin (psM n), (⟨z, hz⟩ : W_sub) ∈ 𝒜_sub w' i)).card := by
      refine Finset.card_bij (fun w hw => ⟨w, hG_sub_W (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwG, i, hzi⟩
        rcases Finset.mem_map.mp hwG with ⟨w', hw', hEq⟩
        have hwW : w ∈ W := hEq ▸ Finset.mem_coe.mp w'.2
        have hw'_eq : w' = ⟨w, hwW⟩ := Subtype.ext hEq
        subst hw'_eq
        simp only [𝒜_out, dif_pos hwW, Finset.mem_map] at hzi
        rcases hzi with ⟨a, ha, haz⟩
        have ha_eq : a = ⟨z, hz⟩ := Subtype.ext haz
        exact Finset.mem_filter.mpr ⟨hw', i, ha_eq ▸ ha⟩
      · intro w₁ _ w₂ _ hEq
        exact congrArg Subtype.val hEq
      · intro w' hw'
        rcases Finset.mem_filter.mp hw' with ⟨hw'G, i, hzi⟩
        have hw'W : w'.1 ∈ W := Finset.mem_coe.mp w'.2
        refine ⟨w'.1, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨w', hw'G, rfl⟩, i, ?_⟩, rfl⟩
        dsimp only [𝒜_out]
        rw [dif_pos hw'W, Finset.mem_map]
        exact ⟨⟨z, hz⟩, hzi, rfl⟩
    rw [hbij]
    exact h𝒜_load ⟨z, hz⟩
  · have hcardB : B_out.card = B_sub.card := Finset.card_map _
    rw [hcardB]
    exact le_trans hB_le hHbd_le
  · intro hr₂_pos Y hYB
    have hYW : Y ⊆ W := le_trans hYB hB_sub_W
    let Y' : Finset W_sub := Y.subtype (· ∈ W)
    have hY'B : Y' ⊆ B_sub := by
      intro x hx
      have hxY : x.1 ∈ Y := (Finset.mem_subtype.mp hx)
      rcases Finset.mem_map.mp (hYB hxY) with ⟨b, hb, hbx⟩
      exact (Subtype.ext hbx) ▸ hb
    have hY'card : Y'.card = Y.card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_subtype.mp hx
      · intro x₁ _ x₂ _ hEq; exact Subtype.ext hEq
      · intro y hy; exact ⟨⟨y, hYW hy⟩, Finset.mem_subtype.mpr hy, rfl⟩
    have hind := hB_hered hr₂_pos Y' hY'B
    have hnest : indepNum ((H.induce (W : Set V_H)).induce (Y' : Set W_sub)) =
        indepNum (H.induce (Y : Set V_H)) := indepNum_induce_nested H hYW
    rw [hY'card, hnest] at hind
    exact hind

/-- **Tier-0 deterministic cascade builder (Lemma 5.4 Claim 1, Tier 0):**
Constructs `Tier0Output η₁ n H s1` from `ParamScheduleValid η₁ n` and `E1Event η₁ n H s1` by
invoking `exists_bootstrap_cascade` across `V_rest` (`r₁ = 5, r₂ = 7`), `V_bad` (`r₁ = r₂ = r`),
and every middle host `V_mid j`, `V_bad_mid` (`r₁ = r, r₂ = 0`). -/
noncomputable def build_tier0_output {η₁ : ℝ} {n : ℕ} {V_H : Type u}
    [Fintype V_H] [DecidableEq V_H]
    (hP : ParamScheduleValid η₁ n) (hcard_le : Fintype.card V_H ≤ n)
    {H : SimpleGraph V_H} (s1 : Stage1Partition (V_H := V_H) (psK n))
    (hE1 : E1Event η₁ n H s1) :
    Tier0Output η₁ n H s1 := by
  have hβ_bad_le : ((psM n * sDoubleStar n : ℝ) / (psLmaxBad n : ℝ)) ≤ 1 / 2 := by
    have hpos : (0 : ℝ) < (psM n * sDoubleStar n : ℝ) := by
      have hm : (0 : ℝ) < (psM n : ℝ) := Nat.cast_pos.mpr (by have := hP.hm_ge1; omega)
      have hs : (0 : ℝ) < (sDoubleStar n : ℝ) := Nat.cast_pos.mpr (by have := hP.hsDD_ge1; omega)
      positivity
    have hL : (psLmaxBad n : ℝ) = 4 * ((psM n : ℝ) * (sDoubleStar n : ℝ)) := by
      unfold psLmaxBad; push_cast; ring
    rw [hL, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ((psM n : ℝ) * (sDoubleStar n : ℝ)))]
    linarith
  have hrest_ex := run_tier0_on_part hP hcard_le H s1.V_rest hE1.hRest
    5 7 (psLmax n) (by omega) hP.hLmax_ge1 hP.hBeta_rest hP.hHbd_rest (fun _ => by
      have hβ_nn : 0 ≤ (psM n * sDoubleStar n : ℝ) / (psLmax n : ℝ) := by positivity
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg hβ_nn 7))
        hP.hPhase2_rest)
  have hbad_ex := run_tier0_on_part hP hcard_le H s1.V_bad hE1.hBad
    (psR n) (psR n) (psLmaxBad n) (by have := hP.hr_ge7; omega) hP.hLmaxBad_ge1
    hβ_bad_le hP.hHbd_bad (fun _ => by
      have hβ_nn : 0 ≤ (psM n * sDoubleStar n : ℝ) / (psLmaxBad n : ℝ) := by positivity
      have hW_le_n : (s1.V_bad.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_univ s1.V_bad) hcard_le
      have hmin_le : min (s1.V_bad.card : ℝ) (psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) ≤ (n : ℝ) :=
        le_trans (min_le_left _ _) hW_le_n
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left hmin_le (pow_nonneg hβ_nn (psR n)))
        hP.hPhase2_bad)
  let mkMid : ∀ (W : Finset V_H), Stage1PartOk η₁ n H W → MidTier0Output η₁ n H W := fun W hW => by
    have hmid_ex := run_tier0_on_part hP hcard_le H W hW
      (psR n) 0 (psLmaxBad n) (by have := hP.hr_ge7; omega) hP.hLmaxBad_ge1
      hβ_bad_le hP.hHbd_bad (fun h0 => by omega)
    let G_m := Classical.choose hmid_ex
    have h1 := Classical.choose_spec hmid_ex
    let B_m := Classical.choose h1
    have h2 := Classical.choose_spec h1
    let 𝒜_m := Classical.choose h2
    have h3 := Classical.choose_spec h2
    exact
      { G_mid := G_m
        B_mid_ex := B_m
        𝒜_mid := 𝒜_m
        hdisj := h3.1
        hunion := h3.2.1
        h𝒜_valid := h3.2.2.1
        hload := fun z hz => by
          dsimp only [G_m, 𝒜_m]
          simpa using h3.2.2.2.1 z hz
        hB_card := h3.2.2.2.2.1 }
  let G_r := Classical.choose hrest_ex
  have hr1 := Classical.choose_spec hrest_ex
  let B_r := Classical.choose hr1
  have hr2 := Classical.choose_spec hr1
  let 𝒜_r := Classical.choose hr2
  have hr3 := Classical.choose_spec hr2
  let G_b := Classical.choose hbad_ex
  have hb1 := Classical.choose_spec hbad_ex
  let B_b := Classical.choose hb1
  have hb2 := Classical.choose_spec hb1
  let 𝒜_b := Classical.choose hb2
  have hb3 := Classical.choose_spec hb2
  exact
    { G_rest0 := G_r
      B_rest0 := B_r
      𝒜_rest := 𝒜_r
      hrest_disj := hr3.1
      hrest_union := hr3.2.1
      hrest_valid := hr3.2.2.1
      hrest_load := hr3.2.2.2.1
      hrest_B_card := hr3.2.2.2.2.1
      hrest_hered := fun Y hY => by
        have hnat := hr3.2.2.2.2.2 (by omega) Y hY
        have hR : (Y.card : ℝ) ≤ (6 * 7 * psG n * indepNum (H.induce (Y : Set V_H)) : ℕ) := by
          exact_mod_cast hnat
        have hr7 : (7 : ℝ) ≤ (psR n : ℝ) := by exact_mod_cast hP.hr_ge7
        have hnn : 0 ≤ 6 * (psG n : ℝ) * (indepNum (H.induce (Y : Set V_H)) : ℝ) := by positivity
        unfold psKhered
        push_cast at hR
        nlinarith
      G_bad0 := G_b
      B_bad0 := B_b
      𝒜_bad := 𝒜_b
      hbad_disj := hb3.1
      hbad_union := hb3.2.1
      hbad_valid := hb3.2.2.1
      hbad_load := fun z hz => by
        dsimp only [G_b, 𝒜_b]
        simpa [two_mul] using hb3.2.2.2.1 z hz
      hbad_B_card := hb3.2.2.2.2.1
      hbad_hered := fun Y hY => by
        have hnat := hb3.2.2.2.2.2 (by have := hP.hr_ge7; omega) Y hY
        have hR : (Y.card : ℝ) ≤ (6 * psR n * psG n * indepNum (H.induce (Y : Set V_H)) : ℕ) := by
          exact_mod_cast hnat
        unfold psKhered
        push_cast at hR
        exact hR
      mid := fun j => mkMid (s1.V_mid j) (hE1.hMid j)
      badMid := mkMid s1.V_bad_mid hE1.hBadMid }

/-- Stage 2 random routing slices inside each middle host `V_mid j` and `V_bad_mid`. -/
structure Stage2Slices {V_H : Type u} [Fintype V_H] [DecidableEq V_H] {k : ℕ}
    (s1 : Stage1Partition (V_H := V_H) k) where
  W_route_mid : Fin k → Finset V_H
  hsub_mid : ∀ j : Fin k, W_route_mid j ⊆ s1.V_mid j
  W_route_bad : Finset V_H
  hsub_bad : W_route_bad ⊆ s1.V_bad_mid

/-- Stage 2 event `(i)`–`(iv)` of `E_mid` (Lemma 5.4) on a single middle host `W`. -/
structure MidHostEvent (η₁ : ℝ) (n : ℕ) {V_H : Type u} [Fintype V_H] [DecidableEq V_H]
    (H : SimpleGraph V_H) (W : Finset V_H) (tm : MidTier0Output η₁ n H W)
    (W_route : Finset V_H) : Prop where
  hTough : IsTough (H.induce (W_route : Set V_H)) (psTroute η₁ n)
  hCard : (W_route.card : ℝ) ≤ 2 * psP n * (n : ℝ)
  hExpand : ∀ I : Finset V_H, IsIndepSet H I →
    (1 / 2 : ℝ) * psP n * psT n * (I.card : ℝ) ≤ ((extNeighbors H I ∩ W_route).card : ℝ)
  hZ_card : ((W_route ∩ tm.B_mid_ex).card : ℝ) ≤
    2 * psQs n * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2 + 10 * psEll n
  hLoad : ∀ z ∈ W \ W_route,
    (((W_route ∩ tm.G_mid).filter (fun v => ∃ i : Fin (psM n), z ∈ tm.𝒜_mid v i)).card : ℝ) ≤
      8 * (psM n : ℝ) / (1000 * (sDoubleStar n : ℝ)) + 10 * psEll n
  hSurv : ∀ v ∈ W_route ∩ tm.G_mid,
    (psM n : ℝ) / 4 ≤
      ((Finset.univ.filter (fun i : Fin (psM n) => tm.𝒜_mid v i ⊆ W \ W_route)).card : ℝ)

/-- Stage 2 event `E_mid` (Lemma 5.4): `MidHostEvent` holds across all `k + 1` middle hosts. -/
structure EmidEvent (η₁ : ℝ) (n : ℕ) {V_H : Type u} [Fintype V_H] [DecidableEq V_H]
    (H : SimpleGraph V_H) (s1 : Stage1Partition (V_H := V_H) (psK n))
    (t0 : Tier0Output η₁ n H s1) (s2 : Stage2Slices s1) : Prop where
  hMid : ∀ j : Fin (psK n), MidHostEvent η₁ n H (s1.V_mid j) (t0.mid j) (s2.W_route_mid j)
  hBadMid : MidHostEvent η₁ n H s1.V_bad_mid t0.badMid s2.W_route_bad

/-- Combined `ℱ₂`-measurable deterministic output of Claim 1 of Lemma 5.4 across `V_rest`
(Tier 0 + Tiers `1..k`) and `V_bad` (Tier 0 + Tier 1). -/
structure Stage2DetOutput (η₁ : ℝ) (n : ℕ) {V_H : Type u} [Fintype V_H] [DecidableEq V_H]
    (H : SimpleGraph V_H) (s1 : Stage1Partition (V_H := V_H) (psK n)) where
  G_rest : Finset V_H
  B_k : Finset V_H
  hrest_disj : Disjoint G_rest B_k
  hrest_union : G_rest ∪ B_k = s1.V_rest
  cand_rest : V_H → Finset (Finset V_H)
  hcand_rest_card : ∀ w ∈ G_rest, (cand_rest w).card = psM n
  hcand_rest_sub : ∀ w ∈ G_rest, ∀ S ∈ cand_rest w,
    S ⊆ s1.V_rest ∪ Finset.univ.biUnion s1.V_mid
  hcand_rest_abs : ∀ w ∈ G_rest, ∀ S ∈ cand_rest w, MultiPathAbsorber H w S
  hcand_rest_proj_card : ∀ w ∈ G_rest, ∀ S ∈ cand_rest w, (S ∩ s1.V_rest).card ≤ sDoubleStar n
  hcand_rest_proj_disj : ∀ w ∈ G_rest, ∀ S₁ ∈ cand_rest w, ∀ S₂ ∈ cand_rest w, S₁ ≠ S₂ →
    Disjoint (S₁ ∩ s1.V_rest) (S₂ ∩ s1.V_rest)
  hcand_rest_mid_disj : ∀ w₁ ∈ G_rest, ∀ w₂ ∈ G_rest, w₁ ≠ w₂ →
    ∀ S₁ ∈ cand_rest w₁, ∀ S₂ ∈ cand_rest w₂,
      Disjoint (S₁ ∩ Finset.univ.biUnion s1.V_mid) (S₂ ∩ Finset.univ.biUnion s1.V_mid)
  hcand_rest_load : ∀ z ∈ s1.V_rest,
    (G_rest.filter (fun w => ∃ S ∈ cand_rest w, z ∈ S ∩ s1.V_rest)).card ≤
      12 * psLmax n + 4 * psK n * psR n * psM n * srest (Daux n)
  hBk_card : (B_k.card : ℝ) ≤ Real.exp 1 * psMstar η₁ n * (n : ℝ) / (psT n) ^ 3
  hS1 : ∀ Y : Finset V_H, Y ⊆ B_k →
    (Y.card : ℝ) ≤ psKhered n * (indepNum (H.induce (Y : Set V_H)) : ℝ)
  G_bad : Finset V_H
  B_bad1 : Finset V_H
  hbad_disj : Disjoint G_bad B_bad1
  hbad_union : G_bad ∪ B_bad1 = s1.V_bad
  cand_bad : V_H → Finset (Finset V_H)
  hcand_bad_card : ∀ w ∈ G_bad, (cand_bad w).card = psM n
  hcand_bad_sub : ∀ w ∈ G_bad, ∀ S ∈ cand_bad w, S ⊆ s1.V_bad ∪ s1.V_bad_mid
  hcand_bad_abs : ∀ w ∈ G_bad, ∀ S ∈ cand_bad w, MultiPathAbsorber H w S
  hcand_bad_proj_card : ∀ w ∈ G_bad, ∀ S ∈ cand_bad w, (S ∩ s1.V_bad).card ≤ sDoubleStar n
  hcand_bad_proj_disj : ∀ w ∈ G_bad, ∀ S₁ ∈ cand_bad w, ∀ S₂ ∈ cand_bad w, S₁ ≠ S₂ →
    Disjoint (S₁ ∩ s1.V_bad) (S₂ ∩ s1.V_bad)
  hcand_bad_mid_disj : ∀ w₁ ∈ G_bad, ∀ w₂ ∈ G_bad, w₁ ≠ w₂ →
    ∀ S₁ ∈ cand_bad w₁, ∀ S₂ ∈ cand_bad w₂,
      Disjoint (S₁ ∩ s1.V_bad_mid) (S₂ ∩ s1.V_bad_mid)
  hcand_bad_load : ∀ z ∈ s1.V_bad,
    (G_bad.filter (fun w => ∃ S ∈ cand_bad w, z ∈ S ∩ s1.V_bad)).card ≤
      2 * psR n * psLmaxBad n + 4 * psR n * psM n * srest (Daux n)
  hBbad1_card : (B_bad1.card : ℝ) ≤
    (2 * psC1 n * psM0 η₁ n + psC2 η₁ n + psC3 η₁ n) * (n : ℝ) / (psT n) ^ ((5 : ℝ) / 2)

/-- Lower bound `120 ln n ≤ D_j` for every tier `j ≥ 1` under `ParamScheduleValid`. -/
private lemma psFpScale_ge_120ell {η₁ : ℝ} {n : ℕ} (hP : ParamScheduleValid η₁ n)
    {j : ℕ} (hj : 1 ≤ j) :
    120 * psEll n ≤ (fpScale (psT n) (psM0 η₁ n) (psC1 n) (psC2 η₁ n) (psC3 η₁ n) j : ℝ) := by
  have hEll_pos : 0 < psEll n := by linarith [hP.hEll_gt1]
  have ht1 : (1 : ℝ) ≤ psT n := by
    have h120 : (1 : ℝ) ≤ 120 * psEll n := by linarith [hP.hEll_gt1]
    nlinarith [hP.ht_ge_120ell_sq]
  by_cases hj1 : j = 1
  · subst hj1
    rw [fpScale_one]
    have hsqrt : 120 * psEll n ≤ Real.sqrt (psT n) := by
      calc 120 * psEll n = Real.sqrt ((120 * psEll n) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (psT n) := Real.sqrt_le_sqrt hP.ht_ge_120ell_sq
    exact le_trans hsqrt (Nat.le_ceil _)
  · have hj2 : 2 ≤ j := by omega
    rw [fpScale_of_two_le _ _ _ _ _ hj2]
    exact le_trans (le_trans hP.hx2_ge_120ell (fpScaleReal_mono ht1 hj2)) (Nat.le_ceil _)

/-- Single hybrid pass step: packs private middle absorbers on `W` via `pack_simple_by_haxell`,
runs `exists_hybrid_pass` at scale `D_j`, and simplifies the residual bound into Proposition 4.4's
exact recurrence form (eq. (7)). -/
private lemma run_one_hybrid_pass {η₁ : ℝ} {n : ℕ} {V_H : Type u}
    [Fintype V_H] [DecidableEq V_H]
    (hHax : HaxellBoundedRankHyp.{u}) (hLdd : MpxLddHyp.{u})
    (hP : ParamScheduleValid η₁ n) (hcard_le : Fintype.card V_H ≤ n)
    (H : SimpleGraph V_H) (V_base B W W_route : Finset V_H)
    (tm : MidTier0Output η₁ n H W)
    (hB_sub : B ⊆ V_base) (hdisj_base_W : Disjoint V_base W)
    (hWroute_sub : W_route ⊆ W)
    (hhered : ∀ Y : Finset V_H, Y ⊆ B →
      (Y.card : ℝ) ≤ psKhered n * (indepNum (H.induce (Y : Set V_H)) : ℝ))
    (hMid : MidHostEvent η₁ n H W tm W_route)
    (j : ℕ) (hj : 1 ≤ j) :
    let D_j : ℕ := fpScale (psT n) (psM0 η₁ n) (psC1 n) (psC2 η₁ n) (psC3 η₁ n) j
    ∃ (G_out B_out : Finset V_H) (cand : V_H → Finset (Finset V_H)),
      Disjoint G_out B_out ∧
      G_out ∪ B_out = B ∧
      (∀ w ∈ G_out, (cand w).card = psM n) ∧
      (∀ w ∈ G_out, ∀ S ∈ cand w, S ⊆ V_base ∪ W) ∧
      (∀ w ∈ G_out, ∀ S ∈ cand w, MultiPathAbsorber H w S) ∧
      (∀ w ∈ G_out, ∀ S ∈ cand w, (S ∩ V_base).card ≤ sDoubleStar n) ∧
      (∀ w ∈ G_out, ∀ S₁ ∈ cand w, ∀ S₂ ∈ cand w, S₁ ≠ S₂ →
        Disjoint (S₁ ∩ V_base) (S₂ ∩ V_base)) ∧
      (∀ w₁ ∈ G_out, ∀ w₂ ∈ G_out, w₁ ≠ w₂ →
        ∀ S₁ ∈ cand w₁, ∀ S₂ ∈ cand w₂, Disjoint (S₁ ∩ W) (S₂ ∩ W)) ∧
      (∀ z ∈ V_base,
        (G_out.filter (fun w => ∃ S ∈ cand w, z ∈ S ∩ V_base)).card ≤
          4 * psR n * psM n * srest (Daux n)) ∧
      (B_out.card : ℝ) ≤
        psC1 n * (B.card : ℝ) * (D_j : ℝ) / psT n +
        psC2 η₁ n * (n : ℝ) / ((psT n) ^ 2 * (D_j : ℝ)) +
        psC3 η₁ n * (n : ℝ) / (psT n) ^ 3 := by
  classical
  intro D_j
  let W_abs : Finset V_H := W \ W_route
  let U_good : Finset V_H := W_route ∩ tm.G_mid
  let Z_mid : Finset V_H := W_route ∩ tm.B_mid_ex
  have hdisj_W : Disjoint W_route W_abs := Finset.disjoint_sdiff
  have hunion_W : W_route ∪ W_abs = W := Finset.union_sdiff_of_subset hWroute_sub
  have hdisj_BWroute : Disjoint B W_route := hdisj_base_W.mono hB_sub hWroute_sub
  have hdisj_BWabs : Disjoint B W_abs := hdisj_base_W.mono hB_sub Finset.sdiff_subset
  have hdisj_UZ : Disjoint U_good Z_mid :=
    tm.hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hunion_UZ : U_good ∪ Z_mid = W_route := by
    dsimp only [U_good, Z_mid]
    rw [← Finset.inter_union_distrib_left, tm.hunion]
    exact Finset.inter_eq_left.mpr hWroute_sub
  -- Middle pre-absorption via `pack_simple_by_haxell`
  obtain ⟨A, hA_prop, hA_disj⟩ :=
    pack_simple_by_haxell hHax H U_good W_abs (sDoubleStar n) (psM n)
      (Nat.floor (8 * (psM n : ℝ) / (1000 * (sDoubleStar n : ℝ)) + 10 * psEll n))
      (Nat.ceil ((psM n : ℝ) / 4)) tm.𝒜_mid
      (fun v hv => (tm.h𝒜_valid v (Finset.mem_inter.mp hv).2).1)
      (fun v hv i => by
        have hi := (tm.h𝒜_valid v (Finset.mem_inter.mp hv).2).2 i
        exact ⟨hi.2.1, hi.2.2.1, hi.2.2.2⟩)
      (fun v hv => Nat.ceil_le.mpr (hMid.hSurv v hv))
      (fun z hz => Nat.le_floor (hMid.hLoad z hz))
      hP.hMid_haxell_margin
  have hDj_ge : 120 * Real.log (n : ℝ) ≤ (D_j : ℝ) := psFpScale_ge_120ell hP hj
  have hDj_ge1 : (1 : ℝ) ≤ (D_j : ℝ) := by
    have h120 : (1 : ℝ) ≤ 120 * psEll n := by linarith [hP.hEll_gt1]
    exact le_trans h120 hDj_ge
  have hDj_pos : (0 : ℝ) < (D_j : ℝ) := by linarith
  -- Invoke Lemma 4.3 (`exists_hybrid_pass`)
  obtain ⟨G_out, B_out, 𝒮, hGB_disj, hGB_union, h𝒮_sub_abs, h𝒮_B, h𝒮_load, h𝒮_W_disj, hBout_le⟩ :=
    exists_hybrid_pass hLdd n D_j (psM n) (psKhered n) (psP n) (psTroute η₁ n) (psT n)
      H B W_route W_abs U_good Z_mid A
      (by have := hP.hn8; omega) hcard_le hDj_ge hP.hm_ge1
      hP.hK_pos hP.hP_pos hP.hTroute_pos hP.hT_pos
      hdisj_BWroute hdisj_BWabs hdisj_W hdisj_UZ hunion_UZ
      (fun v hv => (hA_prop v hv).2) (fun v hv => (hA_prop v hv).1) hA_disj
      hhered hMid.hTough (fun I _ hI => hMid.hExpand I hI)
      hP.hPt_ge_160fhyb hP.hTroute_ge_80fhyb
  let cand : V_H → Finset (Finset V_H) := fun w => Finset.univ.image (𝒮 w)
  have h𝒮_inter_base : ∀ w ∈ G_out, ∀ i : Fin (psM n), 𝒮 w i ∩ V_base = 𝒮 w i ∩ B := by
    intro w hw i
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hxS, hxV⟩
      refine ⟨hxS, ?_⟩
      have hxSub := (h𝒮_sub_abs w hw i).1 hxS
      rw [hunion_W] at hxSub
      rcases Finset.mem_union.mp hxSub with hxB | hxW
      · exact (Finset.mem_erase.mp hxB).2
      · exact (Finset.disjoint_left.mp hdisj_base_W hxV hxW).elim
    · rintro ⟨hxS, hxB⟩
      exact ⟨hxS, hB_sub hxB⟩
  have h𝒮_inj : ∀ w ∈ G_out, Function.Injective (𝒮 w) := by
    intro w hw i₁ i₂ hEq
    by_contra hne
    have hdisjB : Disjoint (𝒮 w i₁ ∩ B) (𝒮 w i₂ ∩ B) := (h𝒮_B w hw).1 hne
    have hdisjW : Disjoint (𝒮 w i₁ ∩ W) (𝒮 w i₂ ∩ W) := by
      simpa only [hunion_W] using h𝒮_W_disj w hw i₁ w hw i₂ (Or.inr hne)
    have hcard_pos : 0 < (𝒮 w i₁).card := by
      have := (h𝒮_sub_abs w hw i₁).2.two_le_card; omega
    obtain ⟨x, hx1⟩ := Finset.card_pos.mp hcard_pos
    have hx2 : x ∈ 𝒮 w i₂ := hEq ▸ hx1
    have hxSub := (h𝒮_sub_abs w hw i₁).1 hx1
    rw [hunion_W] at hxSub
    rcases Finset.mem_union.mp hxSub with hxB | hxW
    · exact Finset.disjoint_left.mp hdisjB
        (Finset.mem_inter.mpr ⟨hx1, (Finset.mem_erase.mp hxB).2⟩)
        (Finset.mem_inter.mpr ⟨hx2, (Finset.mem_erase.mp hxB).2⟩)
    · exact Finset.disjoint_left.mp hdisjW
        (Finset.mem_inter.mpr ⟨hx1, hxW⟩)
        (Finset.mem_inter.mpr ⟨hx2, hxW⟩)
  refine ⟨G_out, B_out, cand, hGB_disj, hGB_union, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    dsimp only [cand]
    rw [Finset.card_image_of_injective _ (h𝒮_inj w hw), Finset.card_univ, Fintype.card_fin]
  · intro w hw S hS
    rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
    intro x hx
    have hxSub := (h𝒮_sub_abs w hw i).1 hx
    rw [hunion_W] at hxSub
    rcases Finset.mem_union.mp hxSub with hxB | hxW
    · exact Finset.mem_union_left _ (hB_sub (Finset.mem_erase.mp hxB).2)
    · exact Finset.mem_union_right _ hxW
  · intro w hw S hS
    rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
    exact (h𝒮_sub_abs w hw i).2
  · intro w hw S hS
    rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
    rw [h𝒮_inter_base w hw i]
    exact le_trans ((h𝒮_B w hw).2 i) hP.hsrest_le_sDD
  · intro w hw S₁ hS₁ S₂ hS₂ hne
    rcases Finset.mem_image.mp hS₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨i₂, _, rfl⟩
    have hine : i₁ ≠ i₂ := fun h => hne (congrArg (𝒮 w) h)
    rw [h𝒮_inter_base w hw i₁, h𝒮_inter_base w hw i₂]
    exact (h𝒮_B w hw).1 hine
  · intro w₁ hw₁ w₂ hw₂ hne S₁ hS₁ S₂ hS₂
    rcases Finset.mem_image.mp hS₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨i₂, _, rfl⟩
    simpa only [hunion_W] using h𝒮_W_disj w₁ hw₁ i₁ w₂ hw₂ i₂ (Or.inl hne)
  · intro z _
    by_cases hzB : z ∈ B
    · have hsub : G_out.filter (fun w => ∃ S ∈ cand w, z ∈ S ∩ V_base) ⊆
          G_out.filter (fun w => ∃ i : Fin (psM n), z ∈ 𝒮 w i ∩ B) := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwG, S, hS, hzS⟩
        rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
        rw [h𝒮_inter_base w hwG i] at hzS
        exact Finset.mem_filter.mpr ⟨hwG, i, hzS⟩
      exact le_trans (Finset.card_le_card hsub) (h𝒮_load z hzB)
    · have hemp : G_out.filter (fun w => ∃ S ∈ cand w, z ∈ S ∩ V_base) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w hw
        rintro ⟨S, hS, hzS⟩
        rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
        rw [h𝒮_inter_base w hw i] at hzS
        exact hzB (Finset.mem_inter.mp hzS).2
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  · -- Simplify `hBout_le` into Proposition 4.4's exact recurrence eq. (7)
    have hP_pos : 0 < psP n := hP.hP_pos
    have hT_pos : 0 < psT n := hP.hT_pos
    have hTr_pos : 0 < psTroute η₁ n := hP.hTroute_pos
    have hA_eq : ((psR n : ℝ) * psKhered n) / (psP n * psT n) = psA n / psT n := by
      unfold psA; rw [div_div]
    have hA_nn : 0 ≤ psA n / psT n := by
      have : 0 ≤ psA n := by
        unfold psA
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hP.hK_pos)) (le_of_lt hP.hP_pos)
      exact div_nonneg this (le_of_lt hT_pos)
    have hterm1 :
        8 * (psM n : ℝ) * (B.card : ℝ) * (srest (Daux n) : ℝ) * ((D_j : ℝ) + 1) ≤
          16 * (psM n : ℝ) * (srest (Daux n) : ℝ) * (B.card : ℝ) * (D_j : ℝ) := by
      have hnn : 0 ≤ (psM n : ℝ) * (B.card : ℝ) * (srest (Daux n) : ℝ) := by positivity
      nlinarith
    have hterm_mid :
        8 * (Z_mid.card : ℝ) + 160 * (psFhyb n : ℝ) ≤
          17 * psQs n * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2 := by
      have hZ := hMid.hZ_card
      have hEx := hP.hExtra_absorb
      have h16 :
          8 * (2 * psQs n * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) +
            psQs n * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2 =
          17 * psQs n * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2 := by ring
      dsimp only [Z_mid]
      linarith
    have hη₁_pos : 0 < η₁ := by
      have hT : 0 < η₁ * (psP n) ^ 2 * psT n := hP.hTroute_pos
      have hden : 0 < (psP n) ^ 2 * psT n := by positivity
      nlinarith
    have hterm_last :
        9600 * (psFhyb n : ℝ) * psEll n * (W_route.card : ℝ) / ((D_j : ℝ) * psTroute η₁ n) ≤
          19200 * (psFhyb n : ℝ) * psEll n * (n : ℝ) / (η₁ * psP n * psT n * (D_j : ℝ)) := by
      have hnum_le :
          9600 * (psFhyb n : ℝ) * psEll n * (W_route.card : ℝ) ≤
            9600 * (psFhyb n : ℝ) * psEll n * (2 * psP n * (n : ℝ)) := by
        have hEll_nn : 0 ≤ psEll n := by linarith [hP.hEll_gt1]
        have hnn : 0 ≤ 9600 * (psFhyb n : ℝ) * psEll n := by positivity
        exact mul_le_mul_of_nonneg_left hMid.hCard hnn
      have hstep :
          9600 * (psFhyb n : ℝ) * psEll n * (W_route.card : ℝ) / ((D_j : ℝ) * psTroute η₁ n) ≤
            9600 * (psFhyb n : ℝ) * psEll n * (2 * psP n * (n : ℝ)) /
              ((D_j : ℝ) * psTroute η₁ n) :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
      have heq :
          9600 * (psFhyb n : ℝ) * psEll n * (2 * psP n * (n : ℝ)) /
              ((D_j : ℝ) * psTroute η₁ n) =
            19200 * (psFhyb n : ℝ) * psEll n * (n : ℝ) / (η₁ * psP n * psT n * (D_j : ℝ)) := by
        unfold psTroute
        have hη_ne : η₁ ≠ 0 := ne_of_gt hη₁_pos
        have hP_ne : psP n ≠ 0 := ne_of_gt hP_pos
        have hT_ne : psT n ≠ 0 := ne_of_gt hT_pos
        have hD_ne : (D_j : ℝ) ≠ 0 := ne_of_gt hDj_pos
        field_simp [hη_ne, hP_ne, hT_ne, hD_ne]
        ring
      exact heq ▸ hstep
    have hinner :
        8 * (psM n : ℝ) * (B.card : ℝ) * (srest (Daux n) : ℝ) * ((D_j : ℝ) + 1) +
          8 * (Z_mid.card : ℝ) + 160 * (psFhyb n : ℝ) +
          9600 * (psFhyb n : ℝ) * psEll n * (W_route.card : ℝ) / ((D_j : ℝ) * psTroute η₁ n) ≤
        16 * (psM n : ℝ) * (srest (Daux n) : ℝ) * (B.card : ℝ) * (D_j : ℝ) +
          19200 * (psFhyb n : ℝ) * psEll n * (n : ℝ) / (η₁ * psP n * psT n * (D_j : ℝ)) +
          17 * psQs n * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner hA_nn
    have hBout' : (B_out.card : ℝ) ≤ (psA n / psT n) *
        (16 * (psM n : ℝ) * (srest (Daux n) : ℝ) * (B.card : ℝ) * (D_j : ℝ) +
          19200 * (psFhyb n : ℝ) * psEll n * (n : ℝ) / (η₁ * psP n * psT n * (D_j : ℝ)) +
          17 * psQs n * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) := by
      refine le_trans ?_ hmul
      change (B_out.card : ℝ) ≤ (psA n / psT n) * _
      rw [← hA_eq]
      exact hBout_le
    have hrhs_eq :
        (psA n / psT n) *
          (16 * (psM n : ℝ) * (srest (Daux n) : ℝ) * (B.card : ℝ) * (D_j : ℝ) +
            19200 * (psFhyb n : ℝ) * psEll n * (n : ℝ) / (η₁ * psP n * psT n * (D_j : ℝ)) +
            17 * psQs n * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) =
        psC1 n * (B.card : ℝ) * (D_j : ℝ) / psT n +
        psC2 η₁ n * (n : ℝ) / ((psT n) ^ 2 * (D_j : ℝ)) +
        psC3 η₁ n * (n : ℝ) / (psT n) ^ 3 := by
      unfold psC1 psC2 psC3
      have hη_ne : η₁ ≠ 0 := ne_of_gt hη₁_pos
      have hP_ne : psP n ≠ 0 := ne_of_gt hP_pos
      have hT_ne : psT n ≠ 0 := ne_of_gt hT_pos
      have hD_ne : (D_j : ℝ) ≠ 0 := ne_of_gt hDj_pos
      field_simp [hη_ne, hP_ne, hT_ne, hD_ne]
    exact hrhs_eq ▸ hBout'

/-- `j`-step induction running `run_one_hybrid_pass` sequentially on `t0.B_rest0` using middle hosts
`s1.V_mid 0, …, s1.V_mid (j - 1)` for any `j ≤ psK n`. -/
private lemma iterate_rest_hybrid_passes {η₁ : ℝ} {n : ℕ} {V_H : Type u}
    [Fintype V_H] [DecidableEq V_H]
    (hHax : HaxellBoundedRankHyp.{u}) (hLdd : MpxLddHyp.{u})
    (hP : ParamScheduleValid η₁ n) (hcard_le : Fintype.card V_H ≤ n)
    (H : SimpleGraph V_H) (s1 : Stage1Partition (V_H := V_H) (psK n))
    (t0 : Tier0Output η₁ n H s1) (s2 : Stage2Slices s1)
    (hEmid : EmidEvent η₁ n H s1 t0 s2) :
    ∀ j : ℕ, j ≤ psK n →
      ∃ (B_seq : ℕ → Finset V_H) (G_cum : Finset V_H) (cand_hyb : V_H → Finset (Finset V_H)),
        B_seq 0 = t0.B_rest0 ∧
        (∀ i ≤ j, B_seq i ⊆ t0.B_rest0) ∧
        Disjoint G_cum (B_seq j) ∧
        G_cum ∪ B_seq j = t0.B_rest0 ∧
        (∀ w ∈ G_cum, (cand_hyb w).card = psM n) ∧
        (∀ w ∈ G_cum, ∀ S ∈ cand_hyb w,
          S ⊆ s1.V_rest ∪ (Finset.univ.filter (fun idx : Fin (psK n) => idx.1 < j)).biUnion s1.V_mid) ∧
        (∀ w ∈ G_cum, ∀ S ∈ cand_hyb w, MultiPathAbsorber H w S) ∧
        (∀ w ∈ G_cum, ∀ S ∈ cand_hyb w, (S ∩ s1.V_rest).card ≤ sDoubleStar n) ∧
        (∀ w ∈ G_cum, ∀ S₁ ∈ cand_hyb w, ∀ S₂ ∈ cand_hyb w, S₁ ≠ S₂ →
          Disjoint (S₁ ∩ s1.V_rest) (S₂ ∩ s1.V_rest)) ∧
        (∀ w₁ ∈ G_cum, ∀ w₂ ∈ G_cum, w₁ ≠ w₂ →
          ∀ S₁ ∈ cand_hyb w₁, ∀ S₂ ∈ cand_hyb w₂,
            Disjoint (S₁ ∩ Finset.univ.biUnion s1.V_mid) (S₂ ∩ Finset.univ.biUnion s1.V_mid)) ∧
        (∀ z ∈ s1.V_rest,
          (G_cum.filter (fun w => ∃ S ∈ cand_hyb w, z ∈ S ∩ s1.V_rest)).card ≤
            4 * j * psR n * psM n * srest (Daux n)) ∧
        (∀ i, 1 ≤ i → i ≤ j →
          ((B_seq i).card : ℝ) ≤
            psC1 n * ((B_seq (i - 1)).card : ℝ) *
              (fpScale (psT n) (psM0 η₁ n) (psC1 n) (psC2 η₁ n) (psC3 η₁ n) i : ℝ) / psT n +
            psC2 η₁ n * (n : ℝ) /
              ((psT n) ^ 2 *
                (fpScale (psT n) (psM0 η₁ n) (psC1 n) (psC2 η₁ n) (psC3 η₁ n) i : ℝ)) +
            psC3 η₁ n * (n : ℝ) / (psT n) ^ 3) := by
  classical
  have hB0_sub_rest : t0.B_rest0 ⊆ s1.V_rest := t0.hrest_union ▸ Finset.subset_union_right
  have hdisj_rest_midAll : Disjoint s1.V_rest (Finset.univ.biUnion s1.V_mid) := by
    rw [Finset.disjoint_biUnion_right]
    intro idx _
    exact s1.hdisj_rest_mid idx
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ => t0.B_rest0, ∅, fun _ => ∅, rfl, fun _ _ => le_rfl,
      Finset.disjoint_empty_left _, Finset.empty_union _,
      fun _ hw => (Finset.notMem_empty _ hw).elim,
      fun _ hw => (Finset.notMem_empty _ hw).elim,
      fun _ hw => (Finset.notMem_empty _ hw).elim,
      fun _ hw => (Finset.notMem_empty _ hw).elim,
      fun _ hw => (Finset.notMem_empty _ hw).elim,
      fun _ hw => (Finset.notMem_empty _ hw).elim,
      fun _ _ => by simp,
      fun _ hi1 hi0 => by omega⟩
  | succ j ih =>
    intro hj1
    obtain ⟨B_seq, G_cum, cand_hyb, hB0, hB_sub, hGB_disj, hGB_union, hcard_c, hsub_c,
      habs_c, hproj_card_c, hproj_disj_c, hmid_disj_c, hload_c, hrec_c⟩ := ih (by omega)
    let idx : Fin (psK n) := ⟨j, by omega⟩
    have hBj_sub_B0 : B_seq j ⊆ t0.B_rest0 := hB_sub j le_rfl
    have hBj_sub_rest : B_seq j ⊆ s1.V_rest := le_trans hBj_sub_B0 hB0_sub_rest
    obtain ⟨G_out, B_out, cand_out, hGout_Bout, hGout_union, hcard_o, hsub_o, habs_o,
      hproj_card_o, hproj_disj_o, hmid_disj_o, hload_o, hrec_o⟩ :=
      run_one_hybrid_pass hHax hLdd hP hcard_le H s1.V_rest (B_seq j) (s1.V_mid idx)
        (s2.W_route_mid idx) (t0.mid idx) hBj_sub_rest (s1.hdisj_rest_mid idx)
        (s2.hsub_mid idx) (fun Y hY => t0.hrest_hered Y (le_trans hY hBj_sub_B0))
        (hEmid.hMid idx) (j + 1) (by omega)
    let B_seq' : ℕ → Finset V_H := fun i => if i = j + 1 then B_out else B_seq i
    let G_cum' : Finset V_H := G_cum ∪ G_out
    let cand_hyb' : V_H → Finset (Finset V_H) := fun w =>
      if w ∈ G_cum then cand_hyb w else cand_out w
    have hGout_sub_Bj : G_out ⊆ B_seq j := hGout_union ▸ Finset.subset_union_left
    have hBout_sub_Bj : B_out ⊆ B_seq j := hGout_union ▸ Finset.subset_union_right
    have hGcum_Gout : Disjoint G_cum G_out := hGB_disj.mono_right hGout_sub_Bj
    have hGcum_Bout : Disjoint G_cum B_out := hGB_disj.mono_right hBout_sub_Bj
    have hPrev_disj_idx :
        Disjoint ((Finset.univ.filter (fun idx' : Fin (psK n) => idx'.1 < j)).biUnion s1.V_mid)
          (s1.V_mid idx) := by
      rw [Finset.disjoint_biUnion_left]
      intro idx' hidx'
      have hlt : idx'.1 < j := (Finset.mem_filter.mp hidx').2
      have hne : idx' ≠ idx := fun h => by
        have := congrArg Fin.val h
        dsimp only [idx] at this
        omega
      exact s1.hdisj_mid_pw hne
    have hPrev_sub_next :
        (Finset.univ.filter (fun idx' : Fin (psK n) => idx'.1 < j)).biUnion s1.V_mid ⊆
        (Finset.univ.filter (fun idx' : Fin (psK n) => idx'.1 < j + 1)).biUnion s1.V_mid := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨idx', hidx', hx'⟩
      have hlt : idx'.1 < j := (Finset.mem_filter.mp hidx').2
      exact Finset.mem_biUnion.mpr ⟨idx', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hx'⟩
    have hMid_inter_eq_o : ∀ w ∈ G_out, ∀ S ∈ cand_out w,
        S ∩ Finset.univ.biUnion s1.V_mid = S ∩ s1.V_mid idx := by
      intro w hw S hS
      ext x
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hxS, hxM⟩
        refine ⟨hxS, ?_⟩
        rcases Finset.mem_union.mp (hsub_o w hw S hS hxS) with hxR | hxI
        · exact (Finset.disjoint_left.mp hdisj_rest_midAll hxR hxM).elim
        · exact hxI
      · rintro ⟨hxS, hxI⟩
        exact ⟨hxS, Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, hxI⟩⟩
    have hMid_inter_sub_c : ∀ w ∈ G_cum, ∀ S ∈ cand_hyb w,
        S ∩ Finset.univ.biUnion s1.V_mid ⊆
          (Finset.univ.filter (fun idx' : Fin (psK n) => idx'.1 < j)).biUnion s1.V_mid := by
      intro w hw S hS x hx
      rcases Finset.mem_inter.mp hx with ⟨hxS, hxM⟩
      rcases Finset.mem_union.mp (hsub_c w hw S hS hxS) with hxR | hxPrev
      · exact (Finset.disjoint_left.mp hdisj_rest_midAll hxR hxM).elim
      · exact hxPrev
    refine ⟨B_seq', G_cum', cand_hyb', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [B_seq', hB0]
    · intro i hi
      by_cases hij : i = j + 1
      · simp [B_seq', hij]
        exact le_trans hBout_sub_Bj hBj_sub_B0
      · simp [B_seq', hij]
        exact hB_sub i (by omega)
    · simpa only [B_seq', ↓reduceIte] using Finset.disjoint_union_left.mpr ⟨hGcum_Bout, hGout_Bout⟩
    · simp only [B_seq', ↓reduceIte, G_cum']
      rw [Finset.union_assoc, hGout_union, hGB_union]
    · intro w hw
      rcases Finset.mem_union.mp hw with hwc | hwo
      · simp only [cand_hyb', if_pos hwc]; exact hcard_c w hwc
      · have hnot : w ∉ G_cum := Finset.disjoint_right.mp hGcum_Gout hwo
        simp only [cand_hyb', if_neg hnot]; exact hcard_o w hwo
    · intro w hw S hS
      rcases Finset.mem_union.mp hw with hwc | hwo
      · simp only [cand_hyb', if_pos hwc] at hS
        exact le_trans (hsub_c w hwc S hS) (Finset.union_subset_union_right hPrev_sub_next)
      · have hnot : w ∉ G_cum := Finset.disjoint_right.mp hGcum_Gout hwo
        simp only [cand_hyb', if_neg hnot] at hS
        refine le_trans (hsub_o w hwo S hS) (Finset.union_subset_union_right ?_)
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [idx]⟩, hx⟩
    · intro w hw S hS
      rcases Finset.mem_union.mp hw with hwc | hwo
      · simp only [cand_hyb', if_pos hwc] at hS; exact habs_c w hwc S hS
      · have hnot : w ∉ G_cum := Finset.disjoint_right.mp hGcum_Gout hwo
        simp only [cand_hyb', if_neg hnot] at hS; exact habs_o w hwo S hS
    · intro w hw S hS
      rcases Finset.mem_union.mp hw with hwc | hwo
      · simp only [cand_hyb', if_pos hwc] at hS; exact hproj_card_c w hwc S hS
      · have hnot : w ∉ G_cum := Finset.disjoint_right.mp hGcum_Gout hwo
        simp only [cand_hyb', if_neg hnot] at hS; exact hproj_card_o w hwo S hS
    · intro w hw S₁ hS₁ S₂ hS₂ hne
      rcases Finset.mem_union.mp hw with hwc | hwo
      · simp only [cand_hyb', if_pos hwc] at hS₁ hS₂
        exact hproj_disj_c w hwc S₁ hS₁ S₂ hS₂ hne
      · have hnot : w ∉ G_cum := Finset.disjoint_right.mp hGcum_Gout hwo
        simp only [cand_hyb', if_neg hnot] at hS₁ hS₂
        exact hproj_disj_o w hwo S₁ hS₁ S₂ hS₂ hne
    · intro w₁ hw₁ w₂ hw₂ hne S₁ hS₁ S₂ hS₂
      rcases Finset.mem_union.mp hw₁ with h1c | h1o <;>
        rcases Finset.mem_union.mp hw₂ with h2c | h2o
      · simp only [cand_hyb', if_pos h1c] at hS₁
        simp only [cand_hyb', if_pos h2c] at hS₂
        exact hmid_disj_c w₁ h1c w₂ h2c hne S₁ hS₁ S₂ hS₂
      · have h2not : w₂ ∉ G_cum := Finset.disjoint_right.mp hGcum_Gout h2o
        simp only [cand_hyb', if_pos h1c] at hS₁
        simp only [cand_hyb', if_neg h2not] at hS₂
        rw [hMid_inter_eq_o w₂ h2o S₂ hS₂]
        exact hPrev_disj_idx.mono (hMid_inter_sub_c w₁ h1c S₁ hS₁) Finset.inter_subset_right
      · have h1not : w₁ ∉ G_cum := Finset.disjoint_right.mp hGcum_Gout h1o
        simp only [cand_hyb', if_neg h1not] at hS₁
        simp only [cand_hyb', if_pos h2c] at hS₂
        rw [hMid_inter_eq_o w₁ h1o S₁ hS₁]
        exact (hPrev_disj_idx.mono (hMid_inter_sub_c w₂ h2c S₂ hS₂) Finset.inter_subset_right).symm
      · have h1not : w₁ ∉ G_cum := Finset.disjoint_right.mp hGcum_Gout h1o
        have h2not : w₂ ∉ G_cum := Finset.disjoint_right.mp hGcum_Gout h2o
        simp only [cand_hyb', if_neg h1not] at hS₁
        simp only [cand_hyb', if_neg h2not] at hS₂
        rw [hMid_inter_eq_o w₁ h1o S₁ hS₁, hMid_inter_eq_o w₂ h2o S₂ hS₂]
        exact hmid_disj_o w₁ h1o w₂ h2o hne S₁ hS₁ S₂ hS₂
    · intro z hz
      have hsub : G_cum'.filter (fun w => ∃ S ∈ cand_hyb' w, z ∈ S ∩ s1.V_rest) ⊆
          G_cum.filter (fun w => ∃ S ∈ cand_hyb w, z ∈ S ∩ s1.V_rest) ∪
          G_out.filter (fun w => ∃ S ∈ cand_out w, z ∈ S ∩ s1.V_rest) := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwG, S, hS, hzS⟩
        rcases Finset.mem_union.mp hwG with hwc | hwo
        · simp only [cand_hyb', if_pos hwc] at hS
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwc, S, hS, hzS⟩)
        · have hnot : w ∉ G_cum := Finset.disjoint_right.mp hGcum_Gout hwo
          simp only [cand_hyb', if_neg hnot] at hS
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwo, S, hS, hzS⟩)
      have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h2 := hload_c z hz
      have h3 := hload_o z hz
      have hmul : 4 * (j + 1) * psR n * psM n * srest (Daux n) =
          4 * j * psR n * psM n * srest (Daux n) + 4 * psR n * psM n * srest (Daux n) := by ring
      omega
    · intro i hi1 hij
      by_cases heq : i = j + 1
      · subst heq
        have hjne : j ≠ j + 1 := by omega
        simpa [B_seq', hjne] using hrec_o
      · have hil : i ≤ j := by omega
        have hi_ne : i ≠ j + 1 := heq
        have hip_ne : i - 1 ≠ j + 1 := by omega
        simpa [B_seq', hi_ne, hip_ne] using hrec_c i hi1 hil

/-- **Stage-2 deterministic composition (Lemma 5.4 Claim 1, full Tiers `0..k` and `0..1`):**
Constructs `Stage2DetOutput η₁ n H s1` from `ParamScheduleValid η₁ n`, `Tier0Output`, and
`EmidEvent` via middle Haxell pre-absorption (`pack_simple_by_haxell`), `k + 1` hybrid passes
(`exists_hybrid_pass`), and Proposition 4.4 (`hierarchical_fixed_point_contraction_finset`). -/
noncomputable def build_stage2_det_output {η₁ : ℝ} {n : ℕ} {V_H : Type u}
    [Fintype V_H] [DecidableEq V_H]
    (hHax : HaxellBoundedRankHyp.{u}) (hLdd : MpxLddHyp.{u})
    (hP : ParamScheduleValid η₁ n) (hcard_le : Fintype.card V_H ≤ n)
    {H : SimpleGraph V_H} (s1 : Stage1Partition (V_H := V_H) (psK n))
    (t0 : Tier0Output η₁ n H s1) (s2 : Stage2Slices s1)
    (hEmid : EmidEvent η₁ n H s1 t0 s2) :
    Stage2DetOutput η₁ n H s1 := by
  classical
  have hdisj_rest_midAll : Disjoint s1.V_rest (Finset.univ.biUnion s1.V_mid) := by
    rw [Finset.disjoint_biUnion_right]
    intro idx _
    exact s1.hdisj_rest_mid idx
  -- 1. Iterate `psK n` hybrid passes on `V_rest`
  have hrest_it := iterate_rest_hybrid_passes hHax hLdd hP hcard_le H s1 t0 s2 hEmid (psK n) le_rfl
  let B_seq := Classical.choose hrest_it
  have hr1 := Classical.choose_spec hrest_it
  let G_cum := Classical.choose hr1
  have hr2 := Classical.choose_spec hr1
  let cand_hyb := Classical.choose hr2
  have hr3 := Classical.choose_spec hr2
  rcases hr3 with ⟨hB0, hB_sub, hGcum_Bk, hGcum_union, hcard_hyb, hsub_hyb, habs_hyb,
    hproj_card_hyb, hproj_disj_hyb, hmid_disj_hyb, hload_hyb, hrec_hyb⟩
  have hfp_rest := hierarchical_fixed_point_contraction_finset n (psK n) (psT n)
    (psM0 η₁ n) (psC1 n) (psC2 η₁ n) (psC3 η₁ n) B_seq
    (by have := hP.hn8; omega) (by have := hP.hk_ge2; omega)
    hP.hT_pos hP.hM0_pos hP.hC1_pos hP.hC2_pos hP.hC3_pos
    hP.ht_ge_120ell_sq hP.hM_init (fun _ => hP.hx2_ge_120ell)
    (by dsimp only [B_seq]; rw [hB0]; exact t0.hrest_B_card) hrec_hyb
  have hBk_card : ((B_seq (psK n)).card : ℝ) ≤ Real.exp 1 * psMstar η₁ n * (n : ℝ) / (psT n) ^ 3 :=
    hfp_rest.2.2.2 rfl hP.hT_le_n
  -- 2. Single hybrid pass on `V_bad` using `s1.V_bad_mid`
  have hBbad0_sub : t0.B_bad0 ⊆ s1.V_bad := t0.hbad_union ▸ Finset.subset_union_right
  have hbad_pass := run_one_hybrid_pass hHax hLdd hP hcard_le H s1.V_bad t0.B_bad0
    s1.V_bad_mid s2.W_route_bad t0.badMid hBbad0_sub s1.hdisj_bad_badMid s2.hsub_bad
    t0.hbad_hered hEmid.hBadMid 1 le_rfl
  let G_bad1 := Classical.choose hbad_pass
  have hb1 := Classical.choose_spec hbad_pass
  let B_bad1 := Classical.choose hb1
  have hb2 := Classical.choose_spec hb1
  let cand_bad1 := Classical.choose hb2
  have hb3 := Classical.choose_spec hb2
  rcases hb3 with ⟨hGbad1_disj, hGbad1_union, hcard_bad1, hsub_bad1, habs_bad1,
    hproj_card_bad1, hproj_disj_bad1, hmid_disj_bad1, hload_bad1, hrec_bad1⟩
  let B_seq_bad : ℕ → Finset V_H := fun j => if j = 0 then t0.B_bad0 else B_bad1
  have hfp_bad := hierarchical_fixed_point_contraction_finset n 1 (psT n)
    (psM0 η₁ n) (psC1 n) (psC2 η₁ n) (psC3 η₁ n) B_seq_bad
    (by have := hP.hn8; omega) le_rfl
    hP.hT_pos hP.hM0_pos hP.hC1_pos hP.hC2_pos hP.hC3_pos
    hP.ht_ge_120ell_sq hP.hM_init (fun h => by omega)
    (by simpa [B_seq_bad] using t0.hbad_B_card)
    (fun j hj1 hjle => by
      have hj : j = 1 := by omega
      subst hj
      simpa [B_seq_bad, B_bad1] using hrec_bad1)
  have hBbad1_card : (B_bad1.card : ℝ) ≤
      (2 * psC1 n * psM0 η₁ n + psC2 η₁ n + psC3 η₁ n) * (n : ℝ) / (psT n) ^ ((5 : ℝ) / 2) := by
    simpa [B_seq_bad] using hfp_bad.2.1.1
  -- 3. Merge Tier 0 + Tiers `1..k` on `V_rest`, and Tier 0 + Tier 1 on `V_bad`
  let G_rest : Finset V_H := t0.G_rest0 ∪ G_cum
  let B_k : Finset V_H := B_seq (psK n)
  let cand_rest : V_H → Finset (Finset V_H) := fun w =>
    if w ∈ t0.G_rest0 then Finset.univ.image (t0.𝒜_rest w) else cand_hyb w
  let G_bad : Finset V_H := t0.G_bad0 ∪ G_bad1
  let cand_bad : V_H → Finset (Finset V_H) := fun w =>
    if w ∈ t0.G_bad0 then Finset.univ.image (t0.𝒜_bad w) else cand_bad1 w
  have hGcum_sub_B0 : G_cum ⊆ t0.B_rest0 := hGcum_union ▸ Finset.subset_union_left
  have hBk_sub_B0 : B_k ⊆ t0.B_rest0 := hB_sub (psK n) le_rfl
  have hGrest0_Gcum : Disjoint t0.G_rest0 G_cum := t0.hrest_disj.mono_right hGcum_sub_B0
  have hGrest0_Bk : Disjoint t0.G_rest0 B_k := t0.hrest_disj.mono_right hBk_sub_B0
  have hGbad1_sub_B0 : G_bad1 ⊆ t0.B_bad0 := hGbad1_union ▸ Finset.subset_union_left
  have hBbad1_sub_B0 : B_bad1 ⊆ t0.B_bad0 := hGbad1_union ▸ Finset.subset_union_right
  have hGbad0_Gbad1 : Disjoint t0.G_bad0 G_bad1 := t0.hbad_disj.mono_right hGbad1_sub_B0
  have hGbad0_Bbad1 : Disjoint t0.G_bad0 B_bad1 := t0.hbad_disj.mono_right hBbad1_sub_B0
  have h𝒜_rest_inj : ∀ w ∈ t0.G_rest0, Function.Injective (t0.𝒜_rest w) := by
    intro w hw i j hEq
    by_contra hne
    have hdisj : Disjoint (t0.𝒜_rest w i) (t0.𝒜_rest w j) := (t0.hrest_valid w hw).1 hne
    rw [hEq] at hdisj
    have hpos : 0 < (t0.𝒜_rest w j).card := by have := ((t0.hrest_valid w hw).2 j).2.1; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact Finset.disjoint_left.mp hdisj hx hx
  have h𝒜_bad_inj : ∀ w ∈ t0.G_bad0, Function.Injective (t0.𝒜_bad w) := by
    intro w hw i j hEq
    by_contra hne
    have hdisj : Disjoint (t0.𝒜_bad w i) (t0.𝒜_bad w j) := (t0.hbad_valid w hw).1 hne
    rw [hEq] at hdisj
    have hpos : 0 < (t0.𝒜_bad w j).card := by have := ((t0.hbad_valid w hw).2 j).2.1; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact Finset.disjoint_left.mp hdisj hx hx
  exact
    { G_rest := G_rest
      B_k := B_k
      hrest_disj := Finset.disjoint_union_left.mpr ⟨hGrest0_Bk, hGcum_Bk⟩
      hrest_union := by
        dsimp only [G_rest, B_k]
        rw [Finset.union_assoc, hGcum_union, t0.hrest_union]
      cand_rest := cand_rest
      hcand_rest_card := fun w hw => by
        rcases Finset.mem_union.mp hw with hw0 | hwc
        · simp only [cand_rest, if_pos hw0]
          rw [Finset.card_image_of_injective _ (h𝒜_rest_inj w hw0), Finset.card_univ, Fintype.card_fin]
        · have hnot : w ∉ t0.G_rest0 := Finset.disjoint_right.mp hGrest0_Gcum hwc
          simp only [cand_rest, if_neg hnot]
          exact hcard_hyb w hwc
      hcand_rest_sub := fun w hw S hS => by
        rcases Finset.mem_union.mp hw with hw0 | hwc
        · simp only [cand_rest, if_pos hw0] at hS
          rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
          exact le_trans ((t0.hrest_valid w hw0).2 i).1 Finset.subset_union_left
        · have hnot : w ∉ t0.G_rest0 := Finset.disjoint_right.mp hGrest0_Gcum hwc
          simp only [cand_rest, if_neg hnot] at hS
          refine le_trans (hsub_hyb w hwc S hS) (Finset.union_subset_union_right ?_)
          exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _)
      hcand_rest_abs := fun w hw S hS => by
        rcases Finset.mem_union.mp hw with hw0 | hwc
        · simp only [cand_rest, if_pos hw0] at hS
          rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
          exact ((t0.hrest_valid w hw0).2 i).2.2.2.toMultiPathAbsorber
        · have hnot : w ∉ t0.G_rest0 := Finset.disjoint_right.mp hGrest0_Gcum hwc
          simp only [cand_rest, if_neg hnot] at hS
          exact habs_hyb w hwc S hS
      hcand_rest_proj_card := fun w hw S hS => by
        rcases Finset.mem_union.mp hw with hw0 | hwc
        · simp only [cand_rest, if_pos hw0] at hS
          rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
          exact le_trans (Finset.card_le_card Finset.inter_subset_left) ((t0.hrest_valid w hw0).2 i).2.2.1
        · have hnot : w ∉ t0.G_rest0 := Finset.disjoint_right.mp hGrest0_Gcum hwc
          simp only [cand_rest, if_neg hnot] at hS
          exact hproj_card_hyb w hwc S hS
      hcand_rest_proj_disj := fun w hw S₁ hS₁ S₂ hS₂ hne => by
        rcases Finset.mem_union.mp hw with hw0 | hwc
        · simp only [cand_rest, if_pos hw0] at hS₁ hS₂
          rcases Finset.mem_image.mp hS₁ with ⟨i₁, _, rfl⟩
          rcases Finset.mem_image.mp hS₂ with ⟨i₂, _, rfl⟩
          have hine : i₁ ≠ i₂ := fun h => hne (congrArg (t0.𝒜_rest w) h)
          exact ((t0.hrest_valid w hw0).1 hine).mono Finset.inter_subset_left Finset.inter_subset_left
        · have hnot : w ∉ t0.G_rest0 := Finset.disjoint_right.mp hGrest0_Gcum hwc
          simp only [cand_rest, if_neg hnot] at hS₁ hS₂
          exact hproj_disj_hyb w hwc S₁ hS₁ S₂ hS₂ hne
      hcand_rest_mid_disj := fun w₁ hw₁ w₂ hw₂ hne S₁ hS₁ S₂ hS₂ => by
        rcases Finset.mem_union.mp hw₁ with h10 | h1c
        · simp only [cand_rest, if_pos h10] at hS₁
          rcases Finset.mem_image.mp hS₁ with ⟨i₁, _, rfl⟩
          have hemp : t0.𝒜_rest w₁ i₁ ∩ Finset.univ.biUnion s1.V_mid = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp
              (hdisj_rest_midAll.mono_left ((t0.hrest_valid w₁ h10).2 i₁).1)
          rw [hemp]; exact Finset.disjoint_empty_left _
        · rcases Finset.mem_union.mp hw₂ with h20 | h2c
          · simp only [cand_rest, if_pos h20] at hS₂
            rcases Finset.mem_image.mp hS₂ with ⟨i₂, _, rfl⟩
            have hemp : t0.𝒜_rest w₂ i₂ ∩ Finset.univ.biUnion s1.V_mid = ∅ :=
              Finset.disjoint_iff_inter_eq_empty.mp
                (hdisj_rest_midAll.mono_left ((t0.hrest_valid w₂ h20).2 i₂).1)
            rw [hemp]; exact Finset.disjoint_empty_right _
          · have h1not : w₁ ∉ t0.G_rest0 := Finset.disjoint_right.mp hGrest0_Gcum h1c
            have h2not : w₂ ∉ t0.G_rest0 := Finset.disjoint_right.mp hGrest0_Gcum h2c
            simp only [cand_rest, if_neg h1not] at hS₁
            simp only [cand_rest, if_neg h2not] at hS₂
            exact hmid_disj_hyb w₁ h1c w₂ h2c hne S₁ hS₁ S₂ hS₂
      hcand_rest_load := fun z hz => by
        have hsub : G_rest.filter (fun w => ∃ S ∈ cand_rest w, z ∈ S ∩ s1.V_rest) ⊆
            t0.G_rest0.filter (fun w => ∃ i : Fin (psM n), z ∈ t0.𝒜_rest w i) ∪
            G_cum.filter (fun w => ∃ S ∈ cand_hyb w, z ∈ S ∩ s1.V_rest) := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwG, S, hS, hzS⟩
          rcases Finset.mem_union.mp hwG with hw0 | hwc
          · simp only [cand_rest, if_pos hw0] at hS
            rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
            exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hw0, i, (Finset.mem_inter.mp hzS).1⟩)
          · have hnot : w ∉ t0.G_rest0 := Finset.disjoint_right.mp hGrest0_Gcum hwc
            simp only [cand_rest, if_neg hnot] at hS
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwc, S, hS, hzS⟩)
        exact le_trans (le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _))
          (Nat.add_le_add (t0.hrest_load z hz) (hload_hyb z hz))
      hBk_card := hBk_card
      hS1 := fun Y hY => t0.hrest_hered Y (le_trans hY hBk_sub_B0)
      G_bad := G_bad
      B_bad1 := B_bad1
      hbad_disj := Finset.disjoint_union_left.mpr ⟨hGbad0_Bbad1, hGbad1_disj⟩
      hbad_union := by
        dsimp only [G_bad]
        rw [Finset.union_assoc, hGbad1_union, t0.hbad_union]
      cand_bad := cand_bad
      hcand_bad_card := fun w hw => by
        rcases Finset.mem_union.mp hw with hw0 | hw1
        · simp only [cand_bad, if_pos hw0]
          rw [Finset.card_image_of_injective _ (h𝒜_bad_inj w hw0), Finset.card_univ, Fintype.card_fin]
        · have hnot : w ∉ t0.G_bad0 := Finset.disjoint_right.mp hGbad0_Gbad1 hw1
          simp only [cand_bad, if_neg hnot]
          exact hcard_bad1 w hw1
      hcand_bad_sub := fun w hw S hS => by
        rcases Finset.mem_union.mp hw with hw0 | hw1
        · simp only [cand_bad, if_pos hw0] at hS
          rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
          exact le_trans ((t0.hbad_valid w hw0).2 i).1 Finset.subset_union_left
        · have hnot : w ∉ t0.G_bad0 := Finset.disjoint_right.mp hGbad0_Gbad1 hw1
          simp only [cand_bad, if_neg hnot] at hS
          exact hsub_bad1 w hw1 S hS
      hcand_bad_abs := fun w hw S hS => by
        rcases Finset.mem_union.mp hw with hw0 | hw1
        · simp only [cand_bad, if_pos hw0] at hS
          rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
          exact ((t0.hbad_valid w hw0).2 i).2.2.2.toMultiPathAbsorber
        · have hnot : w ∉ t0.G_bad0 := Finset.disjoint_right.mp hGbad0_Gbad1 hw1
          simp only [cand_bad, if_neg hnot] at hS
          exact habs_bad1 w hw1 S hS
      hcand_bad_proj_card := fun w hw S hS => by
        rcases Finset.mem_union.mp hw with hw0 | hw1
        · simp only [cand_bad, if_pos hw0] at hS
          rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
          exact le_trans (Finset.card_le_card Finset.inter_subset_left) ((t0.hbad_valid w hw0).2 i).2.2.1
        · have hnot : w ∉ t0.G_bad0 := Finset.disjoint_right.mp hGbad0_Gbad1 hw1
          simp only [cand_bad, if_neg hnot] at hS
          exact hproj_card_bad1 w hw1 S hS
      hcand_bad_proj_disj := fun w hw S₁ hS₁ S₂ hS₂ hne => by
        rcases Finset.mem_union.mp hw with hw0 | hw1
        · simp only [cand_bad, if_pos hw0] at hS₁ hS₂
          rcases Finset.mem_image.mp hS₁ with ⟨i₁, _, rfl⟩
          rcases Finset.mem_image.mp hS₂ with ⟨i₂, _, rfl⟩
          have hine : i₁ ≠ i₂ := fun h => hne (congrArg (t0.𝒜_bad w) h)
          exact ((t0.hbad_valid w hw0).1 hine).mono Finset.inter_subset_left Finset.inter_subset_left
        · have hnot : w ∉ t0.G_bad0 := Finset.disjoint_right.mp hGbad0_Gbad1 hw1
          simp only [cand_bad, if_neg hnot] at hS₁ hS₂
          exact hproj_disj_bad1 w hw1 S₁ hS₁ S₂ hS₂ hne
      hcand_bad_mid_disj := fun w₁ hw₁ w₂ hw₂ hne S₁ hS₁ S₂ hS₂ => by
        rcases Finset.mem_union.mp hw₁ with h10 | h11
        · simp only [cand_bad, if_pos h10] at hS₁
          rcases Finset.mem_image.mp hS₁ with ⟨i₁, _, rfl⟩
          have hemp : t0.𝒜_bad w₁ i₁ ∩ s1.V_bad_mid = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp
              (s1.hdisj_bad_badMid.mono_left ((t0.hbad_valid w₁ h10).2 i₁).1)
          rw [hemp]; exact Finset.disjoint_empty_left _
        · rcases Finset.mem_union.mp hw₂ with h20 | h21
          · simp only [cand_bad, if_pos h20] at hS₂
            rcases Finset.mem_image.mp hS₂ with ⟨i₂, _, rfl⟩
            have hemp : t0.𝒜_bad w₂ i₂ ∩ s1.V_bad_mid = ∅ :=
              Finset.disjoint_iff_inter_eq_empty.mp
                (s1.hdisj_bad_badMid.mono_left ((t0.hbad_valid w₂ h20).2 i₂).1)
            rw [hemp]; exact Finset.disjoint_empty_right _
          · have h1not : w₁ ∉ t0.G_bad0 := Finset.disjoint_right.mp hGbad0_Gbad1 h11
            have h2not : w₂ ∉ t0.G_bad0 := Finset.disjoint_right.mp hGbad0_Gbad1 h21
            simp only [cand_bad, if_neg h1not] at hS₁
            simp only [cand_bad, if_neg h2not] at hS₂
            exact hmid_disj_bad1 w₁ h11 w₂ h21 hne S₁ hS₁ S₂ hS₂
      hcand_bad_load := fun z hz => by
        have hsub : G_bad.filter (fun w => ∃ S ∈ cand_bad w, z ∈ S ∩ s1.V_bad) ⊆
            t0.G_bad0.filter (fun w => ∃ i : Fin (psM n), z ∈ t0.𝒜_bad w i) ∪
            G_bad1.filter (fun w => ∃ S ∈ cand_bad1 w, z ∈ S ∩ s1.V_bad) := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwG, S, hS, hzS⟩
          rcases Finset.mem_union.mp hwG with hw0 | hw1
          · simp only [cand_bad, if_pos hw0] at hS
            rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
            exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hw0, i, (Finset.mem_inter.mp hzS).1⟩)
          · have hnot : w ∉ t0.G_bad0 := Finset.disjoint_right.mp hGbad0_Gbad1 hw1
            simp only [cand_bad, if_neg hnot] at hS
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw1, S, hS, hzS⟩)
        exact le_trans (le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _))
          (Nat.add_le_add (t0.hbad_load z hz) (hload_bad1 z hz))
      hBbad1_card := hBbad1_card }

end FiltrationAndDeterministic

/-! ## 3. Stage 3 Event, `ThreeStageSamplingHyp`, and Main End-to-End Theorems -/

section Stage3AndMainTheorems

/-- Stage 3 random slices: `m_lay` pairwise disjoint reservoir layers inside `V_rest` and the
bad-routing slice `V_bad_route ⊆ V_bad`. -/
structure Stage3Slices {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V)
    (s1 : Stage1Partition (V_H := {x : V // x ∉ ({u, v} : Finset V)}) (psK (Fintype.card V))) where
  R_layer : Fin (psMlay (Fintype.card V)) → Finset {x : V // x ∉ ({u, v} : Finset V)}
  hR_disj : Pairwise (fun i j => Disjoint (R_layer i) (R_layer j))
  hR_sub : ∀ i : Fin (psMlay (Fintype.card V)), R_layer i ⊆ s1.V_rest
  V_bad_route : Finset {x : V // x ∉ ({u, v} : Finset V)}
  hbad_sub : V_bad_route ⊆ s1.V_bad

/-- Stage 3 probabilistic concentration event `E₃` (Lemma 5.4, properties S2–S9):
toughness/expansion of `V_bad_route` and `R_layer`, endpoint degrees into a final layer,
reservoir size bound `|R| ≤ 2 ρ n`, raw eq. (8) Binomial bounds on `R_fin` and `Z_bad`, and
Stage-3 load/survival bounds S6–S9 on `d2.cand_rest` and `d2.cand_bad`. -/
structure Stage3Event (η₁ : ℝ) {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V)
    (s1 : Stage1Partition (V_H := {x : V // x ∉ ({u, v} : Finset V)}) (psK (Fintype.card V)))
    (d2 : Stage2DetOutput η₁ (Fintype.card V) (deleteVerts G {u, v}) s1)
    (s3 : Stage3Slices G u v s1) : Prop where
  hS2_tough :
    IsTough ((deleteVerts G {u, v}).induce (s3.V_bad_route : Set _)) (psTroute η₁ (Fintype.card V))
  hS2_expand : ∀ I : Finset {x : V // x ∉ ({u, v} : Finset V)},
    IsIndepSet (deleteVerts G {u, v}) I →
    (1 / 2 : ℝ) * psP (Fintype.card V) * psT (Fintype.card V) * (I.card : ℝ) ≤
      ((extNeighbors (deleteVerts G {u, v}) I ∩ s3.V_bad_route).card : ℝ)
  hS3_tough : ∀ i : Fin (psMlay (Fintype.card V)),
    IsTough ((deleteVerts G {u, v}).induce (s3.R_layer i : Set _)) 1
  hS3_expand : ∀ i : Fin (psMlay (Fintype.card V)),
    ∀ I : Finset {x : V // x ∉ ({u, v} : Finset V)},
      IsIndepSet (deleteVerts G {u, v}) I →
      2 * I.card ≤ (extNeighbors (deleteVerts G {u, v}) I ∩ s3.R_layer i).card
  hS4_uv : ∃ iLast : Fin (psMlay (Fintype.card V)),
    4 ≤ (extNeighbors G {u} ∩ (s3.R_layer iLast).map ⟨Subtype.val, Subtype.val_injective⟩).card ∧
    4 ≤ (extNeighbors G {v} ∩ (s3.R_layer iLast).map ⟨Subtype.val, Subtype.val_injective⟩).card
  hS4_R_card :
    ((Finset.univ.biUnion s3.R_layer).card : ℝ) ≤
      2 * psRho (Fintype.card V) * (Fintype.card V : ℝ)
  hS5_qk_raw :
    (((Finset.univ.biUnion s3.R_layer) ∩ d2.B_k).card : ℝ) ≤
      2 * psQr (Fintype.card V) * (d2.B_k.card : ℝ) + 10 * psEll (Fintype.card V)
  hS5_zbad_raw :
    ((s3.V_bad_route ∩ d2.B_bad1).card : ℝ) ≤
      2 * psQs (Fintype.card V) * (d2.B_bad1.card : ℝ) + 10 * psEll (Fintype.card V)
  hS6 : ∀ z ∈ s1.V_rest \ Finset.univ.biUnion s3.R_layer,
    ((((Finset.univ.biUnion s3.R_layer) ∩ d2.G_rest).filter
        (fun w => ∃ S ∈ d2.cand_rest w, z ∈ S ∩ s1.V_rest)).card : ℝ) ≤
      142 * (psK (Fintype.card V) : ℝ) * psEll (Fintype.card V)
  hS7 : ∀ w ∈ (Finset.univ.biUnion s3.R_layer) ∩ d2.G_rest,
    (psM (Fintype.card V) : ℝ) / 4 ≤
      (((d2.cand_rest w).filter
        (fun S => S ∩ s1.V_rest ⊆ s1.V_rest \ Finset.univ.biUnion s3.R_layer)).card : ℝ)
  hS8 : ∀ z ∈ s1.V_bad \ s3.V_bad_route,
    (((s3.V_bad_route \ (s3.V_bad_route ∩ d2.B_bad1)).filter
        (fun w => ∃ S ∈ d2.cand_bad w, z ∈ S ∩ s1.V_bad)).card : ℝ) ≤
      16 * (psM (Fintype.card V) : ℝ) / (1000 * (sDoubleStar (Fintype.card V) : ℝ)) +
        21 * psEll (Fintype.card V)
  hS9 : ∀ w ∈ s3.V_bad_route \ (s3.V_bad_route ∩ d2.B_bad1),
    (psM (Fintype.card V) : ℝ) / 4 ≤
      (((d2.cand_bad w).filter
        (fun S => S ∩ s1.V_bad ⊆ s1.V_bad \ s3.V_bad_route)).card : ℝ)

/-- **Three-Stage Probabilistic Sampling Interface (Lemma 5.4):**
Captures the pure probabilistic existence of coupled Stage 1 / Stage 2 / Stage 3 slices
(`E₁`, `E_mid`, `E₃`) relative to any deterministic `ℱ₁`-measurable Tier-0 builder `f_tier0` and
`ℱ₂`-measurable Stage-2 builder `f_stage2det`. -/
def ThreeStageSamplingHyp (η₁ : ℝ) (n_samp : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (u v : V),
    n_samp ≤ Fintype.card V →
    u ≠ v →
    deleteVerts G {u, v} ≠ ⊤ →
    IsTough (deleteVerts G {u, v}) (psT (Fintype.card V)) →
    2 * psT (Fintype.card V) + 1 ≤ ((extNeighbors G {u} \ {v}).card : ℝ) →
    2 * psT (Fintype.card V) + 1 ≤ ((extNeighbors G {v} \ {u}).card : ℝ) →
    ∀ (f_tier0 : ∀ s1 : Stage1Partition (V_H := {x : V // x ∉ ({u, v} : Finset V)}) (psK (Fintype.card V)),
        E1Event η₁ (Fintype.card V) (deleteVerts G {u, v}) s1 →
        Tier0Output η₁ (Fintype.card V) (deleteVerts G {u, v}) s1),
      ∀ (f_stage2det : ∀ (s1 : Stage1Partition (V_H := {x : V // x ∉ ({u, v} : Finset V)}) (psK (Fintype.card V)))
          (hE1 : E1Event η₁ (Fintype.card V) (deleteVerts G {u, v}) s1)
          (s2 : Stage2Slices s1),
          EmidEvent η₁ (Fintype.card V) (deleteVerts G {u, v}) s1 (f_tier0 s1 hE1) s2 →
          Stage2DetOutput η₁ (Fintype.card V) (deleteVerts G {u, v}) s1),
        ∃ (s1 : Stage1Partition (V_H := {x : V // x ∉ ({u, v} : Finset V)}) (psK (Fintype.card V)))
          (hE1 : E1Event η₁ (Fintype.card V) (deleteVerts G {u, v}) s1)
          (s2 : Stage2Slices s1)
          (hEmid : EmidEvent η₁ (Fintype.card V) (deleteVerts G {u, v}) s1 (f_tier0 s1 hE1) s2)
          (s3 : Stage3Slices G u v s1),
          Stage3Event η₁ G u v s1 (f_stage2det s1 hE1 s2 hEmid) s3

/-- Converts a `Stage3Event` together with `ParamScheduleValid` into a complete
`SamplingWitness G u v` via `SamplingWitness.ofPaperMargins`. -/
noncomputable def samplingWitness_of_stage3_event
    {η₁ : ℝ} {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V}
    (hP : ParamScheduleValid η₁ (Fintype.card V))
    (huv : u ≠ v)
    (s1 : Stage1Partition (V_H := {x : V // x ∉ ({u, v} : Finset V)}) (psK (Fintype.card V)))
    (d2 : Stage2DetOutput η₁ (Fintype.card V) (deleteVerts G {u, v}) s1)
    (s3 : Stage3Slices G u v s1)
    (hS3 : Stage3Event η₁ G u v s1 d2 s3) :
    SamplingWitness G u v := by
  let n : ℕ := Fintype.card V
  let V_H := {x : V // x ∉ ({u, v} : Finset V)}
  let R_all : Finset V_H := Finset.univ.biUnion s3.R_layer
  let V_good : Finset V_H := s1.V_rest \ R_all
  let V_mid_all : Finset V_H := Finset.univ.biUnion s1.V_mid
  let V_bad_abs : Finset V_H := s1.V_bad \ s3.V_bad_route
  let R_good : Finset V_H := R_all ∩ d2.G_rest
  let R_fin : Finset V_H := R_all ∩ d2.B_k
  let Z_bad : Finset V_H := s3.V_bad_route ∩ d2.B_bad1
  have hR_sub_rest : R_all ⊆ s1.V_rest :=
    Finset.biUnion_subset.mpr fun i _ => s3.hR_sub i
  have hVgood_union : V_good ∪ R_all = s1.V_rest := Finset.sdiff_union_of_subset hR_sub_rest
  have hVbad_union : V_bad_abs ∪ s3.V_bad_route = s1.V_bad :=
    Finset.sdiff_union_of_subset s3.hbad_sub
  have hR_union : R_good ∪ R_fin = R_all := by
    dsimp only [R_good, R_fin]
    rw [← Finset.inter_union_distrib_left, d2.hrest_union]
    exact Finset.inter_eq_left.mpr hR_sub_rest
  have hR_part_disj : Disjoint R_good R_fin :=
    d2.hrest_disj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hUbad_sub_Gbad : s3.V_bad_route \ Z_bad ⊆ d2.G_bad := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwR, hwZ⟩
    have hw_bad : w ∈ d2.G_bad ∪ d2.B_bad1 := d2.hbad_union.symm ▸ s3.hbad_sub hwR
    rcases Finset.mem_union.mp hw_bad with hwG | hwB
    · exact hwG
    · exact (hwZ (Finset.mem_inter.mpr ⟨hwR, hwB⟩)).elim
  have hdisj_rest_mid : Disjoint (V_good ∪ R_all) V_mid_all := by
    rw [hVgood_union, Finset.disjoint_biUnion_right]
    intro j _
    exact s1.hdisj_rest_mid j
  have hdisj_rest_bad : Disjoint (V_good ∪ R_all) (V_bad_abs ∪ s3.V_bad_route) := by
    rw [hVgood_union, hVbad_union]
    exact s1.hdisj_rest_bad
  have hdisj_rest_badMid : Disjoint (V_good ∪ R_all) s1.V_bad_mid := by
    rw [hVgood_union]
    exact s1.hdisj_rest_badMid
  have hdisj_mid_bad : Disjoint V_mid_all (V_bad_abs ∪ s3.V_bad_route) := by
    rw [hVbad_union, Finset.disjoint_biUnion_left]
    intro j _
    exact (s1.hdisj_bad_mid j).symm
  have hdisj_mid_badMid : Disjoint V_mid_all s1.V_bad_mid := by
    rw [Finset.disjoint_biUnion_left]
    intro j _
    exact s1.hdisj_mid_badMid j
  have hdisj_bad_badMid : Disjoint (V_bad_abs ∪ s3.V_bad_route) s1.V_bad_mid := by
    rw [hVbad_union]
    exact s1.hdisj_bad_badMid
  have hh_bad_le : (psHbad η₁ n : ℝ) * psKhered n ≤ (1 / 2 : ℝ) * psP n * psT n := by
    have hfl : (psHbad η₁ n : ℝ) ≤ psP n * psT n / (2 * psKhered n) :=
      Nat.floor_le (div_nonneg (mul_nonneg (le_of_lt hP.hP_pos) (le_of_lt hP.hT_pos))
        (by linarith [hP.hK_pos]))
    have hmul := mul_le_mul_of_nonneg_right hfl (le_of_lt hP.hK_pos)
    have hK_ne : psKhered n ≠ 0 := ne_of_gt hP.hK_pos
    have heq : psP n * psT n / (2 * psKhered n) * psKhered n = (1 / 2 : ℝ) * psP n * psT n := by
      field_simp [hK_ne]
    exact heq ▸ hmul
  have hcard_VH : Fintype.card V_H = n - 2 := by
    dsimp only [V_H, n]
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair huv]
  have hS4_V0_ge : 2 ≤ (Finset.univ \ R_all).card := by
    have hcard_sdiff : (Finset.univ \ R_all).card = Fintype.card V_H - R_all.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hR_le_half : (R_all.card : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
      have h1 := hS3.hS4_R_card
      have h2 := mul_le_mul_of_nonneg_right hP.h2rho_le_half (Nat.cast_nonneg n)
      linarith
    have hR_le_VH : R_all.card ≤ Fintype.card V_H := Finset.card_le_univ R_all
    have hn8 : 8 ≤ n := hP.hn8
    have hR_le_sub : R_all.card + 2 ≤ Fintype.card V_H := by
      rw [hcard_VH]
      have hnR : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
      have hR_bound : ((R_all.card + 4 : ℕ) : ℝ) ≤ (n : ℝ) := by
        push_cast
        linarith
      have hR_nat : R_all.card + 4 ≤ n := by exact_mod_cast hR_bound
      omega
    omega
  have hS4_V0_le : (Finset.univ \ R_all).card ≤ 2 ^ (psMlay n - 1) := by
    have hle1 : (Finset.univ \ R_all).card ≤ n := by
      calc (Finset.univ \ R_all).card ≤ Fintype.card V_H := Finset.card_le_univ _
        _ ≤ n := by omega
    have hle2 : n ≤ 2 ^ Nat.ceil (Real.logb 2 (n : ℝ)) :=
      card_le_two_pow_ceil_logb2 (by have := hP.hn8; dsimp only [n]; omega)
    have hmlay_sub : psMlay n - 1 = Nat.ceil (Real.logb 2 (n : ℝ)) := by
      unfold psMlay
      exact Nat.add_sub_cancel _ 1
    rw [hmlay_sub]
    exact le_trans hle1 hle2
  -- Derive `R_fin` and `Z_bad` bounds from raw S5 + Stage 2 deterministic envelopes
  set Q_k : ℝ := 2 * Real.exp 1 * psQr n * psMstar η₁ n * (n : ℝ) / (psT n) ^ 3 + 10 * psEll n
  have hRfin_le_Qk : (R_fin.card : ℝ) ≤ Q_k := by
    have hraw := hS3.hS5_qk_raw
    have hBk := d2.hBk_card
    have hmul : 2 * psQr n * (d2.B_k.card : ℝ) ≤
        2 * psQr n * (Real.exp 1 * psMstar η₁ n * (n : ℝ) / (psT n) ^ 3) :=
      mul_le_mul_of_nonneg_left hBk (by linarith [hP.hQr_pos])
    have heq : 2 * psQr n * (Real.exp 1 * psMstar η₁ n * (n : ℝ) / (psT n) ^ 3) =
        2 * Real.exp 1 * psQr n * psMstar η₁ n * (n : ℝ) / (psT n) ^ 3 := by ring
    dsimp only [Q_k]
    linarith
  have hZbad_le_budget : (Z_bad.card : ℝ) ≤ (1 / 20) * (psHbad η₁ n : ℝ) * (psR0 η₁ n : ℝ) := by
    have hraw := hS3.hS5_zbad_raw
    have hBbad := d2.hBbad1_card
    have hmul : 2 * psQs n * (d2.B_bad1.card : ℝ) ≤
        2 * psQs n * ((2 * psC1 n * psM0 η₁ n + psC2 η₁ n + psC3 η₁ n) * (n : ℝ) /
          (psT n) ^ ((5 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hBbad (by linarith [hP.hQs_pos])
    have heq : 2 * psQs n * ((2 * psC1 n * psM0 η₁ n + psC2 η₁ n + psC3 η₁ n) * (n : ℝ) /
          (psT n) ^ ((5 : ℝ) / 2)) =
        2 * psQs n * (2 * psC1 n * psM0 η₁ n + psC2 η₁ n + psC3 η₁ n) * (n : ℝ) /
          (psT n) ^ ((5 : ℝ) / 2) := by ring
    linarith [hP.hEq10_budget_zbad]
  have hLink : 1 ≤ R_fin.card → 2000 * (R_fin.card : ℝ) ≤ psTroute η₁ n := fun _ => by
    have h2000 : 2000 * (R_fin.card : ℝ) ≤ 2000 * Q_k := by linarith
    exact le_trans h2000 hP.hEq9_link
  have hBudget : 1 ≤ R_fin.card →
      10 * (Z_bad.card + R_fin.card * psHbad η₁ n + 2 * R_fin.card) ≤ psHbad η₁ n * psR0 η₁ n := by
    intro _
    have hRfin_budget : (R_fin.card : ℝ) * ((psHbad η₁ n : ℝ) + 2) ≤
        (1 / 20) * (psHbad η₁ n : ℝ) * (psR0 η₁ n : ℝ) := by
      have hpos : (0 : ℝ) ≤ (psHbad η₁ n : ℝ) + 2 := by positivity
      exact le_trans (mul_le_mul_of_nonneg_right hRfin_le_Qk hpos) hP.hEq9_budget_qk
    have hR : ((10 * (Z_bad.card + R_fin.card * psHbad η₁ n + 2 * R_fin.card) : ℕ) : ℝ) ≤
        ((psHbad η₁ n * psR0 η₁ n : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hR
  exact SamplingWitness.ofPaperMargins
    (psMlay n) s3.R_layer (Classical.choose hS3.hS4_uv)
    V_good V_mid_all V_bad_abs s3.V_bad_route s1.V_bad_mid R_good R_fin Z_bad
    s3.hR_disj Finset.sdiff_disjoint Finset.sdiff_disjoint
    hdisj_rest_mid hdisj_rest_bad hdisj_rest_badMid
    hdisj_mid_bad hdisj_mid_badMid hdisj_bad_badMid
    hR_union hR_part_disj Finset.inter_subset_left
    (psKhered n) (psTroute η₁ n) ((1 / 2 : ℝ) * psP n * psT n) (psHbad η₁ n) (psR0 η₁ n)
    hP.hK_pos hP.hTroute_pos hP.hHbad_ge4 hP.hR0_ge4
    (Nat.floor_le (le_of_lt hP.hTroute_pos)) hh_bad_le
    (fun Y hY => d2.hS1 Y (le_trans hY Finset.inter_subset_right))
    hS3.hS2_tough hS3.hS2_expand hS3.hS3_tough hS3.hS3_expand
    (Classical.choose_spec hS3.hS4_uv).1 (Classical.choose_spec hS3.hS4_uv).2
    hS4_V0_ge hS4_V0_le
    (sDoubleStar n) (psK n) (psM n) (psEll n)
    hP.hsDD_ge1 (by dsimp only [n]; have := hP.hk_ge2; omega) (by linarith [hP.hEll_gt1]) hP.hm_paper
    d2.cand_rest
    (fun w hw S hS => by
      rw [hVgood_union]
      exact d2.hcand_rest_sub w (Finset.mem_inter.mp hw).2 S hS)
    (fun w hw S hS => d2.hcand_rest_abs w (Finset.mem_inter.mp hw).2 S hS)
    (fun w hw S hS => by
      rw [hVgood_union]
      exact d2.hcand_rest_proj_card w (Finset.mem_inter.mp hw).2 S hS)
    (fun w hw S₁ hS₁ S₂ hS₂ hne => by
      rw [hVgood_union]
      exact d2.hcand_rest_proj_disj w (Finset.mem_inter.mp hw).2 S₁ hS₁ S₂ hS₂ hne)
    (fun w₁ hw₁ w₂ hw₂ hne S₁ hS₁ S₂ hS₂ =>
      d2.hcand_rest_mid_disj w₁ (Finset.mem_inter.mp hw₁).2 w₂ (Finset.mem_inter.mp hw₂).2 hne S₁ hS₁ S₂ hS₂)
    (fun z hz => by
      rw [show V_good ∪ Finset.univ.biUnion s3.R_layer = s1.V_rest from hVgood_union]
      exact hS3.hS6 z hz)
    (fun w hw => by
      rw [show V_good ∪ Finset.univ.biUnion s3.R_layer = s1.V_rest from hVgood_union]
      exact hS3.hS7 w hw)
    (sDoubleStar n) (psK n) (psM n) (psEll n)
    hP.hsDD_ge1 hP.hk_ge2 (by linarith [hP.hEll_gt1]) hP.hm_paper
    d2.cand_bad
    (fun w hw S hS => by
      rw [hVbad_union]
      exact d2.hcand_bad_sub w (hUbad_sub_Gbad hw) S hS)
    (fun w hw S hS => d2.hcand_bad_abs w (hUbad_sub_Gbad hw) S hS)
    (fun w hw S hS => by
      rw [hVbad_union]
      exact d2.hcand_bad_proj_card w (hUbad_sub_Gbad hw) S hS)
    (fun w hw S₁ hS₁ S₂ hS₂ hne => by
      rw [hVbad_union]
      exact d2.hcand_bad_proj_disj w (hUbad_sub_Gbad hw) S₁ hS₁ S₂ hS₂ hne)
    (fun w₁ hw₁ w₂ hw₂ hne S₁ hS₁ S₂ hS₂ =>
      d2.hcand_bad_mid_disj w₁ (hUbad_sub_Gbad hw₁) w₂ (hUbad_sub_Gbad hw₂) hne S₁ hS₁ S₂ hS₂)
    (fun z hz => by
      rw [hVbad_union]
      exact hS3.hS8 z hz)
    (fun w hw => by
      rw [hVbad_union]
      exact hS3.hS9 w hw)
    hLink hBudget

/-- **Theorem 1.1 (End-to-End Composition):**
Given the four classical combinatorial hypotheses (`GallaiAPathHyp`, `MengerTwoDisjointHyp`,
`HaxellBoundedRankHyp`, `ThomasWollanLinkedHyp`), the vertex-cut clustering hypothesis (`MpxLddHyp`,
Lemma 4.1), and the three-stage probabilistic sampling interface `ThreeStageSamplingHyp η₁ n_samp`
(`η₁ ∈ (0, 1]`), there exists `n_main ≥ 3` such that every graph `G` on `n ≥ n_main` vertices with
toughness at least `1 + n^{2/9} (ln n)^{18}` is Hamilton-connected. -/
theorem theorem_1_1_of_probabilistic_sampling
    (hGallai : GallaiAPathHyp.{u})
    (hMenger : MengerTwoDisjointHyp.{u})
    (hHax : HaxellBoundedRankHyp.{u})
    (hTW : ThomasWollanLinkedHyp.{u})
    (hLdd : MpxLddHyp.{u})
    {η₁ : ℝ} (hη₁_pos : 0 < η₁) (hη₁_le : η₁ ≤ 1)
    {n_samp : ℕ} (hSamp : ThreeStageSamplingHyp.{u} η₁ n_samp) :
    ∃ n_main : ℕ, 3 ≤ n_main ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        n_main ≤ Fintype.card V →
        IsTough G (twoNinthsThreshold (Fintype.card V)) →
        IsHamiltonConnected G := by
  obtain ⟨n_param, hn_param8, hParam⟩ := exists_param_schedule_valid hη₁_pos hη₁_le
  refine ⟨max n_param n_samp, by omega, ?_⟩
  intro V _ _ G hcard hTough
  have hP : ParamScheduleValid η₁ (Fintype.card V) :=
    hParam (Fintype.card V) (le_trans (le_max_left _ _) hcard)
  have hsamp_card : n_samp ≤ Fintype.card V := le_trans (le_max_right _ _) hcard
  refine theorem_1_1_of_sampling_oracle hGallai hMenger hHax hTW
    (by omega : 3 ≤ max n_param n_samp) hcard hTough ?_
  intro u v huv hHnon hHtough hNu hNv
  have hthresh : twoNinthsThreshold (Fintype.card V) - 1 = psT (Fintype.card V) := by
    rw [twoNinthsThreshold_eq_one_add_psT]
    ring
  rw [hthresh] at hHtough hNu hNv
  have hcard_H : Fintype.card {x : V // x ∉ ({u, v} : Finset V)} ≤ Fintype.card V :=
    Fintype.card_subtype_le _
  let f_tier0 : ∀ s1 : Stage1Partition (V_H := {x : V // x ∉ ({u, v} : Finset V)}) (psK (Fintype.card V)),
      E1Event η₁ (Fintype.card V) (deleteVerts G {u, v}) s1 →
      Tier0Output η₁ (Fintype.card V) (deleteVerts G {u, v}) s1 :=
    fun s1 hE1 => build_tier0_output hP hcard_H s1 hE1
  let f_stage2det : ∀ (s1 : Stage1Partition (V_H := {x : V // x ∉ ({u, v} : Finset V)}) (psK (Fintype.card V)))
      (hE1 : E1Event η₁ (Fintype.card V) (deleteVerts G {u, v}) s1)
      (s2 : Stage2Slices s1),
      EmidEvent η₁ (Fintype.card V) (deleteVerts G {u, v}) s1 (f_tier0 s1 hE1) s2 →
      Stage2DetOutput η₁ (Fintype.card V) (deleteVerts G {u, v}) s1 :=
    fun s1 hE1 s2 hEmid => build_stage2_det_output hHax hLdd hP hcard_H s1 (f_tier0 s1 hE1) s2 hEmid
  obtain ⟨s1, hE1, s2, hEmid, s3, hS3⟩ :=
    hSamp G u v hsamp_card huv hHnon hHtough hNu hNv f_tier0 f_stage2det
  exact ⟨samplingWitness_of_stage3_event hP huv s1 (f_stage2det s1 hE1 s2 hEmid) s3 hS3⟩

/-- **Corollary 1.2 (End-to-End Varying-`j` Deletion Composition):**
Under the same hypotheses as `theorem_1_1_of_probabilistic_sampling`, there exists `n₀ ≥ 3` such
that for every `n`-vertex graph `G` with `n ≥ max(n₀, j + 3)` and toughness at least
`1 + n^{2/9} (ln n)^{18} + j / 2`, `G` is `j`-Hamilton-connected. -/
theorem corollary_1_2_of_probabilistic_sampling
    (hGallai : GallaiAPathHyp.{u})
    (hMenger : MengerTwoDisjointHyp.{u})
    (hHax : HaxellBoundedRankHyp.{u})
    (hTW : ThomasWollanLinkedHyp.{u})
    (hLdd : MpxLddHyp.{u})
    {η₁ : ℝ} (hη₁_pos : 0 < η₁) (hη₁_le : η₁ ≤ 1)
    {n_samp : ℕ} (hSamp : ThreeStageSamplingHyp.{u} η₁ n_samp) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (j : ℕ),
        n₀ ≤ Fintype.card V →
        j + 3 ≤ Fintype.card V →
        IsTough G (twoNinthsThreshold (Fintype.card V) + (j : ℝ) / 2) →
        IsJHamiltonConnected G j := by
  obtain ⟨n_main, hn_main3, hThm11⟩ :=
    theorem_1_1_of_probabilistic_sampling hGallai hMenger hHax hTW hLdd hη₁_pos hη₁_le hSamp
  obtain ⟨n₀, hn₀3, hn₀_thresh⟩ := exists_n0_for_corollary_1_2 n_main
  refine ⟨n₀, hn₀3, fun G j hcard hj3 hTough => ?_⟩
  exact corollary_1_2_of_theorem_1_1 hn_main3
    (fun {W} [Fintype W] H hWcard hWtough => by
      classical
      exact hThm11 H hWcard hWtough)
    hn₀3 hn₀_thresh hcard hj3 hTough

end Stage3AndMainTheorems

end SubSqrtToughness
