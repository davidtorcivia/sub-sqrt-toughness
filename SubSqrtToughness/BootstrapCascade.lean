import Mathlib.Data.Nat.Find
import SubSqrtToughness.Defs
import SubSqrtToughness.CoreDecomp
import SubSqrtToughness.ReflectionCore

/-!
# Two-Phase Bootstrap Cascade

Formalizes Lemma 3.2 (Two-phase bootstrap cascade) of the paper for `SubSqrtToughness`:

1. **Elementary helpers:** monotonicity of induced independence number (`indepNum_induce_mono`),
   maximum independent set inside a subset (`exists_max_indepSet_subset`), modular offset
   cancellation, geometric sum step, and pigeonhole over a `Fin`-indexed union.
2. **Complete-graph branch:** explicit cyclic triangle absorbers on `ℤ / N` when `H₁ = ⊤` and
   `2 * m + 1 ≤ |V|`.
3. **Single greedy round and maximal-family blockers:** deterministic list-fold greedy round with
   double-counting saturation bound `|F_end| ≤ β |X_{r-1}|`, maximal pairwise-disjoint absorber
   blockers via `Nat.findGreatest`, and the reusable static bad-vertex corollary of Lemma 3.1.
4. **Phase 1 (full-failure forwarding):** Claim 1 single-round recurrence
   `|X_r| ≤ 2 β |X_{r-1}| + Δ` via Lemma 3.1 and Theorem 2.7 (`exists_lifted_core_absorber`),
   unrolled over `r₁` rounds.
5. **Phase 2 (retirement) and Lemma 3.2 (`exists_bootstrap_cascade`):** `r₂` retirement rounds
   driving saturated overflow to `∅` when `r₂ > 0` and establishing (1)--(3).
-/

namespace SubSqrtToughness

open SimpleGraph Finset

/-! ## 1. Elementary Graph, Independence, and Counting Helpers -/

section Helpers

/-- Independence number is monotone with respect to induced subgraphs. -/
private lemma indepNum_induce_mono {V : Type*} [Finite V] (G : SimpleGraph V) {S T : Set V}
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

/-- Cancellation modulo `N` for offsets strictly below `N`. -/
private lemma mod_add_cancel_lt {N a d₁ d₂ : ℕ} (hd₁ : d₁ < N) (hd₂ : d₂ < N)
    (heq : (a + d₁) % N = (a + d₂) % N) : d₁ = d₂ := by
  have h1 := Nat.div_add_mod (a + d₁) N
  have h2 := Nat.div_add_mod (a + d₂) N
  set q₁ := (a + d₁) / N
  set q₂ := (a + d₂) / N
  have hq_le1 : q₁ ≤ q₂ := by
    by_contra hgt
    push Not at hgt
    have hmul : N * (q₂ + 1) ≤ N * q₁ := Nat.mul_le_mul_left N (by omega)
    nlinarith
  have hq_le2 : q₂ ≤ q₁ := by
    by_contra hgt
    push Not at hgt
    have hmul : N * (q₁ + 1) ≤ N * q₂ := Nat.mul_le_mul_left N (by omega)
    nlinarith
  have hq : q₁ = q₂ := le_antisymm hq_le1 hq_le2
  rw [hq, heq] at h1
  omega

/-- Geometric series one-step identity `1 + q * ∑_{i < k} q^i = ∑_{i < k + 1} q^i`. -/
private lemma geom_sum_step (q : ℝ) (k : ℕ) :
    1 + q * ∑ i ∈ Finset.range k, q ^ i = ∑ i ∈ Finset.range (k + 1), q ^ i := by
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  have hsum : ∑ i ∈ Finset.range k, q * q ^ i = ∑ i ∈ Finset.range k, q ^ (i + 1) :=
    Finset.sum_congr rfl fun i _ => (pow_succ' q i).symm
  rw [hsum]
  ring

/-- Pigeonhole over a `Fin k`-indexed covering of `Y` (`0 < k`). -/
private lemma pigeonhole_biUnion_fin {V : Type*} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    (Y : Finset V) (B_rd : Fin k → Finset V) (hsub : Y ⊆ Finset.univ.biUnion B_rd) :
    ∃ i : Fin k, Y.card ≤ k * (Y ∩ B_rd i).card := by
  have hcov : Y ⊆ Finset.univ.biUnion (fun i : Fin k => Y ∩ B_rd i) := by
    intro x hx
    rcases Finset.mem_biUnion.mp (hsub hx) with ⟨i, _, hxi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_inter.mpr ⟨hx, hxi⟩⟩
  have hsum : Y.card ≤ ∑ i : Fin k, (Y ∩ B_rd i).card :=
    le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  by_contra hno
  push Not at hno
  have hlt : ∑ i : Fin k, k * (Y ∩ B_rd i).card < ∑ _i : Fin k, Y.card :=
    Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun i _ => hno i)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
  have hmul : k * Y.card ≤ k * ∑ i : Fin k, (Y ∩ B_rd i).card := Nat.mul_le_mul_left k hsum
  omega

end Helpers

/-! ## 2. Complete-Graph Cyclic Triangle Absorbers -/

section CompleteBranch

/-- Complete-graph case of Lemma 3.2: cyclic adjacent pairs on `ℤ / N` give `m` pairwise disjoint
2-vertex triangle absorbers per root with uniform vertex load `2 * m`. -/
private lemma bootstrap_cascade_complete {V : Type*} [Fintype V] [DecidableEq V]
    (H₁ : SimpleGraph V) (m s_cap : ℕ)
    (hH₁ : H₁ = ⊤) (hs_ge2 : 2 ≤ s_cap) (hN_ge : 2 * m + 1 ≤ Fintype.card V) :
    ∃ 𝒜 : V → Fin m → Finset V,
      (∀ w : V,
        Pairwise (fun i j : Fin m => Disjoint (𝒜 w i) (𝒜 w j)) ∧
        ∀ j : Fin m, 2 ≤ (𝒜 w j).card ∧ (𝒜 w j).card ≤ s_cap ∧ Absorber H₁ w (𝒜 w j)) ∧
      (∀ z : V, (Finset.univ.filter (fun w : V => ∃ j : Fin m, z ∈ 𝒜 w j)).card ≤ 2 * m) := by
  set N : ℕ := Fintype.card V
  have hN_pos : 0 < N := by omega
  let e : V ≃ Fin N := Fintype.equivFin V
  let shift : V → ℕ → V := fun w d => e.symm ⟨((e w).val + d) % N, Nat.mod_lt _ hN_pos⟩
  have hshift_val : ∀ w d, (e (shift w d)).val = ((e w).val + d) % N := by
    intro w d
    simp [shift]
  have hshift_inj_d : ∀ w d₁ d₂, d₁ < N → d₂ < N → shift w d₁ = shift w d₂ → d₁ = d₂ := by
    intro w d₁ d₂ hd₁ hd₂ heq
    have hval : (e (shift w d₁)).val = (e (shift w d₂)).val := congrArg (fun u => (e u).val) heq
    rw [hshift_val, hshift_val] at hval
    exact mod_add_cancel_lt hd₁ hd₂ hval
  have hshift_zero : ∀ w, shift w 0 = w := by
    intro w
    apply e.injective
    apply Fin.ext
    rw [hshift_val, add_zero, Nat.mod_eq_of_lt (e w).isLt]
  let 𝒜 : V → Fin m → Finset V := fun w j => {shift w (2 * j.val + 1), shift w (2 * j.val + 2)}
  refine ⟨𝒜, ?_, ?_⟩
  · intro w
    constructor
    · intro i j hij
      rw [Finset.disjoint_left]
      intro z hzi hzj
      simp only [𝒜, Finset.mem_insert, Finset.mem_singleton] at hzi hzj
      have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases hzi with rfl | rfl <;> rcases hzj with heq | heq
      · have := hshift_inj_d w _ _ (by omega) (by omega) heq; omega
      · have := hshift_inj_d w _ _ (by omega) (by omega) heq; omega
      · have := hshift_inj_d w _ _ (by omega) (by omega) heq; omega
      · have := hshift_inj_d w _ _ (by omega) (by omega) heq; omega
    · intro j
      set x := shift w (2 * j.val + 1)
      set y := shift w (2 * j.val + 2)
      have hxy : x ≠ y := by
        intro heq
        have := hshift_inj_d w (2 * j.val + 1) (2 * j.val + 2) (by omega) (by omega) heq
        omega
      have hwx : w ≠ x := by
        intro heq
        have h0 : shift w 0 = shift w (2 * j.val + 1) := (hshift_zero w).trans heq
        have := hshift_inj_d w 0 (2 * j.val + 1) (by omega) (by omega) h0
        omega
      have hwy : w ≠ y := by
        intro heq
        have h0 : shift w 0 = shift w (2 * j.val + 2) := (hshift_zero w).trans heq
        have := hshift_inj_d w 0 (2 * j.val + 2) (by omega) (by omega) h0
        omega
      have hcard : (𝒜 w j).card = 2 := Finset.card_pair hxy
      refine ⟨by omega, by omega, ?_⟩
      subst hH₁
      exact Absorber.of_triangle hwx hwy hxy
  · intro z
    let pre : Fin (2 * m) → V := fun k =>
      e.symm ⟨((e z).val + (N - (k.val + 1))) % N, Nat.mod_lt _ hN_pos⟩
    have hsub : Finset.univ.filter (fun w : V => ∃ j : Fin m, z ∈ 𝒜 w j) ⊆
        Finset.univ.image pre := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨j, hzj⟩
      simp only [𝒜, Finset.mem_insert, Finset.mem_singleton] at hzj
      have hex_d : ∃ k : Fin (2 * m), z = shift w (k.val + 1) := by
        rcases hzj with h1 | h2
        · exact ⟨⟨2 * j.val, by omega⟩, h1⟩
        · exact ⟨⟨2 * j.val + 1, by omega⟩, h2⟩
      rcases hex_d with ⟨k, hzk⟩
      refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩
      apply e.injective
      apply Fin.ext
      have hzval : (e z).val = ((e w).val + (k.val + 1)) % N := by
        rw [hzk, hshift_val]
      have hepre : (e (pre k)).val = ((e z).val + (N - (k.val + 1))) % N := by
        simp [pre]
      rw [hepre, hzval, Nat.mod_add_mod]
      have hsum : (e w).val + (k.val + 1) + (N - (k.val + 1)) = (e w).val + N := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (e w).isLt]
    calc (Finset.univ.filter (fun w : V => ∃ j : Fin m, z ∈ 𝒜 w j)).card
        ≤ (Finset.univ.image pre).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (2 * m))).card := Finset.card_image_le
      _ = 2 * m := by simp

end CompleteBranch

/-! ## 3. Single Greedy Round and Maximal-Family Blockers -/

section GreedyRound

/-- Single deterministic greedy round processing a duplicate-free list `L` of active roots. -/
private lemma greedy_round_list {V : Type*} [Fintype V] [DecidableEq V]
    (H₁ : SimpleGraph V) (L_max m s_cap : ℕ) (hL_max : 1 ≤ L_max) :
    ∀ L : List V, L.Nodup →
      ∃ (G_r B_raw F_end : Finset V) (fam_r : V → Fin m → Finset V),
        Disjoint G_r B_raw ∧
        G_r ∪ B_raw = L.toFinset ∧
        (∀ w ∈ G_r, Pairwise (fun i j : Fin m => Disjoint (fam_r w i) (fam_r w j)) ∧
          ∀ j : Fin m,
            2 ≤ (fam_r w j).card ∧ (fam_r w j).card ≤ s_cap ∧ Absorber H₁ w (fam_r w j)) ∧
        (∀ z : V, (G_r.filter (fun w => ∃ j : Fin m, z ∈ fam_r w j)).card ≤ L_max) ∧
        (F_end = Finset.univ.filter
          (fun z : V =>
            (G_r.filter (fun w => ∃ j : Fin m, z ∈ fam_r w j)).card = L_max)) ∧
        (∀ w ∈ B_raw, ¬ ∃ g : Fin m → Finset V,
          Pairwise (fun i j : Fin m => Disjoint (g i) (g j)) ∧
          ∀ j : Fin m, Disjoint (g j) F_end ∧ (g j).card ≤ s_cap ∧ Absorber H₁ w (g j)) := by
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
    by_cases hex : ∃ g : Fin m → Finset V,
        Pairwise (fun i j : Fin m => Disjoint (g i) (g j)) ∧
        ∀ j : Fin m, Disjoint (g j) F₁ ∧ (g j).card ≤ s_cap ∧ Absorber H₁ w (g j)
    · rcases hex with ⟨g, hg_pw, hg_spec⟩
      let G₂ : Finset V := insert w G₁
      let fam₂ : V → Fin m → Finset V := fun u => if u = w then g else fam₁ u
      let F₂ : Finset V := Finset.univ.filter
        (fun z : V => (G₂.filter (fun u => ∃ j : Fin m, z ∈ fam₂ u j)).card = L_max)
      have hfilter_eq : ∀ z : V,
          G₂.filter (fun u => ∃ j : Fin m, z ∈ fam₂ u j) =
            if (∃ j : Fin m, z ∈ g j) then
              insert w (G₁.filter (fun u => ∃ j : Fin m, z ∈ fam₁ u j))
            else
              G₁.filter (fun u => ∃ j : Fin m, z ∈ fam₁ u j) := by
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
      have hload₂ : ∀ z : V,
          (G₂.filter (fun u => ∃ j : Fin m, z ∈ fam₂ u j)).card ≤ L_max := by
        intro z
        rw [hfilter_eq z]
        split_ifs with hzg
        · rcases hzg with ⟨j, hzj⟩
          have hz_not_F₁ : z ∉ F₁ := fun hF => Finset.disjoint_left.mp (hg_spec j).1 hzj hF
          have hne_Lmax : (G₁.filter (fun u => ∃ j : Fin m, z ∈ fam₁ u j)).card ≠ L_max := by
            intro heq
            exact hz_not_F₁ (hF₁_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, heq⟩)
          have hle := hload₁ z
          have hcard_ins := Finset.card_insert_le w (G₁.filter (fun u => ∃ j, z ∈ fam₁ u j))
          omega
        · exact hload₁ z
      have hF₁_sub_F₂ : F₁ ⊆ F₂ := by
        intro z hzF₁
        rw [hF₁_eq] at hzF₁
        have heq₁ : (G₁.filter (fun u => ∃ j : Fin m, z ∈ fam₁ u j)).card = L_max :=
          (Finset.mem_filter.mp hzF₁).2
        have hnotg : ¬ ∃ j : Fin m, z ∈ g j := by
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

/-- Single greedy round on an active set `X_prev` with double-counting saturation bound
`|F_end| ≤ ((m * s_cap) / L_max) * |X_prev|` (eq. (2) of Lemma 3.2). -/
private lemma greedy_round {V : Type*} [Fintype V] [DecidableEq V]
    (H₁ : SimpleGraph V) (X_prev : Finset V) (L_max m s_cap : ℕ) (hL_max : 1 ≤ L_max) :
    ∃ (G_r B_raw F_end : Finset V) (fam_r : V → Fin m → Finset V),
      Disjoint G_r B_raw ∧
      G_r ∪ B_raw = X_prev ∧
      (∀ w ∈ G_r, Pairwise (fun i j : Fin m => Disjoint (fam_r w i) (fam_r w j)) ∧
        ∀ j : Fin m,
          2 ≤ (fam_r w j).card ∧ (fam_r w j).card ≤ s_cap ∧ Absorber H₁ w (fam_r w j)) ∧
      (∀ z : V, (G_r.filter (fun w => ∃ j : Fin m, z ∈ fam_r w j)).card ≤ L_max) ∧
      (∀ w ∈ B_raw, ¬ ∃ g : Fin m → Finset V,
        Pairwise (fun i j : Fin m => Disjoint (g i) (g j)) ∧
        ∀ j : Fin m, Disjoint (g j) F_end ∧ (g j).card ≤ s_cap ∧ Absorber H₁ w (g j)) ∧
      (F_end.card : ℝ) ≤ ((m * s_cap : ℝ) / (L_max : ℝ)) * (X_prev.card : ℝ) := by
  classical
  obtain ⟨G_r, B_raw, F_end, fam_r, hGB_disj, hGB_union, hfam_r, hload_r, hF_eq, hBraw⟩ :=
    greedy_round_list H₁ L_max m s_cap hL_max X_prev.toList (Finset.nodup_toList X_prev)
  rw [Finset.toList_toFinset] at hGB_union
  have hF_sum : F_end.card * L_max ≤
      ∑ z : V, (G_r.filter (fun w => ∃ j : Fin m, z ∈ fam_r w j)).card := by
    calc F_end.card * L_max
        = ∑ _z ∈ F_end, L_max := by simp
      _ = ∑ z ∈ F_end, (G_r.filter (fun w => ∃ j : Fin m, z ∈ fam_r w j)).card := by
          refine Finset.sum_congr rfl fun z hz => ?_
          exact ((Finset.mem_filter.mp (hF_eq ▸ hz)).2).symm
      _ ≤ ∑ z : V, (G_r.filter (fun w => ∃ j : Fin m, z ∈ fam_r w j)).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hswap :
      (∑ z : V, (G_r.filter (fun w => ∃ j : Fin m, z ∈ fam_r w j)).card) =
      ∑ w ∈ G_r, (Finset.univ.biUnion (fam_r w)).card := by
    have h1 : ∀ z : V,
        (G_r.filter (fun w => ∃ j : Fin m, z ∈ fam_r w j)).card =
          ∑ w ∈ G_r, if (∃ j : Fin m, z ∈ fam_r w j) then 1 else 0 := fun z => by
      rw [Finset.card_filter]
    have h2 : ∀ w ∈ G_r,
        (Finset.univ.biUnion (fam_r w)).card =
          ∑ z : V, if (∃ j : Fin m, z ∈ fam_r w j) then 1 else 0 := fun w _ => by
      rw [← Finset.card_filter]
      congr 1
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw => (h2 w hw).symm
  have hsum_le :
      (∑ w ∈ G_r, (Finset.univ.biUnion (fam_r w)).card) ≤ X_prev.card * (m * s_cap) := by
    have hG_le : G_r.card ≤ X_prev.card := by
      rw [← hGB_union]; exact Finset.card_le_card Finset.subset_union_left
    calc ∑ w ∈ G_r, (Finset.univ.biUnion (fam_r w)).card
        ≤ ∑ w ∈ G_r, ∑ j : Fin m, (fam_r w j).card :=
          Finset.sum_le_sum fun w _ => Finset.card_biUnion_le
      _ ≤ ∑ w ∈ G_r, ∑ _j : Fin m, s_cap :=
          Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun j _ => ((hfam_r w hw).2 j).2.1
      _ = G_r.card * (m * s_cap) := by simp
      _ ≤ X_prev.card * (m * s_cap) := Nat.mul_le_mul_right _ hG_le
  have hnat_bound : F_end.card * L_max ≤ X_prev.card * (m * s_cap) := by omega
  have hreal_bound :
      (F_end.card : ℝ) ≤ ((m * s_cap : ℝ) / (L_max : ℝ)) * (X_prev.card : ℝ) := by
    have hLpos : (0 : ℝ) < (L_max : ℝ) := by exact_mod_cast (show 0 < L_max by omega)
    have hR : (F_end.card : ℝ) * (L_max : ℝ) ≤ (X_prev.card : ℝ) * ((m : ℝ) * (s_cap : ℝ)) := by
      exact_mod_cast hnat_bound
    rw [div_mul_eq_mul_div, le_div_iff₀ hLpos]
    linarith only [hR, mul_comm (X_prev.card : ℝ) ((m : ℝ) * (s_cap : ℝ))]
  exact ⟨G_r, B_raw, F_end, fam_r, hGB_disj, hGB_union, hfam_r, hload_r, hBraw, hreal_bound⟩

/-- If `w` has no `m` pairwise disjoint simple absorber supports avoiding `F_end` of size
at most `s_lim`, taking a maximum-cardinality disjoint family yields a blocker `F_w` of size at
most `m * s_lim` avoiding `w`. -/
private lemma exists_blocker_of_no_disjoint_absorbers {V : Type*} [DecidableEq V]
    (H₁ : SimpleGraph V) (m s_lim : ℕ) (F_end : Finset V) (w : V)
    (hno : ¬ ∃ g : Fin m → Finset V,
      Pairwise (fun i j : Fin m => Disjoint (g i) (g j)) ∧
      ∀ j : Fin m, Disjoint (g j) F_end ∧ (g j).card ≤ s_lim ∧ Absorber H₁ w (g j)) :
    ∃ F_w : Finset V, w ∉ F_w ∧ F_w.card ≤ m * s_lim ∧
      ∀ A : Finset V, Disjoint A F_end → Disjoint A F_w → A.card ≤ s_lim → ¬ Absorber H₁ w A := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ g : Fin k → Finset V,
      Pairwise (fun i j : Fin k => Disjoint (g i) (g j)) ∧
      ∀ j : Fin k, Disjoint (g j) F_end ∧ (g j).card ≤ s_lim ∧ Absorber H₁ w (g j)
  have hP0 : P 0 := ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  let k' : ℕ := Nat.findGreatest P m
  have hk'_le : k' ≤ m := Nat.findGreatest_le m
  have hPk' : P k' := Nat.findGreatest_spec (Nat.zero_le m) hP0
  have hk'_lt : k' < m := by
    rcases eq_or_lt_of_le hk'_le with hEq | hlt
    · exact (hno (hEq ▸ hPk')).elim
    · exact hlt
  have hnot_succ : ¬ P (k' + 1) := fun h => by
    have hle := Nat.le_findGreatest (by omega : k' + 1 ≤ m) h
    omega
  rcases hPk' with ⟨g, hg_pw, hg_spec⟩
  let F_w : Finset V := Finset.univ.biUnion g
  have hw_not_Fw : w ∉ F_w := by
    intro hw
    rcases Finset.mem_biUnion.mp hw with ⟨j, _, hwj⟩
    exact (hg_spec j).2.2.1 hwj
  have hFw_card : F_w.card ≤ m * s_lim := by
    calc F_w.card ≤ ∑ j : Fin k', (g j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin k', s_lim := Finset.sum_le_sum fun j _ => (hg_spec j).2.1
      _ = k' * s_lim := by simp
      _ ≤ m * s_lim := Nat.mul_le_mul_right s_lim (by omega)
  refine ⟨F_w, hw_not_Fw, hFw_card, fun A hA_Fend hA_Fw hA_card hA_abs => ?_⟩
  apply hnot_succ
  have hA_disj_g : ∀ j : Fin k', Disjoint A (g j) := fun j =>
    hA_Fw.mono_right (Finset.subset_biUnion_of_mem g (Finset.mem_univ j))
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
      | cast b' => simpa using hg_pw (fun h => hab (congrArg Fin.castSucc h))
  · intro a
    induction a using Fin.lastCases with
    | last => simpa using And.intro hA_Fend (And.intro hA_card hA_abs)
    | cast a' => simpa using hg_spec a'

/-- Reusable Lemma 3.1 consequence for any subset `S` of unsaturated greedy-round failures:
`|S| ≤ 6 * (m * s_*') * α(H₁[S])`. -/
private lemma card_le_six_mul_g_alpha_of_round_failures {V : Type*} [Fintype V] [DecidableEq V]
    (H₁ : SimpleGraph V) (n m : ℕ) (S F_end : Finset V)
    (hn : 5 ≤ n) (hm : 1 ≤ m) (hcard_le : Fintype.card V ≤ n)
    (hdisj : Disjoint S F_end)
    (hfail : ∀ w ∈ S, ¬ ∃ g : Fin m → Finset V,
      Pairwise (fun i j : Fin m => Disjoint (g i) (g j)) ∧
      ∀ j : Fin m, Disjoint (g j) F_end ∧ (g j).card ≤ sDoubleStar n ∧ Absorber H₁ w (g j)) :
    S.card ≤ 6 * (m * sStarPrime n) * indepNum (H₁.induce (S : Set V)) := by
  have hss_lt : sStarPrime n < sDoubleStar n := sStarPrime_lt_sDoubleStar hn
  have hg_ge : sStarPrime n ≤ m * sStarPrime n := Nat.le_mul_of_pos_left _ (by omega)
  refine card_le_six_mul_alpha_of_no_small_absorber n (m * sStarPrime n) H₁ S hn hg_ge hcard_le ?_
  intro w hwS
  have hno_small : ¬ ∃ g : Fin m → Finset V,
      Pairwise (fun i j : Fin m => Disjoint (g i) (g j)) ∧
      ∀ j : Fin m, Disjoint (g j) F_end ∧ (g j).card ≤ sStarPrime n ∧ Absorber H₁ w (g j) := by
    rintro ⟨g, hg_pw, hg_spec⟩
    exact hfail w hwS ⟨g, hg_pw, fun j =>
      ⟨(hg_spec j).1, le_trans (hg_spec j).2.1 (le_of_lt hss_lt), (hg_spec j).2.2⟩⟩
  obtain ⟨F_w, hwFw, hFw_card, hFw_block⟩ :=
    exists_blocker_of_no_disjoint_absorbers H₁ m (sStarPrime n) F_end w hno_small
  refine ⟨F_w, hwFw, hFw_card, fun A hA_sub hA_card hw_mem habs => ?_⟩
  have hA_sub_Sdiff : A ⊆ S \ F_w := fun z hz => by
    rcases Finset.mem_sdiff.mp (hA_sub hz) with ⟨hzS, hzNot⟩
    exact Finset.mem_sdiff.mpr ⟨hzS, fun hzFw => hzNot (Finset.mem_insert_of_mem hzFw)⟩
  have hA_abs : Absorber H₁ w A := habs.of_induce hw_mem hA_sub_Sdiff
  have hA_Fend : Disjoint A F_end := hdisj.mono_left (hA_sub_Sdiff.trans Finset.sdiff_subset)
  have hA_Fw : Disjoint A F_w := Finset.sdiff_disjoint.mono_left hA_sub_Sdiff
  exact hFw_block A hA_Fend hA_Fw hA_card hA_abs

end GreedyRound

/-! ## 4. Phase 1: Single-Round Recurrence (Claim 1) and Unrolling -/

section Phase1

/-- **Claim 1 of Lemma 3.2:** In a noncomplete `(a₀ * t)`-tough graph, the raw failure set `B_raw`
of a greedy round on `X_prev` satisfies `|B_raw| ≤ 2 * β * |X_prev| + Δ`. -/
private lemma phase1_single_round_bound {V : Type*} [Fintype V] [DecidableEq V]
    (n L_max m : ℕ) (a₀ t : ℝ) (H₁ : SimpleGraph V) (X_prev B_raw F_end : Finset V)
    (hn : 5 ≤ n) (hm : 1 ≤ m) (ha₀ : 0 < a₀) (ht : 0 < t)
    (hcard_le : Fintype.card V ≤ n)
    (htough : IsTough H₁ (a₀ * t)) (hnon : H₁ ≠ ⊤)
    (ht_ge : max (100 * ((m * sDoubleStar n + 1 : ℕ) : ℝ) *
        ((m * sDoubleStar n + sDoubleStar n + 1 : ℕ) : ℝ))
      (12 * ((m * sStarPrime n : ℕ) : ℝ)) ≤ a₀ * t)
    (hF_bound : (F_end.card : ℝ) ≤ ((m * sDoubleStar n : ℝ) / (L_max : ℝ)) * (X_prev.card : ℝ))
    (hBraw_fail : ∀ w ∈ B_raw, ¬ ∃ g : Fin m → Finset V,
      Pairwise (fun i j : Fin m => Disjoint (g i) (g j)) ∧
      ∀ j : Fin m, Disjoint (g j) F_end ∧ (g j).card ≤ sDoubleStar n ∧ Absorber H₁ w (g j)) :
    let g : ℕ := m * sStarPrime n
    let f₀ : ℕ := m * sDoubleStar n
    let F : ℕ := f₀ + sDoubleStar n + 1
    let β : ℝ := (m * sDoubleStar n : ℝ) / (L_max : ℝ)
    let Δ : ℝ :=
      660 * (g : ℝ) * ((f₀ + 1 : ℕ) : ℝ) * (F : ℝ) * (Fintype.card V : ℝ) / (a₀ * t) ^ 2
    (B_raw.card : ℝ) ≤ 2 * β * (X_prev.card : ℝ) + Δ := by
  classical
  intro g f₀ F β Δ
  set T : ℝ := a₀ * t
  have hT_pos : 0 < T := mul_pos ha₀ ht
  have hβ_nn : 0 ≤ β := by dsimp only [β]; positivity
  have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ]; positivity
  have ht_ge1 : 100 * ((f₀ + 1 : ℕ) : ℝ) * (F : ℝ) ≤ T := (max_le_iff.mp ht_ge).1
  have ht_ge2 : 12 * (g : ℝ) ≤ T := (max_le_iff.mp ht_ge).2
  let S_r : Finset V := B_raw \ F_end
  have hSr_disj : Disjoint S_r F_end := Finset.sdiff_disjoint
  have hBraw_le : B_raw.card ≤ F_end.card + S_r.card := by
    have hsub : B_raw ⊆ F_end ∪ S_r := by
      intro x hx
      by_cases hxF : x ∈ F_end
      · exact Finset.mem_union_left _ hxF
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxF⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le F_end S_r)
  have hSr_fail : ∀ w ∈ S_r, ¬ ∃ h : Fin m → Finset V,
      Pairwise (fun i j : Fin m => Disjoint (h i) (h j)) ∧
      ∀ j : Fin m, Disjoint (h j) F_end ∧ (h j).card ≤ sDoubleStar n ∧ Absorber H₁ w (h j) :=
    fun w hw => hBraw_fail w (Finset.mem_sdiff.mp hw).1
  have hSr_bound : S_r.card ≤ 6 * g * indepNum (H₁.induce (S_r : Set V)) :=
    card_le_six_mul_g_alpha_of_round_failures H₁ n m S_r F_end hn hm hcard_le hSr_disj hSr_fail
  obtain ⟨I_r, hIr_sub, hIr_indep, hIr_card⟩ := exists_max_indepSet_subset H₁ S_r
  have hSr_le_Ir : S_r.card ≤ 6 * g * I_r.card := hIr_card ▸ hSr_bound
  rcases I_r.eq_empty_or_nonempty with hIr_empty | hIr_ne
  · rw [hIr_empty, Finset.card_empty, Nat.mul_zero] at hSr_le_Ir
    have hBraw_le_F : (B_raw.card : ℝ) ≤ (F_end.card : ℝ) := by exact_mod_cast (show B_raw.card ≤ F_end.card by omega)
    have hX_nn : (0 : ℝ) ≤ (X_prev.card : ℝ) := Nat.cast_nonneg _
    have hβX_nn : 0 ≤ β * (X_prev.card : ℝ) := mul_nonneg hβ_nn hX_nn
    linarith only [hBraw_le_F, hF_bound, hβX_nn, hΔ_nn]
  · -- Nonempty `I_r`: lower-bound `|N'|` by toughness and upper-bound `|N'|` by Theorem 2.7
    let U : Finset V := Finset.univ \ (I_r ∪ F_end)
    let N' : Finset V := extNeighbors H₁ I_r ∩ U
    have hU_disj_Ir : Disjoint U I_r := by
      rw [Finset.disjoint_left]
      intro x hxU hxI
      exact (Finset.mem_sdiff.mp hxU).2 (Finset.mem_union_left _ hxI)
    have hU_disj_Fend : Disjoint U F_end := by
      rw [Finset.disjoint_left]
      intro x hxU hxF
      exact (Finset.mem_sdiff.mp hxU).2 (Finset.mem_union_right _ hxF)
    have hIr_disj_Fend : Disjoint I_r F_end := hSr_disj.mono_left hIr_sub
    have hN'_lower : T * (I_r.card : ℝ) - (F_end.card : ℝ) ≤ (N'.card : ℝ) := by
      have hcov : extNeighbors H₁ I_r ⊆ N' ∪ F_end := by
        intro x hx
        by_cases hxF : x ∈ F_end
        · exact Finset.mem_union_right _ hxF
        · refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, ?_⟩)
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
          rw [Finset.mem_union]
          rintro (hxI | hxF')
          · exact (mem_extNeighbors.mp hx).1 hxI
          · exact hxF hxF'
      have hcard_cov : (extNeighbors H₁ I_r).card ≤ N'.card + F_end.card :=
        le_trans (Finset.card_le_card hcov) (Finset.card_union_le N' F_end)
      have hcard_covR : ((extNeighbors H₁ I_r).card : ℝ) ≤ (N'.card : ℝ) + (F_end.card : ℝ) := by
        exact_mod_cast hcard_cov
      have hxt := htough.indep_extNeighbors_ge hnon hIr_indep hIr_ne
      linarith only [hxt, hcard_covR]
    have hN'_upper :
        N'.card ≤ 50 * (f₀ + 1) * F * (I_r.card + indepNum H₁) + 4 * F * indepNum H₁ := by
      by_contra hgt
      push Not at hgt
      have hss_pos : 1 ≤ sDoubleStar n := by
        have h1 := twelve_lt_sStarPrime hn
        have h2 := sStarPrime_lt_sDoubleStar hn
        omega
      have hf₀_pos : 1 ≤ f₀ := Nat.mul_pos (by omega) hss_pos
      obtain ⟨Istar, hIstar_sub, hIstar_ne, hIstar_abs⟩ :=
        exists_lifted_core_absorber n f₀ H₁ I_r U hn hf₀_pos hcard_le hIr_indep hU_disj_Ir hgt
      obtain ⟨w, hwIstar⟩ := hIstar_ne
      have hwIr : w ∈ I_r := hIstar_sub hwIstar
      have hwSr : w ∈ S_r := hIr_sub hwIr
      obtain ⟨F_w, hwFw, hFw_card, hFw_block⟩ :=
        exists_blocker_of_no_disjoint_absorbers H₁ m (sDoubleStar n) F_end w (hSr_fail w hwSr)
      obtain ⟨A, hA_sub, _, hA_card, hA_induce⟩ := hIstar_abs w hwIstar F_w hwFw hFw_card
      have hw_mem : w ∈ (U ∪ Istar) \ F_w :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hwIstar, hwFw⟩
      have hA_sub_sdiff : A ⊆ (U ∪ Istar) \ F_w := fun z hz => by
        rcases Finset.mem_sdiff.mp (hA_sub hz) with ⟨hzUI, hzNot⟩
        exact Finset.mem_sdiff.mpr ⟨hzUI, fun hzFw => hzNot (Finset.mem_insert_of_mem hzFw)⟩
      have hA_abs : Absorber H₁ w A := (hA_induce hw_mem).of_induce hw_mem hA_sub_sdiff
      have hUI_disj : Disjoint (U ∪ Istar) F_end :=
        Finset.disjoint_union_left.mpr ⟨hU_disj_Fend, hIr_disj_Fend.mono_left hIstar_sub⟩
      have hA_Fend : Disjoint A F_end := hUI_disj.mono_left (hA_sub_sdiff.trans Finset.sdiff_subset)
      have hA_Fw : Disjoint A F_w := Finset.sdiff_disjoint.mono_left hA_sub_sdiff
      exact hFw_block A hA_Fend hA_Fw hA_card hA_abs
    -- Combine upper and lower bounds in `ℝ`
    have halpha_le : (indepNum H₁ : ℝ) ≤ (Fintype.card V : ℝ) / T := by
      have h1 := htough.indepNum_le hnon
      have hα_nn : (0 : ℝ) ≤ (indepNum H₁ : ℝ) := Nat.cast_nonneg _
      have h2 : (indepNum H₁ : ℝ) * T ≤ (Fintype.card V : ℝ) := by nlinarith only [h1, hα_nn]
      exact (le_div_iff₀ hT_pos).mpr h2
    have hN'_upperR :
        (N'.card : ℝ) ≤
          50 * ((f₀ + 1 : ℕ) : ℝ) * (F : ℝ) * ((I_r.card : ℝ) + (indepNum H₁ : ℝ)) +
            4 * (F : ℝ) * (indepNum H₁ : ℝ) := by
      exact_mod_cast hN'_upper
    have h55 : 50 * ((f₀ + 1 : ℕ) : ℝ) + 4 ≤ 55 * ((f₀ + 1 : ℕ) : ℝ) := by
      have hf1 : (1 : ℝ) ≤ ((f₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ f₀ + 1 by omega)
      linarith only [hf1]
    have hIr_half :
        (T / 2) * (I_r.card : ℝ) ≤
          (F_end.card : ℝ) + 55 * ((f₀ + 1 : ℕ) : ℝ) * (F : ℝ) * ((Fintype.card V : ℝ) / T) := by
      have hIr_nn : (0 : ℝ) ≤ (I_r.card : ℝ) := Nat.cast_nonneg _
      have hF_nn : (0 : ℝ) ≤ (F : ℝ) := Nat.cast_nonneg _
      have hα_nn : (0 : ℝ) ≤ (indepNum H₁ : ℝ) := Nat.cast_nonneg _
      have hcoeff_le : 50 * ((f₀ + 1 : ℕ) : ℝ) * (F : ℝ) ≤ T / 2 := by linarith only [ht_ge1]
      have hstep1 :
          (T / 2) * (I_r.card : ℝ) ≤
            (F_end.card : ℝ) + (50 * ((f₀ + 1 : ℕ) : ℝ) + 4) * (F : ℝ) * (indepNum H₁ : ℝ) := by
        nlinarith only [hN'_lower, hN'_upperR, hcoeff_le, hIr_nn]
      have hstep2 :
          (50 * ((f₀ + 1 : ℕ) : ℝ) + 4) * (F : ℝ) * (indepNum H₁ : ℝ) ≤
            55 * ((f₀ + 1 : ℕ) : ℝ) * (F : ℝ) * (indepNum H₁ : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h55 hF_nn) hα_nn
      have hstep3 :
          55 * ((f₀ + 1 : ℕ) : ℝ) * (F : ℝ) * (indepNum H₁ : ℝ) ≤
            55 * ((f₀ + 1 : ℕ) : ℝ) * (F : ℝ) * ((Fintype.card V : ℝ) / T) := by
        exact mul_le_mul_of_nonneg_left halpha_le (by positivity)
      linarith only [hstep1, hstep2, hstep3]
    have hIr_bound :
        (I_r.card : ℝ) ≤
          (2 / T) * (F_end.card : ℝ) +
            110 * ((f₀ + 1 : ℕ) : ℝ) * (F : ℝ) * (Fintype.card V : ℝ) / T ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hIr_half (show (0 : ℝ) ≤ 2 / T by positivity)
      have hL : (2 / T) * ((T / 2) * (I_r.card : ℝ)) = (I_r.card : ℝ) := by
        field_simp [hT_pos.ne']
      have hR :
          (2 / T) * ((F_end.card : ℝ) +
              55 * ((f₀ + 1 : ℕ) : ℝ) * (F : ℝ) * ((Fintype.card V : ℝ) / T)) =
            (2 / T) * (F_end.card : ℝ) +
              110 * ((f₀ + 1 : ℕ) : ℝ) * (F : ℝ) * (Fintype.card V : ℝ) / T ^ 2 := by
        field_simp [hT_pos.ne']
        ring
      linarith only [hmul, hL, hR]
    have hBraw_leR : (B_raw.card : ℝ) ≤ (F_end.card : ℝ) + 6 * (g : ℝ) * (I_r.card : ℝ) := by
      have h1 : B_raw.card ≤ F_end.card + 6 * g * I_r.card := le_trans hBraw_le (Nat.add_le_add_left hSr_le_Ir _)
      exact_mod_cast h1
    have hsubst :
        6 * (g : ℝ) * (I_r.card : ℝ) ≤
          (12 * (g : ℝ) / T) * (F_end.card : ℝ) + Δ := by
      have hmul := mul_le_mul_of_nonneg_left hIr_bound (show (0 : ℝ) ≤ 6 * (g : ℝ) by positivity)
      have hR :
          6 * (g : ℝ) * ((2 / T) * (F_end.card : ℝ) +
              110 * ((f₀ + 1 : ℕ) : ℝ) * (F : ℝ) * (Fintype.card V : ℝ) / T ^ 2) =
            (12 * (g : ℝ) / T) * (F_end.card : ℝ) + Δ := by
        dsimp only [Δ, T]
        ring
      linarith only [hmul, hR]
    have h12g_le : 12 * (g : ℝ) / T ≤ 1 := (div_le_one hT_pos).mpr ht_ge2
    have hF_nn : (0 : ℝ) ≤ (F_end.card : ℝ) := Nat.cast_nonneg _
    have hF_step : (12 * (g : ℝ) / T) * (F_end.card : ℝ) ≤ (F_end.card : ℝ) := by
      nlinarith only [h12g_le, hF_nn]
    linarith only [hBraw_leR, hsubst, hF_step, hF_bound]

/-- Unrolling Phase 1 over `k` rounds with full-failure forwarding (`X_r := B_r^{\mathrm{raw}}`). -/
private lemma phase1_iterate {V : Type*} [Fintype V] [DecidableEq V]
    (n L_max m : ℕ) (a₀ t : ℝ) (H₁ : SimpleGraph V)
    (hn : 5 ≤ n) (hL_max : 1 ≤ L_max) (hm : 1 ≤ m) (ha₀ : 0 < a₀) (ht : 0 < t)
    (hcard_le : Fintype.card V ≤ n)
    (htough : IsTough H₁ (a₀ * t)) (hnon : H₁ ≠ ⊤)
    (ht_ge : max (100 * ((m * sDoubleStar n + 1 : ℕ) : ℝ) *
        ((m * sDoubleStar n + sDoubleStar n + 1 : ℕ) : ℝ))
      (12 * ((m * sStarPrime n : ℕ) : ℝ)) ≤ a₀ * t) :
    let g : ℕ := m * sStarPrime n
    let f₀ : ℕ := m * sDoubleStar n
    let F : ℕ := f₀ + sDoubleStar n + 1
    let β : ℝ := (m * sDoubleStar n : ℝ) / (L_max : ℝ)
    let Δ : ℝ :=
      660 * (g : ℝ) * ((f₀ + 1 : ℕ) : ℝ) * (F : ℝ) * (Fintype.card V : ℝ) / (a₀ * t) ^ 2
    ∀ k : ℕ,
      ∃ (G_acc X_cur : Finset V) (fam : V → Fin m → Finset V),
        Disjoint G_acc X_cur ∧
        G_acc ∪ X_cur = Finset.univ ∧
        (∀ w ∈ G_acc,
          Pairwise (fun i j : Fin m => Disjoint (fam w i) (fam w j)) ∧
          ∀ j : Fin m,
            2 ≤ (fam w j).card ∧ (fam w j).card ≤ sDoubleStar n ∧ Absorber H₁ w (fam w j)) ∧
        (∀ z : V, (G_acc.filter (fun w => ∃ j : Fin m, z ∈ fam w j)).card ≤ k * L_max) ∧
        (X_cur.card : ℝ) ≤
          (2 * β) ^ k * (Fintype.card V : ℝ) + Δ * ∑ i ∈ Finset.range k, (2 * β) ^ i := by
  classical
  intro g f₀ F β Δ k
  induction k with
  | zero =>
    refine ⟨∅, Finset.univ, fun _ _ => ∅, Finset.disjoint_empty_left _, by simp, by simp,
      fun _ => by simp, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨G_acc, X_cur, fam, hGX_disj, hGX_union, hfam, hload, hX_bound⟩ := ih
    obtain ⟨G_r, B_raw, F_end, fam_r, hGB_disj, hGB_union, hfam_r, hload_r, hBraw_fail, hF_bound⟩ :=
      greedy_round H₁ X_cur L_max m (sDoubleStar n) hL_max
    have hGr_sub : G_r ⊆ X_cur := hGB_union ▸ Finset.subset_union_left
    have hBraw_sub : B_raw ⊆ X_cur := hGB_union ▸ Finset.subset_union_right
    have hGacc_Gr : Disjoint G_acc G_r := hGX_disj.mono_right hGr_sub
    have hstep : (B_raw.card : ℝ) ≤ 2 * β * (X_cur.card : ℝ) + Δ :=
      phase1_single_round_bound n L_max m a₀ t H₁ X_cur B_raw F_end
        hn hm ha₀ ht hcard_le htough hnon ht_ge hF_bound hBraw_fail
    let G_new : Finset V := G_acc ∪ G_r
    let fam_new : V → Fin m → Finset V := fun w => if w ∈ G_r then fam_r w else fam w
    refine ⟨G_new, B_raw, fam_new, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_union_left.mpr ⟨hGX_disj.mono_right hBraw_sub, hGB_disj⟩
    · rw [← hGX_union, ← hGB_union, Finset.union_assoc]
    · intro w hw
      rcases Finset.mem_union.mp hw with hw_acc | hw_r
      · have hnot : w ∉ G_r := Finset.disjoint_left.mp hGacc_Gr hw_acc
        simpa [fam_new, hnot] using hfam w hw_acc
      · simpa [fam_new, hw_r] using hfam_r w hw_r
    · intro z
      have hsub : G_new.filter (fun w => ∃ j : Fin m, z ∈ fam_new w j) ⊆
          G_acc.filter (fun w => ∃ j : Fin m, z ∈ fam w j) ∪
          G_r.filter (fun w => ∃ j : Fin m, z ∈ fam_r w j) := by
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
        (G_acc.filter (fun w => ∃ j : Fin m, z ∈ fam w j))
        (G_r.filter (fun w => ∃ j : Fin m, z ∈ fam_r w j))
      have h3 := hload z
      have h4 := hload_r z
      have hmul : (k + 1) * L_max = k * L_max + L_max := Nat.succ_mul k L_max
      omega
    · have h2β_nn : 0 ≤ 2 * β := by dsimp only [β]; positivity
      have hmul := mul_le_mul_of_nonneg_left hX_bound h2β_nn
      have hgeom := geom_sum_step (2 * β) k
      have hrhs :
          2 * β * ((2 * β) ^ k * (Fintype.card V : ℝ) + Δ * ∑ i ∈ Finset.range k, (2 * β) ^ i) + Δ =
            (2 * β) ^ (k + 1) * (Fintype.card V : ℝ) + Δ * ∑ i ∈ Finset.range (k + 1), (2 * β) ^ i := by
        rw [← hgeom, pow_succ']
        ring
      linarith only [hstep, hmul, hrhs]

end Phase1

/-! ## 5. Phase 2 Retirement and Main Theorem (Lemma 3.2) -/

section Phase2AndMain

/-- Phase 2 iteration over `k` retirement rounds starting from an active set `X_init`: each round
retires `B_r := B_raw \ F_end` and forwards `X_r := B_raw ∩ F_end`, shrinking `|X_r|` by `β`. -/
private lemma phase2_iterate {V : Type*} [Fintype V] [DecidableEq V]
    (H₁ : SimpleGraph V) (X_init : Finset V) (L_max m s_cap : ℕ) (hL_max : 1 ≤ L_max) :
    ∀ k : ℕ,
      ∃ (G_acc X_cur : Finset V) (B_rd F_rd : Fin k → Finset V)
        (fam : V → Fin m → Finset V),
        Disjoint G_acc X_cur ∧
        (∀ i : Fin k, Disjoint G_acc (B_rd i)) ∧
        (∀ i : Fin k, Disjoint X_cur (B_rd i)) ∧
        Pairwise (fun i j : Fin k => Disjoint (B_rd i) (B_rd j)) ∧
        G_acc ∪ Finset.univ.biUnion B_rd ∪ X_cur = X_init ∧
        (∀ w ∈ G_acc,
          Pairwise (fun i j : Fin m => Disjoint (fam w i) (fam w j)) ∧
          ∀ j : Fin m,
            2 ≤ (fam w j).card ∧ (fam w j).card ≤ s_cap ∧ Absorber H₁ w (fam w j)) ∧
        (∀ z : V, (G_acc.filter (fun w => ∃ j : Fin m, z ∈ fam w j)).card ≤ k * L_max) ∧
        (∀ i : Fin k, Disjoint (B_rd i) (F_rd i) ∧
          ∀ w ∈ B_rd i, ¬ ∃ g : Fin m → Finset V,
            Pairwise (fun a b : Fin m => Disjoint (g a) (g b)) ∧
            ∀ a : Fin m, Disjoint (g a) (F_rd i) ∧ (g a).card ≤ s_cap ∧ Absorber H₁ w (g a)) ∧
        (X_cur.card : ℝ) ≤ ((m * s_cap : ℝ) / (L_max : ℝ)) ^ k * (X_init.card : ℝ) := by
  classical
  intro k
  induction k with
  | zero =>
    refine ⟨∅, X_init, Fin.elim0, Fin.elim0, fun _ _ => ∅,
      Finset.disjoint_empty_left _, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, by simp, by simp, fun _ => by simp, fun i => Fin.elim0 i, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨G_acc, X_cur, B_rd, F_rd, fam, hGX, hGB, hXB, hBpw, hunion, hfam, hload, hBrd, hXcard⟩ := ih
    obtain ⟨G_r, B_raw, F_end, fam_r, hGrBraw, hstep_union, hfam_r, hload_r, hBraw_fail, hF_bound⟩ :=
      greedy_round H₁ X_cur L_max m s_cap hL_max
    let B_r : Finset V := B_raw \ F_end
    let X_next : Finset V := B_raw ∩ F_end
    have hGrBr : Disjoint G_r B_r := hGrBraw.mono_right Finset.sdiff_subset
    have hGrXn : Disjoint G_r X_next := hGrBraw.mono_right Finset.inter_subset_left
    have hBrXn : Disjoint B_r X_next := by
      rw [Finset.disjoint_left]
      intro x hxB hxX
      exact (Finset.mem_sdiff.mp hxB).2 (Finset.mem_inter.mp hxX).2
    have hsplit_union : G_r ∪ B_r ∪ X_next = X_cur := by
      rw [← hstep_union]
      ext x
      simp only [B_r, X_next, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hGr_sub : G_r ⊆ X_cur := hstep_union ▸ Finset.subset_union_left
    have hBr_sub : B_r ⊆ X_cur := Finset.sdiff_subset.trans (hstep_union ▸ Finset.subset_union_right)
    have hXn_sub : X_next ⊆ X_cur := Finset.inter_subset_left.trans (hstep_union ▸ Finset.subset_union_right)
    have hGacc_Gr : Disjoint G_acc G_r := hGX.mono_right hGr_sub
    have hXn_bound : (X_next.card : ℝ) ≤ ((m * s_cap : ℝ) / (L_max : ℝ)) * (X_cur.card : ℝ) := by
      have hle : (X_next.card : ℝ) ≤ (F_end.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : X_next ⊆ F_end)
      linarith only [hle, hF_bound]
    let G_new : Finset V := G_acc ∪ G_r
    let B_new : Fin (k + 1) → Finset V := Fin.lastCases B_r B_rd
    let F_new : Fin (k + 1) → Finset V := Fin.lastCases F_end F_rd
    let fam_new : V → Fin m → Finset V := fun w => if w ∈ G_r then fam_r w else fam w
    refine ⟨G_new, X_next, B_new, F_new, fam_new, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_union_left.mpr ⟨hGX.mono_right hXn_sub, hGrXn⟩
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [B_new, Fin.lastCases_last, G_new]
        exact Finset.disjoint_union_left.mpr ⟨hGX.mono_right hBr_sub, hGrBr⟩
      | cast j =>
        simp only [B_new, Fin.lastCases_castSucc, G_new]
        exact Finset.disjoint_union_left.mpr ⟨hGB j, (hXB j).mono_left hGr_sub⟩
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [B_new, Fin.lastCases_last]
        exact hBrXn.symm
      | cast j =>
        simp only [B_new, Fin.lastCases_castSucc]
        exact (hXB j).mono_left hXn_sub
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact (hij rfl).elim
        | cast j' =>
          simp only [B_new, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact (hXB j').mono_left hBr_sub
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          simp only [B_new, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact ((hXB i').mono_left hBr_sub).symm
        | cast j' =>
          simp only [B_new, Fin.lastCases_castSucc]
          exact hBpw (fun h => hij (congrArg Fin.castSucc h))
    · ext x
      simp only [G_new, B_new, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      have hx := Finset.ext_iff.mp hunion x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      rw [← hx]
      constructor
      · rintro (((hG | hGr) | ⟨i, hi⟩) | hXn)
        · exact Or.inl (Or.inl hG)
        · exact Or.inr (hGr_sub hGr)
        · induction i using Fin.lastCases with
          | last =>
            simp only [Fin.lastCases_last] at hi
            exact Or.inr (hBr_sub hi)
          | cast j =>
            simp only [Fin.lastCases_castSucc] at hi
            exact Or.inl (Or.inr ⟨j, hi⟩)
        · exact Or.inr (hXn_sub hXn)
      · rintro ((hG | ⟨j, hj⟩) | hX)
        · exact Or.inl (Or.inl (Or.inl hG))
        · exact Or.inl (Or.inr ⟨j.castSucc, by simpa using hj⟩)
        · rw [← hsplit_union] at hX
          simp only [Finset.mem_union] at hX
          rcases hX with (hGr | hBr) | hXn
          · exact Or.inl (Or.inl (Or.inr hGr))
          · exact Or.inl (Or.inr ⟨Fin.last k, by simpa using hBr⟩)
          · exact Or.inr hXn
    · intro w hw
      rcases Finset.mem_union.mp hw with hw_acc | hw_r
      · have hnot : w ∉ G_r := Finset.disjoint_left.mp hGacc_Gr hw_acc
        simpa [fam_new, hnot] using hfam w hw_acc
      · simpa [fam_new, hw_r] using hfam_r w hw_r
    · intro z
      have hsub : G_new.filter (fun w => ∃ j : Fin m, z ∈ fam_new w j) ⊆
          G_acc.filter (fun w => ∃ j : Fin m, z ∈ fam w j) ∪
          G_r.filter (fun w => ∃ j : Fin m, z ∈ fam_r w j) := by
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
        (G_acc.filter (fun w => ∃ j : Fin m, z ∈ fam w j))
        (G_r.filter (fun w => ∃ j : Fin m, z ∈ fam_r w j))
      have h3 := hload z
      have h4 := hload_r z
      have hmul : (k + 1) * L_max = k * L_max + L_max := Nat.succ_mul k L_max
      omega
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [B_new, F_new, Fin.lastCases_last]
        exact ⟨Finset.sdiff_disjoint, fun w hw => hBraw_fail w (Finset.mem_sdiff.mp hw).1⟩
      | cast j =>
        simp only [B_new, F_new, Fin.lastCases_castSucc]
        exact hBrd j
    · have hratio_nn : (0 : ℝ) ≤ (m * s_cap : ℝ) / (L_max : ℝ) := by positivity
      calc (X_next.card : ℝ)
          ≤ ((m * s_cap : ℝ) / (L_max : ℝ)) * (X_cur.card : ℝ) := hXn_bound
        _ ≤ ((m * s_cap : ℝ) / (L_max : ℝ)) *
              (((m * s_cap : ℝ) / (L_max : ℝ)) ^ k * (X_init.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hXcard hratio_nn
        _ = ((m * s_cap : ℝ) / (L_max : ℝ)) ^ (k + 1) * (X_init.card : ℝ) := by
            rw [pow_succ']; ring

/-- **Lemma 3.2 (Two-phase bootstrap cascade):**
Given an `(a₀ * t)`-tough graph `H₁` on `1 ≤ |V| ≤ n` vertices (`n ≥ 5`), integers `r₁ ≥ 1`,
`r₂ ≥ 0`, `L_max ≥ 1`, `m ≥ 1`, and parameters
`g = m * s_*'`, `f₀ = m * s_{**}`, `F = f₀ + s_{**} + 1`, `β = m * s_{**} / L_max`,
`Δ = 660 * g * (f₀ + 1) * F * |V| / (a₀ * t)²`,
`H_bd = (2 β)^{r₁} |V| + Δ ∑_{i < r₁} (2 β)^i` satisfying (a)--(c),
there exist a partition `V(H₁) = G_all ⊔ B` and `m` pairwise disjoint simple absorber supports
`𝒜 w 0, …, 𝒜 w (m - 1)` of size `2 ≤ |·| ≤ s_{**}` for every `w ∈ G_all` such that:
1. every vertex `z` has load at most `(r₁ + r₂) * L_max`;
2. `|B| ≤ H_bd`;
3. if `r₂ > 0`, every `Y ⊆ B` satisfies `|Y| ≤ 6 * r₂ * g * α(H₁[Y])`. -/
theorem exists_bootstrap_cascade {V : Type*} [Fintype V] [DecidableEq V]
    (n r₁ r₂ L_max m : ℕ) (a₀ t : ℝ) (H₁ : SimpleGraph V)
    (hn : 5 ≤ n) (hr₁ : 1 ≤ r₁) (hL_max : 1 ≤ L_max) (hm : 1 ≤ m)
    (ha₀ : 0 < a₀) (ht : 0 < t)
    (hcard_pos : 1 ≤ Fintype.card V) (hcard_le : Fintype.card V ≤ n)
    (htough : IsTough H₁ (a₀ * t)) :
    let g : ℕ := m * sStarPrime n
    let f₀ : ℕ := m * sDoubleStar n
    let F : ℕ := f₀ + sDoubleStar n + 1
    let β : ℝ := (m * sDoubleStar n : ℝ) / (L_max : ℝ)
    let Δ : ℝ :=
      660 * (g : ℝ) * ((f₀ + 1 : ℕ) : ℝ) * (F : ℝ) * (Fintype.card V : ℝ) / (a₀ * t) ^ 2
    let H_bd : ℝ :=
      (2 * β) ^ r₁ * (Fintype.card V : ℝ) + Δ * ∑ i ∈ Finset.range r₁, (2 * β) ^ i
    β ≤ 1 / 2 →
    max (100 * ((f₀ + 1 : ℕ) : ℝ) * (F : ℝ)) (12 * (g : ℝ)) ≤ a₀ * t →
    (H₁ ≠ ⊤ ∨ 2 * m + 1 ≤ Fintype.card V) →
    (0 < r₂ → β ^ r₂ * min (Fintype.card V : ℝ) H_bd < 1) →
    ∃ (G_all B : Finset V) (𝒜 : V → Fin m → Finset V),
      Disjoint G_all B ∧
      G_all ∪ B = Finset.univ ∧
      (∀ w ∈ G_all,
        Pairwise (fun i j : Fin m => Disjoint (𝒜 w i) (𝒜 w j)) ∧
        ∀ i : Fin m,
          2 ≤ (𝒜 w i).card ∧ (𝒜 w i).card ≤ sDoubleStar n ∧ Absorber H₁ w (𝒜 w i)) ∧
      (∀ z : V, (G_all.filter (fun w => ∃ i : Fin m, z ∈ 𝒜 w i)).card ≤ (r₁ + r₂) * L_max) ∧
      (B.card : ℝ) ≤ H_bd ∧
      (0 < r₂ → ∀ Y : Finset V, Y ⊆ B →
        Y.card ≤ 6 * r₂ * g * indepNum (H₁.induce (Y : Set V))) := by
  classical
  intro g f₀ F β Δ H_bd hβ ht_ge hcomp hr₂
  have hN_pos : 0 < Fintype.card V := hcard_pos
  have hs_ge2 : 2 ≤ sDoubleStar n := by
    have h1 := twelve_lt_sStarPrime hn
    have h2 := sStarPrime_lt_sDoubleStar hn
    omega
  by_cases htop : H₁ = ⊤
  · -- Complete branch: cyclic adjacent pairs on `ℤ / N`
    have hN_ge : 2 * m + 1 ≤ Fintype.card V := by
      rcases hcomp with hnon | hge
      · exact (hnon htop).elim
      · exact hge
    obtain ⟨𝒜, h𝒜_valid, h𝒜_load⟩ :=
      bootstrap_cascade_complete H₁ m (sDoubleStar n) htop hs_ge2 hN_ge
    have h2m_le_Lmax : 2 * m ≤ L_max := by
      have hLpos : (0 : ℝ) < (L_max : ℝ) := by exact_mod_cast (show 0 < L_max by omega)
      have h1 : 2 * ((m : ℝ) * (sDoubleStar n : ℝ)) ≤ (L_max : ℝ) := by
        have h := (div_le_iff₀ hLpos).mp hβ
        linarith only [h]
      have h2 : 2 * (m * sDoubleStar n) ≤ L_max := by exact_mod_cast h1
      have h3 : 2 * m ≤ 2 * (m * sDoubleStar n) := by
        have hm_le : m ≤ m * sDoubleStar n := Nat.le_mul_of_pos_right m (by omega)
        omega
      omega
    have h2m_le_tot : 2 * m ≤ (r₁ + r₂) * L_max :=
      le_trans h2m_le_Lmax (Nat.le_mul_of_pos_left L_max (by omega))
    have hHbd_nn : 0 ≤ H_bd := by
      have hT_pos : 0 < a₀ * t := mul_pos ha₀ ht
      have hβ_nn : 0 ≤ β := by dsimp only [β]; positivity
      have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ]; positivity
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range r₁, (2 * β) ^ i :=
        Finset.sum_nonneg fun _ _ => by positivity
      dsimp only [H_bd]
      positivity
    refine ⟨Finset.univ, ∅, 𝒜, Finset.disjoint_empty_right _, Finset.union_empty _,
      fun w _ => h𝒜_valid w, fun z => le_trans (h𝒜_load z) h2m_le_tot,
      by simpa using hHbd_nn, fun _ Y hY => ?_⟩
    have hY_empty : Y = ∅ := Finset.subset_empty.mp hY
    simp [hY_empty]
  · -- Noncomplete branch: Phase 1 full-failure forwarding followed by optional Phase 2 retirement
    obtain ⟨G_p1, X_r1, fam_p1, hGp1_Xr1, hGp1_union, hfam_p1, hload_p1, hXr1_Hbd⟩ :=
      phase1_iterate n L_max m a₀ t H₁ hn hL_max hm ha₀ ht hcard_le htough htop ht_ge r₁
    rcases Nat.eq_zero_or_pos r₂ with rfl | hr₂_pos
    · -- Case `r₂ = 0`
      refine ⟨G_p1, X_r1, fam_p1, hGp1_Xr1, hGp1_union, hfam_p1, ?_, hXr1_Hbd, fun h0 => by omega⟩
      intro z
      simpa using hload_p1 z
    · -- Case `r₂ > 0`: run `r₂` retirement rounds starting from `X_r1`
      obtain ⟨G_p2, X_end, B_rd, F_rd, fam_p2, _, hGp2_Brd, _, _, hp2_union,
          hfam_p2, hload_p2, hBrd_spec, hXend_bound⟩ :=
        phase2_iterate H₁ X_r1 L_max m (sDoubleStar n) hL_max r₂
      have hXr1_min : (X_r1.card : ℝ) ≤ min (Fintype.card V : ℝ) H_bd := by
        refine le_min ?_ hXr1_Hbd
        exact_mod_cast Finset.card_le_univ X_r1
      have hXend_empty : X_end = ∅ := by
        have hβ_nn : 0 ≤ β := by dsimp only [β]; positivity
        have hlt : (X_end.card : ℝ) < 1 :=
          lt_of_le_of_lt
            (le_trans hXend_bound (mul_le_mul_of_nonneg_left hXr1_min (pow_nonneg hβ_nn r₂)))
            (hr₂ hr₂_pos)
        have hltN : X_end.card < 1 := by exact_mod_cast hlt
        exact Finset.card_eq_zero.mp (by omega)
      let B : Finset V := Finset.univ.biUnion B_rd
      have hp2_union' : G_p2 ∪ B = X_r1 := by
        simpa [B, hXend_empty] using hp2_union
      have hGp2_sub : G_p2 ⊆ X_r1 := hp2_union' ▸ Finset.subset_union_left
      have hB_sub : B ⊆ X_r1 := hp2_union' ▸ Finset.subset_union_right
      have hGp1_Gp2 : Disjoint G_p1 G_p2 := hGp1_Xr1.mono_right hGp2_sub
      have hGp1_B : Disjoint G_p1 B := hGp1_Xr1.mono_right hB_sub
      have hGp2_B : Disjoint G_p2 B := by
        rw [Finset.disjoint_biUnion_right]
        intro i _
        exact hGp2_Brd i
      let G_all : Finset V := G_p1 ∪ G_p2
      let 𝒜 : V → Fin m → Finset V := fun w => if w ∈ G_p2 then fam_p2 w else fam_p1 w
      refine ⟨G_all, B, 𝒜, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact Finset.disjoint_union_left.mpr ⟨hGp1_B, hGp2_B⟩
      · rw [show G_all ∪ B = G_p1 ∪ (G_p2 ∪ B) from Finset.union_assoc G_p1 G_p2 B,
          hp2_union', hGp1_union]
      · intro w hw
        rcases Finset.mem_union.mp hw with hw1 | hw2
        · have hnot : w ∉ G_p2 := Finset.disjoint_left.mp hGp1_Gp2 hw1
          simpa [𝒜, hnot] using hfam_p1 w hw1
        · simpa [𝒜, hw2] using hfam_p2 w hw2
      · intro z
        have hsub : G_all.filter (fun w => ∃ i : Fin m, z ∈ 𝒜 w i) ⊆
            G_p1.filter (fun w => ∃ i : Fin m, z ∈ fam_p1 w i) ∪
            G_p2.filter (fun w => ∃ i : Fin m, z ∈ fam_p2 w i) := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwG, hexi⟩
          rcases Finset.mem_union.mp hwG with hw1 | hw2
          · have hnot : w ∉ G_p2 := Finset.disjoint_left.mp hGp1_Gp2 hw1
            simp only [𝒜, hnot, ↓reduceIte] at hexi
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw1, hexi⟩)
          · simp only [𝒜, hw2, ↓reduceIte] at hexi
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw2, hexi⟩)
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le
          (G_p1.filter (fun w => ∃ i : Fin m, z ∈ fam_p1 w i))
          (G_p2.filter (fun w => ∃ i : Fin m, z ∈ fam_p2 w i))
        have h3 := hload_p1 z
        have h4 := hload_p2 z
        have hmul : (r₁ + r₂) * L_max = r₁ * L_max + r₂ * L_max := Nat.add_mul r₁ r₂ L_max
        omega
      · have hB_le : (B.card : ℝ) ≤ (X_r1.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hB_sub
        exact le_trans hB_le hXr1_Hbd
      · intro _ Y hY_sub
        obtain ⟨i, hi_card⟩ := pigeonhole_biUnion_fin hr₂_pos Y B_rd hY_sub
        let Y_i : Finset V := Y ∩ B_rd i
        have hYi_disj : Disjoint Y_i (F_rd i) :=
          (hBrd_spec i).1.mono_left Finset.inter_subset_right
        have hYi_fail : ∀ w ∈ Y_i, ¬ ∃ h : Fin m → Finset V,
            Pairwise (fun a b : Fin m => Disjoint (h a) (h b)) ∧
            ∀ a : Fin m, Disjoint (h a) (F_rd i) ∧ (h a).card ≤ sDoubleStar n ∧ Absorber H₁ w (h a) :=
          fun w hw => (hBrd_spec i).2 w (Finset.mem_inter.mp hw).2
        have hYi_bound : Y_i.card ≤ 6 * g * indepNum (H₁.induce (Y_i : Set V)) :=
          card_le_six_mul_g_alpha_of_round_failures H₁ n m Y_i (F_rd i) hn hm hcard_le
            hYi_disj hYi_fail
        have hmono : indepNum (H₁.induce (Y_i : Set V)) ≤ indepNum (H₁.induce (Y : Set V)) :=
          indepNum_induce_mono H₁ (Finset.coe_subset.mpr Finset.inter_subset_left)
        calc Y.card ≤ r₂ * Y_i.card := hi_card
          _ ≤ r₂ * (6 * g * indepNum (H₁.induce (Y_i : Set V))) := Nat.mul_le_mul_left r₂ hYi_bound
          _ ≤ r₂ * (6 * g * indepNum (H₁.induce (Y : Set V))) :=
              Nat.mul_le_mul_left r₂ (Nat.mul_le_mul_left (6 * g) hmono)
          _ = 6 * r₂ * g * indepNum (H₁.induce (Y : Set V)) := by ring

end Phase2AndMain

end SubSqrtToughness
