import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import SubSqrtToughness.Defs
import SubSqrtToughness.CoreDecomp
import SubSqrtToughness.ReflectionCore

/-!
# Hybrid Multi-Path Reflection Switch (Lemma 4.2)

Formalizes **Lemma 4.2 (`exists_hybrid_multipath_switch`)** of Section 4 of the paper for
`SubSqrtToughness`:
- **Claim 1 (`exists_aux_fourH_plus_two_cycle`):** Every root `w` in a `(d, shyb d)`-robust
  bipartite auxiliary graph with minimum degree `> shyb d` lies on a simple cycle of length
  `4h + 2` (`1 ≤ h ≤ ⌊d / 2⌋`).
- **Path lifting (`lift_bipartite_path_to_H`):** Lifts simple bipartite paths in `J_aux` through
  bounded-diameter clusters `J q` to simple paths in `H`, tracking `Istar`- and `U_route`-counts.
- **Main reflection-switch paths:** Direct construction for `h = 1` (`hybrid_switch_case_h1`), and
  Hamiltonian path lifting via `reflectionSwitch_paths` and `glueDisjointPaths` for `h ≥ 2`
  (`hybrid_switch_main_base`, `hybrid_switch_main_abs`, `hybrid_switch_case_h_ge_2`).
- **Reverse-absorption assembly (`multiPathAbsorber_of_reverse_absorption`):** Combines the main
  path pair `(P_main^-, P_main^+)` with forward private absorbers on `U₀` and reversed private
  absorbers on `U₁`.
- **Main theorem (`exists_hybrid_multipath_switch`):** Produces a `MultiPathAbsorber` for every
  root `w ∈ Istar` meeting the support, projection, routing, and private-absorber bounds.
-/

namespace SubSqrtToughness

open SimpleGraph Finset

universe u

section HybridSwitch

/-! ### 0. Lightweight `Fin` Index Helpers (Avoid Repeated `by omega` in Lemma Signatures) -/

private lemma one_le_of_two_le {h : ℕ} (hh2 : 2 ≤ h) : 1 ≤ h := by omega
private def fin0 {h : ℕ} (hh : 1 ≤ h) : Fin (2 * h) := ⟨0, by omega⟩
private def finH {h : ℕ} (hh : 1 ≤ h) : Fin (2 * h) := ⟨h, by omega⟩
private def finLast {h : ℕ} (hh : 1 ≤ h) : Fin (2 * h) := ⟨2 * h - 1, by omega⟩
private def finQ0 (h : ℕ) : Fin (2 * h + 1) := ⟨0, Nat.zero_lt_succ _⟩
private def finQLast (h : ℕ) : Fin (2 * h + 1) := ⟨2 * h, Nat.lt_succ_self _⟩
private def finMidL {h : ℕ} (k : Fin (2 * h - 1)) : Fin (2 * h) := ⟨k.val, by omega⟩
private def finMidR {h : ℕ} (k : Fin (2 * h - 1)) : Fin (2 * h) := ⟨k.val + 1, by omega⟩
private def finMidQ {h : ℕ} (k : Fin (2 * h - 1)) : Fin (2 * h + 1) := ⟨k.val + 1, by omega⟩
private def finChordL {h : ℕ} (i : Fin (h - 1)) : Fin (2 * h) := ⟨i.val + 1, by omega⟩
private def finChordR {h : ℕ} (i : Fin (h - 1)) : Fin (2 * h) := ⟨2 * h - (i.val + 1), by omega⟩
private def finEvenMid {h : ℕ} (j : Fin h) : Fin (2 * h - 1) := ⟨2 * j.val, by omega⟩
private def finOddMid {h : ℕ} (j : Fin (h - 1)) : Fin (2 * h - 1) := ⟨2 * j.val + 1, by omega⟩
private def finSegOdd {h : ℕ} (k : Fin (2 * h + 1)) (hko : k.val % 2 = 1) : Fin h :=
  ⟨k.val / 2, by have := k.isLt; omega⟩
private def finSegEven {h : ℕ} (k : Fin (2 * h + 1)) (hk0 : k.val ≠ 0) (hkl : k.val ≠ 2 * h)
    (hko : k.val % 2 ≠ 1) : Fin (h - 1) :=
  ⟨k.val / 2 - 1, by have := k.isLt; omega⟩

/-! ### 1. Bipartite Walk Parity and Claim 1 (`4h + 2` Auxiliary Cycle) -/

/-- Every walk in a bipartite graph on `α ⊕ β` has even length iff its endpoints lie on the same
side, and odd length otherwise. -/
private lemma bipartite_walk_length_mod_two {α β : Type*} {G : SimpleGraph (α ⊕ β)}
    (hbip : ∀ a b, G.Adj a b → (a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft)) :
    ∀ {u v : α ⊕ β} (p : G.Walk u v),
      (p.length % 2 = 0 ↔ u.isLeft = v.isLeft) := by
  intro u v p
  induction p with
  | nil => simp
  | @cons a b c hadj p' ih =>
    have hab : a.isLeft ≠ b.isLeft := by
      rcases hbip a b hadj with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;>
        cases a <;> cases b <;> simp at hl hr ⊢
    rw [Walk.length_cons]
    cases ha : a.isLeft <;> cases hb : b.isLeft <;> cases hc : c.isLeft <;>
      simp_all <;> omega

/-- Parity of `getVert` along a walk in a bipartite graph on `α ⊕ β`. -/
private lemma bipartite_walk_getVert_isLeft {α β : Type*} {G : SimpleGraph (α ⊕ β)}
    (hbip : ∀ a b, G.Adj a b → (a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft))
    {u v : α ⊕ β} (p : G.Walk u v) :
    ∀ (k : ℕ), k ≤ p.length →
      ((p.getVert k).isLeft = if k % 2 = 0 then u.isLeft else !u.isLeft) := by
  induction p with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp
  | @cons a b c hadj p' ih =>
    have hab : b.isLeft = !a.isLeft := by
      rcases hbip a b hadj with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;>
        cases a <;> cases b <;> simp at hl hr ⊢
    intro k hk
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Walk.getVert_cons_succ]
      have hk' : k' ≤ p'.length := by simp only [Walk.length_cons] at hk; omega
      rw [ih k' hk', hab]
      by_cases hpar : k' % 2 = 0
      · have hpar' : (k' + 1) % 2 ≠ 0 := by omega
        simp [hpar, hpar']
      · have hpar' : (k' + 1) % 2 = 0 := by omega
        simp [hpar, hpar']

/-- **Claim 1 of Lemma 4.2:** Every root `w` in a `(d, shyb d)`-robust bipartite graph with
minimum degree `> shyb d` lies on a simple cycle of length `4h + 2` (`1 ≤ h ≤ d / 2`), represented
by a simple path of length `4h` between two distinct `Sum.inr` neighbors of `Sum.inl w` avoiding
`Sum.inl w`. -/
private lemma exists_aux_fourH_plus_two_cycle {α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : 77 ≤ d)
    {J_aux : SimpleGraph (α ⊕ ι)}
    (hbip : ∀ a b, J_aux.Adj a b → (a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft))
    (hrob : IsRobust J_aux d (shyb d))
    (hdeg : ∀ z, shyb d < Nat.card (J_aux.neighborSet z))
    (w : α) :
    ∃ (h : ℕ) (u_left u_right : ι) (P_cyc : J_aux.Walk (Sum.inr u_left) (Sum.inr u_right)),
      1 ≤ h ∧ h ≤ d / 2 ∧
      J_aux.Adj (Sum.inl w) (Sum.inr u_left) ∧
      J_aux.Adj (Sum.inl w) (Sum.inr u_right) ∧
      P_cyc.IsPath ∧
      P_cyc.length = 4 * h ∧
      Sum.inl w ∉ P_cyc.support := by
  classical
  have hshyb : shyb d = 4 * d ^ 2 := rfl
  have hdeg_w : shyb d < (J_aux.neighborFinset (Sum.inl w)).card := by
    have h := hdeg (Sum.inl w)
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree] at h
    exact h
  have hshyb_ge : 2 ≤ shyb d := by nlinarith
  obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (J_aux.neighborFinset (Sum.inl w)).card)
  have hadj₁ : J_aux.Adj (Sum.inl w) z₁ := (J_aux.mem_neighborFinset _ _).mp hz₁
  have hadj₂ : J_aux.Adj (Sum.inl w) z₂ := (J_aux.mem_neighborFinset _ _).mp hz₂
  cases hz₁' : z₁ with
  | inl a =>
    exfalso; rw [hz₁'] at hadj₁
    rcases hbip _ _ hadj₁ with ⟨_, hr⟩ | ⟨hr, _⟩ <;> simp at hr
  | inr u₁ =>
    cases hz₂' : z₂ with
    | inl a =>
      exfalso; rw [hz₂'] at hadj₂
      rcases hbip _ _ hadj₂ with ⟨_, hr⟩ | ⟨hr, _⟩ <;> simp at hr
    | inr u₂ =>
      subst hz₁' hz₂'
      have hu12 : (Sum.inr u₁ : α ⊕ ι) ≠ Sum.inr u₂ := hz12
      have hw_card : ({Sum.inl w} : Finset (α ⊕ ι)).card ≤ shyb d := by simp; omega
      obtain ⟨P₀, hP₀_path, hP₀_len, hP₀_avoid⟩ :=
        hrob.exists_path_avoiding (u := Sum.inr u₁) (v := Sum.inr u₂) hw_card (by simp) (by simp)
      have hP₀_not_w : Sum.inl w ∉ P₀.support :=
        fun h => hP₀_avoid (Sum.inl w) h (Finset.mem_singleton_self _)
      have hP₀_even : P₀.length % 2 = 0 :=
        (bipartite_walk_length_mod_two hbip P₀).mpr rfl
      have hP₀_pos : 1 ≤ P₀.length := one_le_length_of_ne P₀ hu12
      by_cases hmod4 : P₀.length % 4 = 0
      · exact ⟨P₀.length / 4, u₁, u₂, P₀, by omega, by omega, hadj₁, hadj₂,
          hP₀_path, by omega, hP₀_not_w⟩
      · let VC₀ : Finset (α ⊕ ι) := insert (Sum.inl w) P₀.support.toFinset
        have hVC₀_card : VC₀.card ≤ d + 2 := by
          have h1 : VC₀.card ≤ P₀.support.toFinset.card + 1 := Finset.card_insert_le _ _
          have h2 : P₀.support.toFinset.card ≤ P₀.support.length := List.toFinset_card_le _
          have h3 : P₀.support.length = P₀.length + 1 := Walk.length_support _
          omega
        have hdiff_pos : 0 < (J_aux.neighborFinset (Sum.inl w) \ VC₀).card := by
          have h1 := Finset.le_card_sdiff VC₀ (J_aux.neighborFinset (Sum.inl w))
          have h2 : d + 2 < shyb d := by nlinarith
          omega
        obtain ⟨zx, hzx⟩ := Finset.card_pos.mp hdiff_pos
        have hzx_nbr : J_aux.Adj (Sum.inl w) zx :=
          (J_aux.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hzx).1
        have hzx_not_VC₀ : zx ∉ VC₀ := (Finset.mem_sdiff.mp hzx).2
        cases hzx' : zx with
        | inl a =>
          exfalso; rw [hzx'] at hzx_nbr
          rcases hbip _ _ hzx_nbr with ⟨_, hr⟩ | ⟨hr, _⟩ <;> simp at hr
        | inr ux =>
          subst hzx'
          let F_ear : Finset (α ⊕ ι) := VC₀.erase (Sum.inr u₁)
          have hFear_card : F_ear.card ≤ shyb d := by
            have h1 : F_ear.card ≤ VC₀.card := Finset.card_erase_le
            nlinarith
          have hux_not_Fear : (Sum.inr ux : α ⊕ ι) ∉ F_ear :=
            fun h => hzx_not_VC₀ (Finset.mem_erase.mp h).2
          have hu1_not_Fear : (Sum.inr u₁ : α ⊕ ι) ∉ F_ear := Finset.notMem_erase _ _
          have hux_ne_u1 : (Sum.inr ux : α ⊕ ι) ≠ Sum.inr u₁ := by
            intro hEq
            apply hzx_not_VC₀
            rw [hEq]
            exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr P₀.start_mem_support)
          obtain ⟨Q, hQ_path, hQ_len, hQ_avoid⟩ :=
            hrob.exists_path_avoiding hFear_card hux_not_Fear hu1_not_Fear
          have hQ_even : Q.length % 2 = 0 :=
            (bipartite_walk_length_mod_two hbip Q).mpr rfl
          have hQ_pos : 1 ≤ Q.length := one_le_length_of_ne Q hux_ne_u1
          have hQ_not_w : Sum.inl w ∉ Q.support := fun hwQ =>
            hQ_avoid (Sum.inl w) hwQ
              (Finset.mem_erase.mpr ⟨by simp, Finset.mem_insert_self _ _⟩)
          by_cases hQmod4 : Q.length % 4 = 0
          · exact ⟨Q.length / 4, ux, u₁, Q, by omega, by omega, hzx_nbr, hadj₁,
              hQ_path, by omega, hQ_not_w⟩
          · have hinter : ∀ z, z ∈ Q.support → z ∈ P₀.support → z = Sum.inr u₁ := by
              intro z hzQ hzP₀
              by_contra hne
              exact hQ_avoid z hzQ
                (Finset.mem_erase.mpr ⟨hne, Finset.mem_insert_of_mem (List.mem_toFinset.mpr hzP₀)⟩)
            let P_comb : J_aux.Walk (Sum.inr ux) (Sum.inr u₂) := Q.append P₀
            have hPcomb_path : P_comb.IsPath := isPath_append_of_inter_eq hQ_path hP₀_path hinter
            have hPcomb_len : P_comb.length = Q.length + P₀.length := Walk.length_append Q P₀
            have hPcomb_not_w : Sum.inl w ∉ P_comb.support := by
              intro hw
              rw [Walk.mem_support_append_iff] at hw
              exact hw.elim hQ_not_w hP₀_not_w
            exact ⟨P_comb.length / 4, ux, u₂, P_comb, by omega, by omega, hzx_nbr, hadj₂,
              hPcomb_path, by omega, hPcomb_not_w⟩

/-- Unpack the `4h + 2` cycle of Claim 1 into its `2h + 1` cluster indices `q_cyc`, `2h` root
vertices `w_cyc`, and vertex set `C_verts` of size `≤ 4h + 2`. -/
private lemma unpack_aux_cycle {V ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : 77 ≤ d) {Istar : Finset V}
    {J_aux : SimpleGraph ({x : V // x ∈ Istar} ⊕ ι)}
    (hbip : ∀ a b, J_aux.Adj a b → (a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft))
    (hrob : IsRobust J_aux d (shyb d))
    (hdeg : ∀ z, shyb d < Nat.card (J_aux.neighborSet z))
    (w : {x : V // x ∈ Istar}) :
    ∃ (h : ℕ) (hh1 : 1 ≤ h) (q_cyc : Fin (2 * h + 1) → ι)
      (w_cyc : Fin (2 * h) → {v : V // v ∈ Istar})
      (C_verts : Finset ({x : V // x ∈ Istar} ⊕ ι)),
      h ≤ d / 2 ∧
      Function.Injective q_cyc ∧
      Function.Injective w_cyc ∧
      (∀ i, (w_cyc i).1 ≠ w.1) ∧
      J_aux.Adj (Sum.inl w) (Sum.inr (q_cyc (finQ0 h))) ∧
      J_aux.Adj (Sum.inl w) (Sum.inr (q_cyc (finQLast h))) ∧
      J_aux.Adj (Sum.inl (w_cyc (fin0 hh1))) (Sum.inr (q_cyc (finQ0 h))) ∧
      J_aux.Adj (Sum.inl (w_cyc (finLast hh1))) (Sum.inr (q_cyc (finQLast h))) ∧
      (∀ k : Fin (2 * h - 1),
        J_aux.Adj (Sum.inl (w_cyc (finMidL k))) (Sum.inr (q_cyc (finMidQ k)))) ∧
      (∀ k : Fin (2 * h - 1),
        J_aux.Adj (Sum.inl (w_cyc (finMidR k))) (Sum.inr (q_cyc (finMidQ k)))) ∧
      C_verts.card ≤ 4 * h + 2 ∧
      Sum.inl w ∈ C_verts ∧
      (∀ j : Fin (2 * h + 1), Sum.inr (q_cyc j) ∈ C_verts) ∧
      (∀ i : Fin (2 * h), Sum.inl (w_cyc i) ∈ C_verts) := by
  classical
  obtain ⟨h, u_left, u_right, P_cyc, hh1, hhd, hadj_left, hadj_right, hPcyc_path, hPcyc_len,
    hw_not_Pcyc⟩ :=
    exists_aux_fourH_plus_two_cycle hd hbip hrob hdeg w
  have hPcyc_even : ∀ j : Fin (2 * h + 1), ∃ q : ι, P_cyc.getVert (2 * j.val) = Sum.inr q := by
    intro j
    have hpar := bipartite_walk_getVert_isLeft hbip P_cyc (2 * j.val) (by have := j.isLt; omega)
    have h0 : (2 * j.val) % 2 = 0 := by omega
    simp only [h0, ↓reduceIte, Sum.isLeft_inr] at hpar
    cases hv : P_cyc.getVert (2 * j.val) with
    | inl _ => simp [hv] at hpar
    | inr q => exact ⟨q, rfl⟩
  have hPcyc_odd : ∀ i : Fin (2 * h),
      ∃ x : {v : V // v ∈ Istar}, P_cyc.getVert (2 * i.val + 1) = Sum.inl x := by
    intro i
    have hpar := bipartite_walk_getVert_isLeft hbip P_cyc (2 * i.val + 1) (by have := i.isLt; omega)
    have h1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
    simp only [h1, ↓reduceIte, Sum.isLeft_inr, Bool.not_false] at hpar
    cases hv : P_cyc.getVert (2 * i.val + 1) with
    | inl x => exact ⟨x, rfl⟩
    | inr _ => simp [hv] at hpar
  let q_cyc : Fin (2 * h + 1) → ι := fun j => (hPcyc_even j).choose
  let w_cyc : Fin (2 * h) → {v : V // v ∈ Istar} := fun i => (hPcyc_odd i).choose
  have hq_eq : ∀ j, P_cyc.getVert (2 * j.val) = Sum.inr (q_cyc j) :=
    fun j => (hPcyc_even j).choose_spec
  have hw_eq : ∀ i, P_cyc.getVert (2 * i.val + 1) = Sum.inl (w_cyc i) :=
    fun i => (hPcyc_odd i).choose_spec
  have hq_inj : Function.Injective q_cyc := fun j₁ j₂ hEq => by
    have hv : P_cyc.getVert (2 * j₁.val) = P_cyc.getVert (2 * j₂.val) := by
      rw [hq_eq, hq_eq, hEq]
    have h1 : 2 * j₁.val ≤ P_cyc.length := by have := j₁.isLt; omega
    have h2 : 2 * j₂.val ≤ P_cyc.length := by have := j₂.isLt; omega
    have hnat := hPcyc_path.getVert_injOn h1 h2 hv
    exact Fin.ext (by omega)
  have hw_inj : Function.Injective w_cyc := fun i₁ i₂ hEq => by
    have hv : P_cyc.getVert (2 * i₁.val + 1) = P_cyc.getVert (2 * i₂.val + 1) := by
      rw [hw_eq, hw_eq, hEq]
    have h1 : 2 * i₁.val + 1 ≤ P_cyc.length := by have := i₁.isLt; omega
    have h2 : 2 * i₂.val + 1 ≤ P_cyc.length := by have := i₂.isLt; omega
    have hnat := hPcyc_path.getVert_injOn h1 h2 hv
    exact Fin.ext (by omega)
  have hw_ne : ∀ i, (w_cyc i).1 ≠ w.1 := fun i hEq => by
    apply hw_not_Pcyc
    rw [← (Subtype.ext hEq : w_cyc i = w), ← hw_eq i]
    exact Walk.getVert_mem_support P_cyc (2 * i.val + 1)
  have hq0 : q_cyc (finQ0 h) = u_left := by
    have h0 := hq_eq (finQ0 h)
    simp only [finQ0, Nat.mul_zero, Walk.getVert_zero] at h0
    exact Sum.inr.inj h0.symm
  have hqlast : q_cyc (finQLast h) = u_right := by
    have hL := hq_eq (finQLast h)
    have h4 : 2 * (finQLast h).val = P_cyc.length := by dsimp [finQLast]; omega
    rw [h4, Walk.getVert_length] at hL
    exact Sum.inr.inj hL.symm
  let C_verts : Finset ({x : V // x ∈ Istar} ⊕ ι) := insert (Sum.inl w) P_cyc.support.toFinset
  refine ⟨h, hh1, q_cyc, w_cyc, C_verts, hhd, hq_inj, hw_inj, hw_ne,
    by rw [hq0]; exact hadj_left, by rw [hqlast]; exact hadj_right, ?_, ?_, ?_, ?_, ?_,
    Finset.mem_insert_self _ _,
    fun j => Finset.mem_insert_of_mem (List.mem_toFinset.mpr
      (hq_eq j ▸ Walk.getVert_mem_support P_cyc (2 * j.val))),
    fun i => Finset.mem_insert_of_mem (List.mem_toFinset.mpr
      (hw_eq i ▸ Walk.getVert_mem_support P_cyc (2 * i.val + 1)))⟩
  · have hstep := P_cyc.adj_getVert_succ (i := 0) (by omega)
    have h0 : P_cyc.getVert 0 = Sum.inr (q_cyc (finQ0 h)) := hq_eq (finQ0 h)
    have h1 : P_cyc.getVert 1 = Sum.inl (w_cyc (fin0 hh1)) := hw_eq (fin0 hh1)
    rw [h0, h1] at hstep; exact hstep.symm
  · have hstep := P_cyc.adj_getVert_succ (i := 4 * h - 1) (by omega)
    have h1 : P_cyc.getVert (4 * h - 1) = Sum.inl (w_cyc (finLast hh1)) := by
      have heq : 4 * h - 1 = 2 * (finLast hh1).val + 1 := by dsimp [finLast]; omega
      rw [heq]; exact hw_eq (finLast hh1)
    have h2 : P_cyc.getVert (4 * h - 1 + 1) = Sum.inr (q_cyc (finQLast h)) := by
      have heq : 4 * h - 1 + 1 = 2 * (finQLast h).val := by dsimp [finQLast]; omega
      rw [heq]; exact hq_eq (finQLast h)
    rw [h1, h2] at hstep; exact hstep
  · intro k
    have hstep := P_cyc.adj_getVert_succ (i := 2 * k.val + 1) (by have := k.isLt; omega)
    have h1 : P_cyc.getVert (2 * k.val + 1) = Sum.inl (w_cyc (finMidL k)) := hw_eq (finMidL k)
    have h2 : P_cyc.getVert (2 * k.val + 1 + 1) = Sum.inr (q_cyc (finMidQ k)) := by
      have heq : 2 * k.val + 1 + 1 = 2 * (finMidQ k).val := by dsimp [finMidQ]; omega
      rw [heq]; exact hq_eq (finMidQ k)
    rw [h1, h2] at hstep; exact hstep
  · intro k
    have hstep := P_cyc.adj_getVert_succ (i := 2 * k.val + 2) (by have := k.isLt; omega)
    have h1 : P_cyc.getVert (2 * k.val + 2) = Sum.inr (q_cyc (finMidQ k)) := by
      have heq : 2 * k.val + 2 = 2 * (finMidQ k).val := by dsimp [finMidQ]; omega
      rw [heq]; exact hq_eq (finMidQ k)
    have h2 : P_cyc.getVert (2 * k.val + 2 + 1) = Sum.inl (w_cyc (finMidR k)) := by
      have heq : 2 * k.val + 2 + 1 = 2 * (finMidR k).val + 1 := by dsimp [finMidR]; omega
      rw [heq]; exact hw_eq (finMidR k)
    rw [h1, h2] at hstep; exact hstep.symm
  · calc C_verts.card
        ≤ P_cyc.support.toFinset.card + 1 := Finset.card_insert_le _ _
      _ ≤ P_cyc.support.length + 1 := Nat.add_le_add_right (List.toFinset_card_le _) 1
      _ = 4 * h + 2 := by rw [Walk.length_support, hPcyc_len]

/-! ### 2. Cluster Paths and Lifting Bipartite Paths to `H` -/

/-- Extract a simple path of length `≤ D₁` in `H` inside cluster `C` between two vertices of `C`. -/
private lemma exists_cluster_path {V : Type*} {H : SimpleGraph V} {D₁ : ℕ}
    {C : Finset V}
    (hdiam : ∀ a b : {x : V // x ∈ C}, ∃ p : (H.induce (C : Set V)).Walk a b,
      p.IsPath ∧ p.length ≤ D₁)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    ∃ p : H.Walk u v, p.IsPath ∧ p.length ≤ D₁ ∧ ∀ z ∈ p.support, z ∈ C := by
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

/-- Single two-edge step `(a, q, c)` for lifting a bipartite path in `J_aux` to `H`. -/
private lemma lift_bipartite_path_step {V ι : Type*} [DecidableEq V]
    {D₁ : ℕ} {H : SimpleGraph V} {Istar U_route : Finset V}
    (hdisj_IU : Disjoint Istar U_route)
    {J : ι → Finset V}
    (hJ_sub : ∀ q : ι, J q ⊆ U_route)
    (hJ_disj : Pairwise (fun q₁ q₂ : ι => Disjoint (J q₁) (J q₂)))
    (hJ_diam : ∀ (q : ι) (a b : {x : V // x ∈ J q}),
      ∃ p : (H.induce (J q : Set V)).Walk a b, p.IsPath ∧ p.length ≤ D₁)
    {J_aux : SimpleGraph ({x : V // x ∈ Istar} ⊕ ι)}
    {π : {x : V // x ∈ Istar} → ι → V}
    (hπ_spec : ∀ (x : {v : V // v ∈ Istar}) (q : ι),
      J_aux.Adj (Sum.inl x) (Sum.inr q) → π x q ∈ J q ∧ H.Adj x.1 (π x q))
    {a c b : {x : V // x ∈ Istar}} {q : ι}
    (hadj₁ : J_aux.Adj (Sum.inl a) (Sum.inr q))
    (hadj₂ : J_aux.Adj (Sum.inr q) (Sum.inl c))
    (R' : J_aux.Walk (Sum.inl c) (Sum.inl b))
    (ha_not_R' : (Sum.inl a : {x : V // x ∈ Istar} ⊕ ι) ∉ R'.support)
    (hq_not_R' : (Sum.inr q : {x : V // x ∈ Istar} ⊕ ι) ∉ R'.support)
    (Q' : H.Walk c.1 b.1) (hQ'_path : Q'.IsPath)
    (hQ'_mem : ∀ z ∈ Q'.support,
      (∃ x : {v : V // v ∈ Istar}, z = x.1 ∧ Sum.inl x ∈ R'.support) ∨
      (∃ q' : ι, Sum.inr q' ∈ R'.support ∧ z ∈ J q'))
    (hQ'_I : ∀ x : {v : V // v ∈ Istar}, Sum.inl x ∈ R'.support → x.1 ∈ Q'.support)
    (hQ'_Icard : (Q'.support.toFinset ∩ Istar).card ≤ R'.length / 2 + 1)
    (hQ'_Ucard : (Q'.support.toFinset ∩ U_route).card ≤ (R'.length / 2) * (D₁ + 1)) :
    ∃ Q : H.Walk a.1 b.1,
      Q.IsPath ∧
      (∀ z ∈ Q.support,
        (∃ x : {v : V // v ∈ Istar}, z = x.1 ∧
          Sum.inl x ∈ (Walk.cons hadj₁ (Walk.cons hadj₂ R')).support) ∨
        (∃ q' : ι, Sum.inr q' ∈ (Walk.cons hadj₁ (Walk.cons hadj₂ R')).support ∧ z ∈ J q')) ∧
      (∀ x : {v : V // v ∈ Istar},
        Sum.inl x ∈ (Walk.cons hadj₁ (Walk.cons hadj₂ R')).support → x.1 ∈ Q.support) ∧
      (Q.support.toFinset ∩ Istar).card ≤
        (Walk.cons hadj₁ (Walk.cons hadj₂ R')).length / 2 + 1 ∧
      (Q.support.toFinset ∩ U_route).card ≤
        ((Walk.cons hadj₁ (Walk.cons hadj₂ R')).length / 2) * (D₁ + 1) := by
  have hac : a.1 ≠ c.1 := fun hEq => ha_not_R' ((Subtype.ext hEq : a = c) ▸ R'.start_mem_support)
  have hp1 := hπ_spec a q hadj₁
  have hp2 := hπ_spec c q hadj₂.symm
  obtain ⟨Γ, hΓ_path, hΓ_len, hΓ_mem⟩ := exists_cluster_path (hJ_diam q) hp1.1 hp2.1
  have ha_not_Γ : a.1 ∉ Γ.support := fun h =>
    Finset.disjoint_left.mp hdisj_IU a.2 (hJ_sub q (hΓ_mem a.1 h))
  have hc_not_Γ : c.1 ∉ Γ.support := fun h =>
    Finset.disjoint_left.mp hdisj_IU c.2 (hJ_sub q (hΓ_mem c.1 h))
  let step : H.Walk a.1 c.1 := Walk.cons hp1.2 (Γ.concat hp2.2.symm)
  have hstep_path : step.IsPath := by
    refine Walk.IsPath.cons (Walk.IsPath.concat hΓ_path hc_not_Γ hp2.2.symm) ?_
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (h1 | h2)
    · exact ha_not_Γ h1
    · exact hac h2
  have hstep_mem : ∀ z, z ∈ step.support ↔ z = a.1 ∨ z ∈ Γ.support ∨ z = c.1 := by
    intro z
    rw [show step = Walk.cons hp1.2 (Γ.concat hp2.2.symm) from rfl,
      Walk.support_cons, List.mem_cons, Walk.support_concat, List.mem_append, List.mem_singleton]
  have hinter : ∀ z, z ∈ step.support → z ∈ Q'.support → z = c.1 := by
    intro z hzS hzQ'
    rcases (hstep_mem z).mp hzS with rfl | hzΓ | rfl
    · exfalso
      rcases hQ'_mem a.1 hzQ' with ⟨x, hxa, hxR'⟩ | ⟨q', _, hq'a⟩
      · exact ha_not_R' ((Subtype.ext hxa : a = x) ▸ hxR')
      · exact Finset.disjoint_left.mp hdisj_IU a.2 (hJ_sub q' hq'a)
    · exfalso
      rcases hQ'_mem z hzQ' with ⟨x, hzx, _⟩ | ⟨q', hq'R', hzq'⟩
      · exact Finset.disjoint_left.mp hdisj_IU (hzx ▸ x.2) (hJ_sub q (hΓ_mem z hzΓ))
      · have hqq' : q = q' := by
          by_contra hne
          exact Finset.disjoint_left.mp (hJ_disj hne) (hΓ_mem z hzΓ) hzq'
        exact hq_not_R' (hqq' ▸ hq'R')
    · rfl
  let Q : H.Walk a.1 b.1 := step.append Q'
  refine ⟨Q, isPath_append_of_inter_eq hstep_path hQ'_path hinter, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with hzS | hzQ'
    · rcases (hstep_mem z).mp hzS with rfl | hzΓ | rfl
      · exact Or.inl ⟨a, rfl, List.mem_cons_self⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ List.mem_cons_self, hΓ_mem z hzΓ⟩
      · exact Or.inl ⟨c, rfl, List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ R'.start_mem_support)⟩
    · rcases hQ'_mem z hzQ' with ⟨x, hzx, hxR'⟩ | ⟨q', hq'R', hzq'⟩
      · exact Or.inl ⟨x, hzx, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxR')⟩
      · exact Or.inr ⟨q', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq'R'), hzq'⟩
  · intro x hx
    simp only [Walk.support_cons, List.mem_cons] at hx
    rw [Walk.mem_support_append_iff]
    rcases hx with hxa | hxq | hxR'
    · left; rw [Sum.inl.inj hxa, hstep_mem]; exact Or.inl rfl
    · cases hxq
    · exact Or.inr (hQ'_I x hxR')
  · have hIsub : Q.support.toFinset ∩ Istar ⊆ insert a.1 (Q'.support.toFinset ∩ Istar) := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzQ, hzI⟩
      rw [List.mem_toFinset, Walk.mem_support_append_iff] at hzQ
      rcases hzQ with hzS | hzQ'
      · rcases (hstep_mem z).mp hzS with rfl | hzΓ | rfl
        · exact Finset.mem_insert_self _ _
        · exact (Finset.disjoint_left.mp hdisj_IU hzI (hJ_sub q (hΓ_mem z hzΓ))).elim
        · exact Finset.mem_insert_of_mem
            (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr Q'.start_mem_support, hzI⟩)
      · exact Finset.mem_insert_of_mem
          (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hzQ', hzI⟩)
    have hlen : (Walk.cons hadj₁ (Walk.cons hadj₂ R')).length = R'.length + 2 := by
      simp [Walk.length_cons]
    rw [hlen]
    calc (Q.support.toFinset ∩ Istar).card
        ≤ (insert a.1 (Q'.support.toFinset ∩ Istar)).card := Finset.card_le_card hIsub
      _ ≤ (Q'.support.toFinset ∩ Istar).card + 1 := Finset.card_insert_le _ _
      _ ≤ (R'.length / 2 + 1) + 1 := Nat.add_le_add_right hQ'_Icard 1
      _ = (R'.length + 2) / 2 + 1 := by omega
  · have hUsub : Q.support.toFinset ∩ U_route ⊆
        Γ.support.toFinset ∪ (Q'.support.toFinset ∩ U_route) := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzQ, hzU⟩
      rw [List.mem_toFinset, Walk.mem_support_append_iff] at hzQ
      rcases hzQ with hzS | hzQ'
      · rcases (hstep_mem z).mp hzS with rfl | hzΓ | rfl
        · exact (Finset.disjoint_left.mp hdisj_IU a.2 hzU).elim
        · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hzΓ)
        · exact (Finset.disjoint_left.mp hdisj_IU c.2 hzU).elim
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hzQ', hzU⟩)
    have hΓ_card : Γ.support.toFinset.card ≤ D₁ + 1 := by
      calc Γ.support.toFinset.card ≤ Γ.support.length := List.toFinset_card_le _
        _ = Γ.length + 1 := Walk.length_support _
        _ ≤ D₁ + 1 := Nat.add_le_add_right hΓ_len 1
    have hlen : (Walk.cons hadj₁ (Walk.cons hadj₂ R')).length = R'.length + 2 := by
      simp [Walk.length_cons]
    rw [hlen]
    calc (Q.support.toFinset ∩ U_route).card
        ≤ (Γ.support.toFinset ∪ (Q'.support.toFinset ∩ U_route)).card :=
          Finset.card_le_card hUsub
      _ ≤ Γ.support.toFinset.card + (Q'.support.toFinset ∩ U_route).card :=
          Finset.card_union_le _ _
      _ ≤ (D₁ + 1) + (R'.length / 2) * (D₁ + 1) := Nat.add_le_add hΓ_card hQ'_Ucard
      _ = ((R'.length + 2) / 2) * (D₁ + 1) := by
          have hdiv : (R'.length + 2) / 2 = R'.length / 2 + 1 := by omega
          rw [hdiv, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Lift a simple bipartite path `R : J_aux.Walk (Sum.inl a) (Sum.inl b)` to a simple path
`Q : H.Walk a.1 b.1`, tracking its `Istar`-vertices, cluster usage, and size bounds. -/
private lemma lift_bipartite_path_to_H {V ι : Type*} [DecidableEq V]
    {D₁ : ℕ} {H : SimpleGraph V} {Istar U_route : Finset V}
    (hdisj_IU : Disjoint Istar U_route)
    {J : ι → Finset V}
    (hJ_sub : ∀ q : ι, J q ⊆ U_route)
    (hJ_disj : Pairwise (fun q₁ q₂ : ι => Disjoint (J q₁) (J q₂)))
    (hJ_diam : ∀ (q : ι) (a b : {x : V // x ∈ J q}),
      ∃ p : (H.induce (J q : Set V)).Walk a b, p.IsPath ∧ p.length ≤ D₁)
    {J_aux : SimpleGraph ({x : V // x ∈ Istar} ⊕ ι)}
    (hbip : ∀ a b, J_aux.Adj a b → (a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft))
    {π : {x : V // x ∈ Istar} → ι → V}
    (hπ_spec : ∀ (x : {v : V // v ∈ Istar}) (q : ι),
      J_aux.Adj (Sum.inl x) (Sum.inr q) → π x q ∈ J q ∧ H.Adj x.1 (π x q)) :
    ∀ (len : ℕ) {a b : {x : V // x ∈ Istar}} (R : J_aux.Walk (Sum.inl a) (Sum.inl b)),
      R.length = len → R.IsPath →
      ∃ Q : H.Walk a.1 b.1,
        Q.IsPath ∧
        (∀ z ∈ Q.support,
          (∃ x : {v : V // v ∈ Istar}, z = x.1 ∧ Sum.inl x ∈ R.support) ∨
          (∃ q : ι, Sum.inr q ∈ R.support ∧ z ∈ J q)) ∧
        (∀ x : {v : V // v ∈ Istar}, Sum.inl x ∈ R.support → x.1 ∈ Q.support) ∧
        (Q.support.toFinset ∩ Istar).card ≤ R.length / 2 + 1 ∧
        (Q.support.toFinset ∩ U_route).card ≤ (R.length / 2) * (D₁ + 1) := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
    intro a b R hRlen hRpath
    cases R with
    | nil =>
      refine ⟨Walk.nil, Walk.IsPath.nil, ?_, ?_, ?_, ?_⟩
      · intro z hz
        simp only [Walk.support_nil, List.mem_singleton] at hz
        exact Or.inl ⟨a, hz, List.mem_singleton_self _⟩
      · intro x hx
        simp only [Walk.support_nil, List.mem_singleton, Sum.inl.injEq] at hx
        subst hx
        exact List.mem_singleton_self _
      · have hsub : (Walk.nil (G := H) (u := a.1)).support.toFinset ∩ Istar ⊆ {a.1} := by
          intro z hz
          have hz1 := List.mem_toFinset.mp (Finset.mem_inter.mp hz).1
          simp only [Walk.support_nil, List.mem_singleton] at hz1
          exact Finset.mem_singleton.mpr hz1
        calc ((Walk.nil (G := H) (u := a.1)).support.toFinset ∩ Istar).card
            ≤ ({a.1} : Finset V).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton _
          _ ≤ 0 / 2 + 1 := by omega
      · have hempty : (Walk.nil (G := H) (u := a.1)).support.toFinset ∩ U_route = ∅ := by
          ext z
          simp only [Finset.mem_inter, List.mem_toFinset, Walk.support_nil, List.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro rfl hzU
          exact Finset.disjoint_left.mp hdisj_IU a.2 hzU
        rw [hempty]; simp
    | @cons _ mid _ hadj₁ R1 =>
      cases mid with
      | inl _ =>
        exfalso; rcases hbip _ _ hadj₁ with ⟨_, hr⟩ | ⟨hr, _⟩ <;> simp at hr
      | inr q =>
        cases R1 with
        | @cons _ nxt _ hadj₂ R' =>
          cases nxt with
          | inr _ =>
            exfalso; rcases hbip _ _ hadj₂ with ⟨hl, _⟩ | ⟨_, hl⟩ <;> simp at hl
          | inl c =>
            have hR1 := (Walk.cons_isPath_iff hadj₁ _).mp hRpath
            have hR' := (Walk.cons_isPath_iff hadj₂ R').mp hR1.1
            have ha_not_R' : (Sum.inl a : {x : V // x ∈ Istar} ⊕ ι) ∉ R'.support :=
              fun h => hR1.2 (List.mem_cons_of_mem _ h)
            have hlen_lt : R'.length < len := by simp only [Walk.length_cons] at hRlen; omega
            obtain ⟨Q', hQ'_path, hQ'_mem, hQ'_I, hQ'_Icard, hQ'_Ucard⟩ :=
              ih R'.length hlen_lt R' rfl hR'.1
            exact lift_bipartite_path_step hdisj_IU hJ_sub hJ_disj hJ_diam hπ_spec
              hadj₁ hadj₂ R' ha_not_R' hR'.2 Q' hQ'_path hQ'_mem hQ'_I hQ'_Icard hQ'_Ucard

/-! ### 3. Reflection-Switch Hamiltonian Path Gluing (`h ≥ 2`) -/

/-- Any Hamiltonian path from `0` to `h` in `chordAdj h ∨ matchAdj` strictly alternates between
`matchAdj` at even steps and `chordAdj h` at odd steps. -/
private lemma hamPath_chord_match_alternation {h : ℕ} (hh : 2 ≤ h)
    {matchAdj : Fin (2 * h) → Fin (2 * h) → Prop}
    (hmatch_symm : ∀ u v, matchAdj u v → matchAdj v u)
    (hmatch_uniq : ∀ u v₁ v₂, matchAdj u v₁ → matchAdj u v₂ → v₁ = v₂)
    {G : SimpleGraph (Fin (2 * h))}
    (hG : ∀ u v, G.Adj u v ↔ chordAdj h u v ∨ matchAdj u v)
    (p : G.Walk ⟨0, by omega⟩ ⟨h, by omega⟩)
    (hp_path : p.IsPath)
    (hp_ham : ∀ x : Fin (2 * h), x ∈ p.support) :
    p.length = 2 * h - 1 ∧
    Function.Bijective (fun t : Fin (2 * h) => p.getVert t.val) ∧
    (∀ r : Fin h,
      matchAdj (p.getVert (2 * r.val)) (p.getVert (2 * r.val + 1))) ∧
    (∀ r : Fin (h - 1),
      chordAdj h (p.getVert (2 * r.val + 1)) (p.getVert (2 * r.val + 2))) := by
  have hp_supp_len : p.support.length = 2 * h := by
    have hcard : p.support.toFinset.card = Fintype.card (Fin (2 * h)) := by
      congr 1; ext x; simp [hp_ham x]
    rw [List.toFinset_card_of_nodup hp_path.support_nodup, Fintype.card_fin] at hcard
    exact hcard
  have hp_len : p.length = 2 * h - 1 := by have := Walk.length_support p; omega
  have hu_inj : Function.Injective (fun t : Fin (2 * h) => p.getVert t.val) := by
    intro t₁ t₂ hEq
    have h1 : t₁.val ≤ p.length := by have := t₁.isLt; omega
    have h2 : t₂.val ≤ p.length := by have := t₂.isLt; omega
    exact Fin.ext (hp_path.getVert_injOn h1 h2 hEq)
  have hu_bij : Function.Bijective (fun t : Fin (2 * h) => p.getVert t.val) :=
    Finite.injective_iff_bijective.mp hu_inj
  have hchord_uniq : ∀ u v₁ v₂ : Fin (2 * h), chordAdj h u v₁ → chordAdj h u v₂ → v₁ = v₂ :=
    fun u v₁ v₂ h1 h2 => Fin.ext (by have := h1.2; have := h2.2; omega)
  have hstep_alt : ∀ (k : ℕ) (hk : k + 1 < 2 * h),
      (k % 2 = 0 → matchAdj (p.getVert k) (p.getVert (k + 1))) ∧
      (k % 2 = 1 → chordAdj h (p.getVert k) (p.getVert (k + 1))) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨fun _ => ?_, fun h => by omega⟩
      have hadj : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
      rcases (hG _ _).mp hadj with hch | hm
      · exfalso
        have hv0 : (p.getVert 0).val = 0 := by rw [Walk.getVert_zero]
        have hlt := (p.getVert 1).isLt; have hsum := hch.2; omega
      · exact hm
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hadj : G.Adj (p.getVert (k + 1)) (p.getVert (k + 2)) := p.adj_getVert_succ (by omega)
      have hne_step : p.getVert k ≠ p.getVert (k + 2) := fun hEq => by
        have hval := congrArg Fin.val
          (hu_inj (a₁ := ⟨k, by omega⟩) (a₂ := ⟨k + 2, by omega⟩) hEq)
        dsimp only at hval; omega
      refine ⟨fun heven => ?_, fun hodd => ?_⟩
      · have hch_prev := hprev.2 (by omega)
        have hch_prev' : chordAdj h (p.getVert (k + 1)) (p.getVert k) :=
          ⟨hch_prev.1.symm, by have := hch_prev.2; omega⟩
        rcases (hG _ _).mp hadj with hch | hm
        · exact (hne_step (hchord_uniq _ _ _ hch_prev' hch)).elim
        · exact hm
      · have hm_prev' := hmatch_symm _ _ (hprev.1 (by omega))
        rcases (hG _ _).mp hadj with hch | hm
        · exact hch
        · exact (hne_step (hmatch_uniq _ _ _ hm_prev' hm)).elim
  exact ⟨hp_len, hu_bij, fun r => (hstep_alt (2 * r.val) (by have := r.isLt; omega)).1 (by omega),
    fun r => (hstep_alt (2 * r.val + 1) (by have := r.isLt; omega)).2 (by omega)⟩

/-- Construct a single segment walk for index `k : Fin (2 * h + 1)` without `dite` or `Walk.copy`. -/
private lemma exists_reflection_segment {V : Type*} {H : SimpleGraph V} {h : ℕ} (hh : 2 ≤ h)
    {matchAdj : Fin (2 * h) → Fin (2 * h) → Prop}
    {G : SimpleGraph (Fin (2 * h))}
    (p : G.Walk ⟨0, by omega⟩ ⟨h, by omega⟩)
    (hmatch_step : ∀ r : Fin h, matchAdj (p.getVert (2 * r.val)) (p.getVert (2 * r.val + 1)))
    (hchord_step : ∀ r : Fin (h - 1),
      chordAdj h (p.getVert (2 * r.val + 1)) (p.getVert (2 * r.val + 2)))
    (chordIdx : Fin (h - 1) → Fin (h - 1))
    (hchordIdx_val : ∀ r : Fin (h - 1),
      (chordIdx r).val = min (p.getVert (2 * r.val + 1)).val (p.getVert (2 * r.val + 2)).val - 1)
    (w_cyc : Fin (2 * h) → V)
    (Q : ∀ i : Fin (h - 1), H.Walk (w_cyc (finChordL i)) (w_cyc (finChordR i)))
    (hQ_path : ∀ i, (Q i).IsPath)
    (msrc mdst : ∀ (u v : Fin (2 * h)), matchAdj u v → V)
    (mwalk : ∀ (u v : Fin (2 * h)) (hm : matchAdj u v), H.Walk (msrc u v hm) (mdst u v hm))
    (hm_path : ∀ u v hm, (mwalk u v hm).IsPath)
    (k : Fin (2 * h + 1)) :
    ∃ (s d : V) (W : H.Walk s d),
      W.IsPath ∧
      (k.val = 0 → s = w_cyc (fin0 (one_le_of_two_le hh)) ∧
        d = w_cyc (fin0 (one_le_of_two_le hh)) ∧
        ∀ x, x ∈ W.support ↔ x = w_cyc (fin0 (one_le_of_two_le hh))) ∧
      (k.val = 2 * h → s = w_cyc (finH (one_le_of_two_le hh)) ∧
        d = w_cyc (finH (one_le_of_two_le hh)) ∧
        ∀ x, x ∈ W.support ↔ x = w_cyc (finH (one_le_of_two_le hh))) ∧
      (∀ hko : k.val % 2 = 1,
        s = msrc _ _ (hmatch_step (finSegOdd k hko)) ∧
        d = mdst _ _ (hmatch_step (finSegOdd k hko)) ∧
        ∀ x, x ∈ W.support ↔ x ∈ (mwalk _ _ (hmatch_step (finSegOdd k hko))).support) ∧
      (∀ (hk0 : k.val ≠ 0) (hkl : k.val ≠ 2 * h) (hko : k.val % 2 ≠ 1),
        s = w_cyc (p.getVert (2 * (finSegEven k hk0 hkl hko).val + 1)) ∧
        d = w_cyc (p.getVert (2 * (finSegEven k hk0 hkl hko).val + 2)) ∧
        ∀ x, x ∈ W.support ↔ x ∈ (Q (chordIdx (finSegEven k hk0 hkl hko))).support) := by
  by_cases hk0 : k.val = 0
  · refine ⟨w_cyc (fin0 (one_le_of_two_le hh)), w_cyc (fin0 (one_le_of_two_le hh)),
      Walk.nil, Walk.IsPath.nil,
      fun _ => ⟨rfl, rfl, fun x => by simp⟩,
      fun h => by omega, fun h => by omega, fun h _ _ => (h hk0).elim⟩
  · by_cases hkl : k.val = 2 * h
    · refine ⟨w_cyc (finH (one_le_of_two_le hh)), w_cyc (finH (one_le_of_two_le hh)),
        Walk.nil, Walk.IsPath.nil,
        fun h => by omega,
        fun _ => ⟨rfl, rfl, fun x => by simp⟩,
        fun h => by omega, fun _ h _ => (h hkl).elim⟩
    · by_cases hko : k.val % 2 = 1
      · refine ⟨_, _, mwalk _ _ (hmatch_step (finSegOdd k hko)), hm_path _ _ _,
          fun h => (hk0 h).elim, fun h => (hkl h).elim,
          fun _ => ⟨rfl, rfl, fun _ => Iff.rfl⟩, fun _ _ h => (h hko).elim⟩
      · set r : Fin (h - 1) := finSegEven k hk0 hkl hko
        have hch := hchord_step r
        have hne : (p.getVert (2 * r.val + 1)).val ≠ (p.getVert (2 * r.val + 2)).val :=
          fun hEq => hch.1 (Fin.ext hEq)
        have hsum := hch.2
        have hcval := hchordIdx_val r
        have hlt1 := (p.getVert (2 * r.val + 1)).isLt
        have hlt2 := (p.getVert (2 * r.val + 2)).isLt
        by_cases hlt : (p.getVert (2 * r.val + 1)).val < (p.getVert (2 * r.val + 2)).val
        · refine ⟨_, _, Q (chordIdx r), hQ_path _,
            fun h => (hk0 h).elim, fun h => (hkl h).elim, fun h => (hko h).elim,
            fun hk0' hkl' hko' => ?_⟩
          have hr : finSegEven k hk0' hkl' hko' = r := rfl
          rw [hr]
          refine ⟨?_, ?_, fun _ => Iff.rfl⟩
          · congr 1; exact Fin.ext (by dsimp [finChordL]; omega)
          · congr 1; exact Fin.ext (by dsimp [finChordR]; omega)
        · refine ⟨_, _, (Q (chordIdx r)).reverse, (hQ_path _).reverse,
            fun h => (hk0 h).elim, fun h => (hkl h).elim, fun h => (hko h).elim,
            fun hk0' hkl' hko' => ?_⟩
          have hr : finSegEven k hk0' hkl' hko' = r := rfl
          rw [hr]
          refine ⟨?_, ?_, fun x => by simp⟩
          · congr 1; exact Fin.ext (by dsimp [finChordR]; omega)
          · congr 1; exact Fin.ext (by dsimp [finChordL]; omega)

/-- Unified gluing lemma for a reflection-switch Hamiltonian path `p` from `0` to `h` on
`Fin (2 * h)` (`h ≥ 2`), expanding odd steps via lifted chords `Q_i` and even steps via matching
paths `mwalk`. -/
private lemma glue_reflection_switch_path {V : Type*} {H : SimpleGraph V} {h : ℕ} (hh : 2 ≤ h)
    {matchAdj : Fin (2 * h) → Fin (2 * h) → Prop}
    (hmatch_symm : ∀ u v, matchAdj u v → matchAdj v u)
    (hmatch_uniq : ∀ u v₁ v₂, matchAdj u v₁ → matchAdj u v₂ → v₁ = v₂)
    {G : SimpleGraph (Fin (2 * h))}
    (hG : ∀ u v, G.Adj u v ↔ chordAdj h u v ∨ matchAdj u v)
    (p : G.Walk ⟨0, by omega⟩ ⟨h, by omega⟩)
    (hp_path : p.IsPath)
    (hp_ham : ∀ x : Fin (2 * h), x ∈ p.support)
    (w_cyc : Fin (2 * h) → V)
    (hw_inj : Function.Injective w_cyc)
    (Q : ∀ i : Fin (h - 1), H.Walk (w_cyc (finChordL i)) (w_cyc (finChordR i)))
    (hQ_path : ∀ i, (Q i).IsPath)
    (hQ_disj : Pairwise (fun i j => ∀ x, x ∈ (Q i).support → x ∉ (Q j).support))
    (hQ_not0 : ∀ i, w_cyc (fin0 (one_le_of_two_le hh)) ∉ (Q i).support)
    (hQ_noth : ∀ i, w_cyc (finH (one_le_of_two_le hh)) ∉ (Q i).support)
    (msrc mdst : ∀ (u v : Fin (2 * h)), matchAdj u v → V)
    (mwalk : ∀ (u v : Fin (2 * h)) (hm : matchAdj u v), H.Walk (msrc u v hm) (mdst u v hm))
    (hm_path : ∀ u v hm, (mwalk u v hm).IsPath)
    (hm_adj_l : ∀ u v hm, H.Adj (w_cyc u) (msrc u v hm))
    (hm_adj_r : ∀ u v hm, H.Adj (mdst u v hm) (w_cyc v))
    (hm_disj_w0 : ∀ u v hm, w_cyc (fin0 (one_le_of_two_le hh)) ∉ (mwalk u v hm).support)
    (hm_disj_wh : ∀ u v hm, w_cyc (finH (one_le_of_two_le hh)) ∉ (mwalk u v hm).support)
    (hm_disj_Q : ∀ u v hm i x, x ∈ (mwalk u v hm).support → x ∉ (Q i).support)
    (hm_disj_self : ∀ u₁ v₁ hm₁ u₂ v₂ hm₂, u₁ ≠ u₂ → u₁ ≠ v₂ →
      ∀ x, x ∈ (mwalk u₁ v₁ hm₁).support → x ∉ (mwalk u₂ v₂ hm₂).support) :
    ∃ W : H.Walk (w_cyc (fin0 (one_le_of_two_le hh))) (w_cyc (finH (one_le_of_two_le hh))),
      W.IsPath ∧
      ∀ x : V, x ∈ W.support ↔
        x = w_cyc (fin0 (one_le_of_two_le hh)) ∨ x = w_cyc (finH (one_le_of_two_le hh)) ∨
        (∃ i : Fin (h - 1), x ∈ (Q i).support) ∨
        (∃ (r : Fin h) (hm : matchAdj (p.getVert (2 * r.val)) (p.getVert (2 * r.val + 1))),
          x ∈ (mwalk _ _ hm).support) := by
  obtain ⟨hp_len, hu_bij, hmatch_step, hchord_step⟩ :=
    hamPath_chord_match_alternation hh hmatch_symm hmatch_uniq hG p hp_path hp_ham
  have hu0 : p.getVert 0 = fin0 (one_le_of_two_le hh) := Walk.getVert_zero p
  have hulast : p.getVert (2 * h - 1) = finH (one_le_of_two_le hh) := by
    rw [← hp_len]; exact Walk.getVert_length p
  let chordIdx : Fin (h - 1) → Fin (h - 1) := fun r =>
    ⟨min (p.getVert (2 * r.val + 1)).val (p.getVert (2 * r.val + 2)).val - 1, by
      have hch := hchord_step r
      have hne : (p.getVert (2 * r.val + 1)).val ≠ (p.getVert (2 * r.val + 2)).val :=
        fun hEq => hch.1 (Fin.ext hEq)
      have hsum := hch.2; have := (p.getVert (2 * r.val + 1)).isLt
      have := (p.getVert (2 * r.val + 2)).isLt; omega⟩
  have hchordIdx_bij : Function.Bijective chordIdx := by
    refine Finite.injective_iff_bijective.mp fun r₁ r₂ hEq => ?_
    have hval := congrArg Fin.val hEq
    dsimp only [chordIdx] at hval
    have hc1 := hchord_step r₁; have hc2 := hchord_step r₂
    set a₁ := p.getVert (2 * r₁.val + 1); set b₁ := p.getVert (2 * r₁.val + 2)
    set a₂ := p.getVert (2 * r₂.val + 1); set b₂ := p.getVert (2 * r₂.val + 2)
    have hsum1 := hc1.2; have hsum2 := hc2.2
    have := a₁.isLt; have := b₁.isLt; have := a₂.isLt; have := b₂.isLt
    have hmem : a₁ = a₂ ∨ a₁ = b₂ := by
      by_cases h1 : a₁.val ≤ b₁.val <;> by_cases h2 : a₂.val ≤ b₂.val
      · left; exact Fin.ext (by omega)
      · right; exact Fin.ext (by omega)
      · right; exact Fin.ext (by omega)
      · left; exact Fin.ext (by omega)
    rcases hmem with h12 | h12
    · have ht := congrArg Fin.val
        (hu_bij.1 (a₁ := ⟨2 * r₁.val + 1, by have := r₁.isLt; omega⟩)
                  (a₂ := ⟨2 * r₂.val + 1, by have := r₂.isLt; omega⟩) h12)
      dsimp only at ht; exact Fin.ext (by omega)
    · have ht := congrArg Fin.val
        (hu_bij.1 (a₁ := ⟨2 * r₁.val + 1, by have := r₁.isLt; omega⟩)
                  (a₂ := ⟨2 * r₂.val + 2, by have := r₂.isLt; omega⟩) h12)
      dsimp only at ht; omega
  have hex_seg := fun k => exists_reflection_segment hh p hmatch_step hchord_step chordIdx
    (fun _ => rfl) w_cyc Q hQ_path msrc mdst mwalk hm_path k
  let segSrc : Fin (2 * h + 1) → V := fun k => (hex_seg k).choose
  let segDst : Fin (2 * h + 1) → V := fun k => (hex_seg k).choose_spec.choose
  let segWalk : ∀ k : Fin (2 * h + 1), H.Walk (segSrc k) (segDst k) :=
    fun k => (hex_seg k).choose_spec.choose_spec.choose
  have hseg_spec := fun k => (hex_seg k).choose_spec.choose_spec.choose_spec
  have hseg_path : ∀ k, (segWalk k).IsPath := fun k => (hseg_spec k).1
  have hseg_0 : ∀ (k : Fin (2 * h + 1)), k.val = 0 →
      segSrc k = w_cyc (fin0 (one_le_of_two_le hh)) ∧
      segDst k = w_cyc (fin0 (one_le_of_two_le hh)) ∧
      ∀ x, x ∈ (segWalk k).support ↔ x = w_cyc (fin0 (one_le_of_two_le hh)) :=
    fun k hk0 => (hseg_spec k).2.1 hk0
  have hseg_last : ∀ (k : Fin (2 * h + 1)), k.val = 2 * h →
      segSrc k = w_cyc (finH (one_le_of_two_le hh)) ∧
      segDst k = w_cyc (finH (one_le_of_two_le hh)) ∧
      ∀ x, x ∈ (segWalk k).support ↔ x = w_cyc (finH (one_le_of_two_le hh)) :=
    fun k hkl => (hseg_spec k).2.2.1 hkl
  have hseg_odd : ∀ (k : Fin (2 * h + 1)) (hko : k.val % 2 = 1),
      segSrc k = msrc _ _ (hmatch_step (finSegOdd k hko)) ∧
      segDst k = mdst _ _ (hmatch_step (finSegOdd k hko)) ∧
      ∀ x, x ∈ (segWalk k).support ↔ x ∈ (mwalk _ _ (hmatch_step (finSegOdd k hko))).support :=
    fun k hko => (hseg_spec k).2.2.2.1 hko
  have hseg_even : ∀ (k : Fin (2 * h + 1)) (hk0 : k.val ≠ 0) (hkl : k.val ≠ 2 * h) (hko : k.val % 2 ≠ 1),
      segSrc k = w_cyc (p.getVert (2 * (finSegEven k hk0 hkl hko).val + 1)) ∧
      segDst k = w_cyc (p.getVert (2 * (finSegEven k hk0 hkl hko).val + 2)) ∧
      ∀ x, x ∈ (segWalk k).support ↔ x ∈ (Q (chordIdx (finSegEven k hk0 hkl hko))).support :=
    fun k hk0 hkl hko => (hseg_spec k).2.2.2.2 hk0 hkl hko
  have hseg_disj : Pairwise (fun k₁ k₂ => ∀ x, x ∈ (segWalk k₁).support → x ∉ (segWalk k₂).support) := by
    intro k₁ k₂ hne x hx1 hx2
    have hval_ne : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h)
    by_cases h10 : k₁.val = 0
    · rw [(hseg_0 k₁ h10).2.2 x] at hx1; subst hx1
      by_cases h20 : k₂.val = 0
      · exact hval_ne (h10.trans h20.symm)
      · by_cases h2l : k₂.val = 2 * h
        · have := congrArg Fin.val (hw_inj ((hseg_last k₂ h2l).2.2 _ |>.mp hx2))
          dsimp [fin0, finH] at this; omega
        · by_cases h2o : k₂.val % 2 = 1
          · exact hm_disj_w0 _ _ _ ((hseg_odd k₂ h2o).2.2 _ |>.mp hx2)
          · exact hQ_not0 _ ((hseg_even k₂ h20 h2l h2o).2.2 _ |>.mp hx2)
    · by_cases h1l : k₁.val = 2 * h
      · rw [(hseg_last k₁ h1l).2.2 x] at hx1; subst hx1
        by_cases h20 : k₂.val = 0
        · have := congrArg Fin.val (hw_inj ((hseg_0 k₂ h20).2.2 _ |>.mp hx2))
          dsimp [fin0, finH] at this; omega
        · by_cases h2l : k₂.val = 2 * h
          · exact hval_ne (h1l.trans h2l.symm)
          · by_cases h2o : k₂.val % 2 = 1
            · exact hm_disj_wh _ _ _ ((hseg_odd k₂ h2o).2.2 _ |>.mp hx2)
            · exact hQ_noth _ ((hseg_even k₂ h20 h2l h2o).2.2 _ |>.mp hx2)
      · by_cases h1o : k₁.val % 2 = 1
        · have hx1' := (hseg_odd k₁ h1o).2.2 x |>.mp hx1
          by_cases h20 : k₂.val = 0
          · rw [(hseg_0 k₂ h20).2.2 x |>.mp hx2] at hx1'; exact hm_disj_w0 _ _ _ hx1'
          · by_cases h2l : k₂.val = 2 * h
            · rw [(hseg_last k₂ h2l).2.2 x |>.mp hx2] at hx1'; exact hm_disj_wh _ _ _ hx1'
            · by_cases h2o : k₂.val % 2 = 1
              · have hne1 : p.getVert (2 * (finSegOdd k₁ h1o).val) ≠
                    p.getVert (2 * (finSegOdd k₂ h2o).val) := fun hEq => by
                  have ht := congrArg Fin.val
                    (hu_bij.1 (a₁ := ⟨2 * (finSegOdd k₁ h1o).val, by have := (finSegOdd k₁ h1o).isLt; omega⟩)
                              (a₂ := ⟨2 * (finSegOdd k₂ h2o).val, by have := (finSegOdd k₂ h2o).isLt; omega⟩) hEq)
                  dsimp [finSegOdd] at ht; omega
                have hne2 : p.getVert (2 * (finSegOdd k₁ h1o).val) ≠
                    p.getVert (2 * (finSegOdd k₂ h2o).val + 1) := fun hEq => by
                  have ht := congrArg Fin.val
                    (hu_bij.1 (a₁ := ⟨2 * (finSegOdd k₁ h1o).val, by have := (finSegOdd k₁ h1o).isLt; omega⟩)
                              (a₂ := ⟨2 * (finSegOdd k₂ h2o).val + 1, by have := (finSegOdd k₂ h2o).isLt; omega⟩) hEq)
                  dsimp [finSegOdd] at ht; omega
                exact hm_disj_self _ _ _ _ _ _ hne1 hne2 x hx1'
                  ((hseg_odd k₂ h2o).2.2 x |>.mp hx2)
              · exact hm_disj_Q _ _ _ _ x hx1' ((hseg_even k₂ h20 h2l h2o).2.2 x |>.mp hx2)
        · have hx1' := (hseg_even k₁ h10 h1l h1o).2.2 x |>.mp hx1
          by_cases h20 : k₂.val = 0
          · rw [(hseg_0 k₂ h20).2.2 x |>.mp hx2] at hx1'; exact hQ_not0 _ hx1'
          · by_cases h2l : k₂.val = 2 * h
            · rw [(hseg_last k₂ h2l).2.2 x |>.mp hx2] at hx1'; exact hQ_noth _ hx1'
            · by_cases h2o : k₂.val % 2 = 1
              · exact hm_disj_Q _ _ _ _ x ((hseg_odd k₂ h2o).2.2 x |>.mp hx2) hx1'
              · have hr_ne : finSegEven k₁ h10 h1l h1o ≠ finSegEven k₂ h20 h2l h2o := fun hEq => by
                  have := congrArg Fin.val hEq; dsimp [finSegEven] at this; omega
                exact hQ_disj (fun h => hr_ne (hchordIdx_bij.1 h)) x hx1'
                  ((hseg_even k₂ h20 h2l h2o).2.2 x |>.mp hx2)
  have hseg_adj : ∀ (i : ℕ) (hi : i + 1 < 2 * h + 1),
      H.Adj (segDst ⟨i, by omega⟩) (segSrc ⟨i + 1, hi⟩) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      have h1o : (⟨1, hi⟩ : Fin (2 * h + 1)).val % 2 = 1 := rfl
      rw [(hseg_0 ⟨0, by omega⟩ rfl).2.1, (hseg_odd ⟨1, hi⟩ h1o).1, ← hu0]
      have h0 : p.getVert (2 * (finSegOdd ⟨1, hi⟩ h1o).val) = p.getVert 0 := by
        dsimp [finSegOdd]
      rw [← h0]
      exact hm_adj_l _ _ (hmatch_step (finSegOdd ⟨1, hi⟩ h1o))
    · by_cases hlast : i + 1 = 2 * h
      · have hio : (⟨i, by omega⟩ : Fin (2 * h + 1)).val % 2 = 1 := by dsimp; omega
        rw [(hseg_odd ⟨i, by omega⟩ hio).2.1, (hseg_last ⟨i + 1, hi⟩ hlast).1, ← hulast]
        have heq : 2 * (finSegOdd ⟨i, by omega⟩ hio).val + 1 = 2 * h - 1 := by
          dsimp [finSegOdd]; omega
        rw [← heq]; exact hm_adj_r _ _ (hmatch_step _)
      · by_cases hio : i % 2 = 1
        · have hio' : (⟨i, by omega⟩ : Fin (2 * h + 1)).val % 2 = 1 := hio
          have hi1_0 : (⟨i + 1, hi⟩ : Fin (2 * h + 1)).val ≠ 0 := by dsimp; omega
          have hi1_l : (⟨i + 1, hi⟩ : Fin (2 * h + 1)).val ≠ 2 * h := hlast
          have hi1_o : (⟨i + 1, hi⟩ : Fin (2 * h + 1)).val % 2 ≠ 1 := by dsimp; omega
          rw [(hseg_odd ⟨i, by omega⟩ hio').2.1, (hseg_even ⟨i + 1, hi⟩ hi1_0 hi1_l hi1_o).1]
          have heq : 2 * (finSegOdd ⟨i, by omega⟩ hio').val + 1 =
              2 * (finSegEven ⟨i + 1, hi⟩ hi1_0 hi1_l hi1_o).val + 1 := by
            dsimp [finSegOdd, finSegEven]; omega
          rw [← heq]; exact hm_adj_r _ _ (hmatch_step _)
        · have hi_0 : (⟨i, by omega⟩ : Fin (2 * h + 1)).val ≠ 0 := hi0
          have hi_l : (⟨i, by omega⟩ : Fin (2 * h + 1)).val ≠ 2 * h := by dsimp; omega
          have hi_o : (⟨i, by omega⟩ : Fin (2 * h + 1)).val % 2 ≠ 1 := hio
          have hi1_o : (⟨i + 1, hi⟩ : Fin (2 * h + 1)).val % 2 = 1 := by dsimp; omega
          rw [(hseg_even ⟨i, by omega⟩ hi_0 hi_l hi_o).2.1, (hseg_odd ⟨i + 1, hi⟩ hi1_o).1]
          have heq : 2 * (finSegEven ⟨i, by omega⟩ hi_0 hi_l hi_o).val + 2 =
              2 * (finSegOdd ⟨i + 1, hi⟩ hi1_o).val := by
            dsimp [finSegOdd, finSegEven]; omega
          rw [heq]; exact hm_adj_l _ _ (hmatch_step _)
  obtain ⟨W₀, hW₀_path, hW₀_supp⟩ :=
    glueDisjointPaths (2 * h + 1) (by omega) segSrc segDst segWalk hseg_path hseg_disj hseg_adj
  have hsrc0 : segSrc ⟨0, by omega⟩ = w_cyc (fin0 (one_le_of_two_le hh)) :=
    (hseg_0 ⟨0, by omega⟩ rfl).1
  have hdstlast : segDst ⟨2 * h + 1 - 1, by omega⟩ = w_cyc (finH (one_le_of_two_le hh)) :=
    (hseg_last ⟨2 * h + 1 - 1, by omega⟩ rfl).2.1
  refine ⟨W₀.copy hsrc0 hdstlast, isPath_copy_of_isPath hW₀_path hsrc0 hdstlast, fun x => ?_⟩
  rw [Walk.support_copy, hW₀_supp x]
  constructor
  · rintro ⟨k, hk⟩
    by_cases hk0 : k.val = 0
    · exact Or.inl ((hseg_0 k hk0).2.2 x |>.mp hk)
    · by_cases hkl : k.val = 2 * h
      · exact Or.inr (Or.inl ((hseg_last k hkl).2.2 x |>.mp hk))
      · by_cases hko : k.val % 2 = 1
        · exact Or.inr (Or.inr (Or.inr
            ⟨finSegOdd k hko, hmatch_step _, (hseg_odd k hko).2.2 x |>.mp hk⟩))
        · exact Or.inr (Or.inr (Or.inl
            ⟨chordIdx (finSegEven k hk0 hkl hko), (hseg_even k hk0 hkl hko).2.2 x |>.mp hk⟩))
  · rintro (rfl | rfl | ⟨i, hi⟩ | ⟨r, hm, hxr⟩)
    · exact ⟨⟨0, by omega⟩, (hseg_0 ⟨0, by omega⟩ rfl).2.2 _ |>.mpr rfl⟩
    · exact ⟨⟨2 * h, by omega⟩, (hseg_last ⟨2 * h, by omega⟩ rfl).2.2 _ |>.mpr rfl⟩
    · obtain ⟨r, hr⟩ := hchordIdx_bij.2 i
      let k : Fin (2 * h + 1) := ⟨2 * r.val + 2, by have := r.isLt; omega⟩
      have hk0 : k.val ≠ 0 := by dsimp [k]; omega
      have hkl : k.val ≠ 2 * h := by have := r.isLt; dsimp [k]; omega
      have hko : k.val % 2 ≠ 1 := by dsimp [k]; omega
      refine ⟨k, (hseg_even k hk0 hkl hko).2.2 x |>.mpr ?_⟩
      have hidx : finSegEven k hk0 hkl hko = r := Fin.ext (by dsimp [finSegEven, k]; omega)
      rw [hidx, hr]; exact hi
    · let k : Fin (2 * h + 1) := ⟨2 * r.val + 1, by have := r.isLt; omega⟩
      have hko : k.val % 2 = 1 := by dsimp [k]; omega
      refine ⟨k, (hseg_odd k hko).2.2 x |>.mpr ?_⟩
      have hkr : finSegOdd k hko = r := Fin.ext (by dsimp [finSegOdd, k]; omega)
      rw [hkr]; exact hxr

/-! ### 4. Matching Helpers and Main Paths for `h ≥ 2` -/

private lemma evenMatchAdj_symm {h : ℕ} {a b : Fin (2 * h)} (hm : evenMatchAdj h a b) :
    evenMatchAdj h b a :=
  hm.elim Or.inr Or.inl

private lemma evenMatchAdj_uniq {h : ℕ} {a b₁ b₂ : Fin (2 * h)}
    (h1 : evenMatchAdj h a b₁) (h2 : evenMatchAdj h a b₂) : b₁ = b₂ := by
  rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> exact Fin.ext (by omega)

private lemma evenMatchAdj_min_lt {h : ℕ} {a b : Fin (2 * h)} (hm : evenMatchAdj h a b) :
    min a.val b.val < 2 * h - 1 := by
  rcases hm with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma exists_single_evenMatch_walk {V ι : Type*} {H : SimpleGraph V} {Istar : Finset V}
    {h : ℕ} {q_cyc : Fin (2 * h + 1) → ι} {w_cyc : Fin (2 * h) → {v : V // v ∈ Istar}}
    {π : {v : V // v ∈ Istar} → ι → V}
    (hπ_mid_l : ∀ k : Fin (2 * h - 1),
      H.Adj (w_cyc (finMidL k)).1 (π (w_cyc (finMidL k)) (q_cyc (finMidQ k))))
    (hπ_mid_r : ∀ k : Fin (2 * h - 1),
      H.Adj (w_cyc (finMidR k)).1 (π (w_cyc (finMidR k)) (q_cyc (finMidQ k))))
    (Γ_mid : ∀ k : Fin (2 * h - 1),
      H.Walk (π (w_cyc (finMidL k)) (q_cyc (finMidQ k)))
             (π (w_cyc (finMidR k)) (q_cyc (finMidQ k))))
    (hΓm_path : ∀ k, (Γ_mid k).IsPath)
    (a b : Fin (2 * h)) (hm : evenMatchAdj h a b) :
    ∃ (s d : V) (W : H.Walk s d),
      W.IsPath ∧ H.Adj (w_cyc a).1 s ∧ H.Adj d (w_cyc b).1 ∧
      ∀ x, x ∈ W.support ↔ x ∈ (Γ_mid ⟨min a.val b.val, evenMatchAdj_min_lt hm⟩).support := by
  set k : Fin (2 * h - 1) := ⟨min a.val b.val, evenMatchAdj_min_lt hm⟩
  by_cases ha : a.val % 2 = 0
  · have hb : b.val = a.val + 1 := by rcases hm with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have h1 : finMidL k = a := Fin.ext (by dsimp [finMidL, k]; omega)
    have h2 : finMidR k = b := Fin.ext (by dsimp [finMidR, k]; omega)
    exact ⟨_, _, Γ_mid k, hΓm_path k, h1 ▸ hπ_mid_l k, h2 ▸ (hπ_mid_r k).symm, fun _ => Iff.rfl⟩
  · have ha' : a.val = b.val + 1 := by rcases hm with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have h1 : finMidR k = a := Fin.ext (by dsimp [finMidR, k]; omega)
    have h2 : finMidL k = b := Fin.ext (by dsimp [finMidL, k]; omega)
    exact ⟨_, _, (Γ_mid k).reverse, (hΓm_path k).reverse,
      h1 ▸ hπ_mid_r k, h2 ▸ (hπ_mid_l k).symm, fun x => by simp⟩

/-- Helper for Lemma 4.2 (`h ≥ 2`): lift `reflectionGraphBase h` Hamiltonian path to `P_main^-`. -/
private lemma hybrid_switch_main_base {V ι : Type*} [DecidableEq V]
    {H : SimpleGraph V} {Istar U_route : Finset V}
    (hdisj_IU : Disjoint Istar U_route)
    {J : ι → Finset V} (hJ_sub : ∀ q : ι, J q ⊆ U_route)
    (hJ_disj : Pairwise (fun q₁ q₂ : ι => Disjoint (J q₁) (J q₂)))
    {h : ℕ} (hh2 : 2 ≤ h)
    {q_cyc : Fin (2 * h + 1) → ι} (hq_inj : Function.Injective q_cyc)
    {w_cyc : Fin (2 * h) → {v : V // v ∈ Istar}}
    (hw_val_inj : Function.Injective (fun i => (w_cyc i).1))
    {π : {v : V // v ∈ Istar} → ι → V}
    (hπ_mid_l : ∀ k : Fin (2 * h - 1),
      H.Adj (w_cyc (finMidL k)).1 (π (w_cyc (finMidL k)) (q_cyc (finMidQ k))))
    (hπ_mid_r : ∀ k : Fin (2 * h - 1),
      H.Adj (w_cyc (finMidR k)).1 (π (w_cyc (finMidR k)) (q_cyc (finMidQ k))))
    (Γ_mid : ∀ k : Fin (2 * h - 1),
      H.Walk (π (w_cyc (finMidL k)) (q_cyc (finMidQ k)))
             (π (w_cyc (finMidR k)) (q_cyc (finMidQ k))))
    (hΓm_path : ∀ k, (Γ_mid k).IsPath)
    (hΓm_mem : ∀ k z, z ∈ (Γ_mid k).support → z ∈ J (q_cyc (finMidQ k)))
    (Q : ∀ i : Fin (h - 1), H.Walk (w_cyc (finChordL i)).1 (w_cyc (finChordR i)).1)
    (hQ_path : ∀ i, (Q i).IsPath)
    (hQ_disj : Pairwise (fun i j => ∀ x, x ∈ (Q i).support → x ∉ (Q j).support))
    (hQ_not_w0 : ∀ i, (w_cyc (fin0 (one_le_of_two_le hh2))).1 ∉ (Q i).support)
    (hQ_not_wh : ∀ i, (w_cyc (finH (one_le_of_two_le hh2))).1 ∉ (Q i).support)
    (hQ_not_qcyc : ∀ i (j : Fin (2 * h + 1)) x, x ∈ (Q i).support → x ∉ J (q_cyc j)) :
    ∃ P_minus : H.Walk (w_cyc (fin0 (one_le_of_two_le hh2))).1
                       (w_cyc (finH (one_le_of_two_le hh2))).1,
      P_minus.IsPath ∧
      ∀ x : V, x ∈ P_minus.support ↔
        x = (w_cyc (fin0 (one_le_of_two_le hh2))).1 ∨
        x = (w_cyc (finH (one_le_of_two_le hh2))).1 ∨
        (∃ i : Fin (h - 1), x ∈ (Q i).support) ∨
        (∃ j : Fin h, x ∈ (Γ_mid (finEvenMid j)).support) := by
  obtain ⟨⟨p_base, hp_base_path, hp_base_ham⟩, _⟩ := reflectionSwitch_paths hh2
  have hex := fun a b hm => exists_single_evenMatch_walk hπ_mid_l hπ_mid_r Γ_mid hΓm_path a b hm
  let evenSrc := fun a b hm => (hex a b hm).choose
  let evenDst := fun a b hm => (hex a b hm).choose_spec.choose
  let evenWalk := fun a b hm => (hex a b hm).choose_spec.choose_spec.choose
  have heven_spec := fun a b hm => (hex a b hm).choose_spec.choose_spec.choose_spec
  have heven_mem_J : ∀ a b hm x, x ∈ (evenWalk a b hm).support →
      x ∈ J (q_cyc (finMidQ ⟨min a.val b.val, evenMatchAdj_min_lt hm⟩)) :=
    fun a b hm x hx => hΓm_mem _ x ((heven_spec a b hm).2.2.2 x |>.mp hx)
  obtain ⟨P_minus, hPm_path, hPm_supp⟩ :=
    glue_reflection_switch_path hh2 (fun _ _ => evenMatchAdj_symm) (fun _ _ _ => evenMatchAdj_uniq)
      (G := reflectionGraphBase h) (fun _ _ => Iff.rfl) p_base hp_base_path hp_base_ham
      (fun i => (w_cyc i).1) hw_val_inj Q hQ_path hQ_disj hQ_not_w0 hQ_not_wh
      evenSrc evenDst evenWalk
      (fun a b hm => (heven_spec a b hm).1)
      (fun a b hm => (heven_spec a b hm).2.1)
      (fun a b hm => (heven_spec a b hm).2.2.1)
      (fun a b hm hx => Finset.disjoint_left.mp hdisj_IU (w_cyc _).2
        (hJ_sub _ (heven_mem_J a b hm _ hx)))
      (fun a b hm hx => Finset.disjoint_left.mp hdisj_IU (w_cyc _).2
        (hJ_sub _ (heven_mem_J a b hm _ hx)))
      (fun a b hm i x hxm hxQ => hQ_not_qcyc i _ x hxQ (heven_mem_J a b hm x hxm))
      (fun a₁ b₁ hm₁ a₂ b₂ hm₂ hne1 hne2 x hx1 hx2 => by
        have hmin_ne : min a₁.val b₁.val ≠ min a₂.val b₂.val := by
          have h1 : a₁.val ≠ a₂.val := fun h => hne1 (Fin.ext h)
          have h2 : a₁.val ≠ b₂.val := fun h => hne2 (Fin.ext h)
          rcases hm₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hm₂ with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        have hqne : q_cyc (finMidQ ⟨min a₁.val b₁.val, evenMatchAdj_min_lt hm₁⟩) ≠
            q_cyc (finMidQ ⟨min a₂.val b₂.val, evenMatchAdj_min_lt hm₂⟩) := fun hEq => by
          have := congrArg Fin.val (hq_inj hEq); dsimp [finMidQ] at this; omega
        exact Finset.disjoint_left.mp (hJ_disj hqne)
          (heven_mem_J a₁ b₁ hm₁ x hx1) (heven_mem_J a₂ b₂ hm₂ x hx2))
  obtain ⟨_, hu_base_bij, hbase_match, _⟩ :=
    hamPath_chord_match_alternation hh2 (fun _ _ => evenMatchAdj_symm)
      (fun _ _ _ => evenMatchAdj_uniq) (G := reflectionGraphBase h) (fun _ _ => Iff.rfl)
      p_base hp_base_path hp_base_ham
  refine ⟨P_minus, hPm_path, fun x => ?_⟩
  rw [hPm_supp x]
  constructor
  · rintro (h0 | hh' | hQ' | ⟨r, hm, hxr⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inl hh')
    · exact Or.inr (Or.inr (Or.inl hQ'))
    · right; right; right
      set m := min (p_base.getVert (2 * r.val)).val (p_base.getVert (2 * r.val + 1)).val
      have hm_lt : m < 2 * h - 1 := evenMatchAdj_min_lt hm
      have hm_even : m % 2 = 0 := by rcases hm with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      refine ⟨⟨m / 2, by omega⟩, ?_⟩
      have hx' := (heven_spec _ _ hm).2.2.2 x |>.mp hxr
      have hidx : finEvenMid ⟨m / 2, by omega⟩ = ⟨m, hm_lt⟩ := Fin.ext (by dsimp [finEvenMid]; omega)
      rwa [hidx]
  · rintro (h0 | hh' | hQ' | ⟨j, hj⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inl hh')
    · exact Or.inr (Or.inr (Or.inl hQ'))
    · right; right; right
      obtain ⟨t, ht⟩ := hu_base_bij.2 ⟨2 * j.val, by have := j.isLt; omega⟩
      let r : Fin h := ⟨t.val / 2, by have := t.isLt; omega⟩
      have hm := hbase_match r
      refine ⟨r, hm, (heven_spec _ _ hm).2.2.2 x |>.mpr ?_⟩
      have hmin_eq : min (p_base.getVert (2 * r.val)).val
          (p_base.getVert (2 * r.val + 1)).val = 2 * j.val := by
        by_cases hte : t.val % 2 = 0
        · have hval : (p_base.getVert (2 * r.val)).val = 2 * j.val := by
            rw [show 2 * r.val = t.val by dsimp [r]; omega]; exact congrArg Fin.val ht
          rcases hm with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · have hval : (p_base.getVert (2 * r.val + 1)).val = 2 * j.val := by
            rw [show 2 * r.val + 1 = t.val by dsimp [r]; omega]; exact congrArg Fin.val ht
          rcases hm with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hidx : (⟨min (p_base.getVert (2 * r.val)).val (p_base.getVert (2 * r.val + 1)).val,
          evenMatchAdj_min_lt hm⟩ : Fin (2 * h - 1)) = finEvenMid j :=
        Fin.ext (by dsimp [finEvenMid]; exact hmin_eq)
      rwa [hidx]

private lemma oddMatchAdj_symm {h : ℕ} {a b : Fin (2 * h)} (hm : oddMatchAdj h a b) :
    oddMatchAdj h b a := by
  rcases hm with h1 | h2 | h3 | h4
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr (Or.inr h3))
  · exact Or.inr (Or.inr (Or.inl h4))

private lemma oddMatchAdj_zero_left {h : ℕ} {a b : Fin (2 * h)}
    (hm : oddMatchAdj h a b) (ha0 : a.val = 0) : b.val = 2 * h - 1 := by
  rcases hm with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma oddMatchAdj_zero_right {h : ℕ} {a b : Fin (2 * h)}
    (hm : oddMatchAdj h a b) (hb0 : b.val = 0) : a.val = 2 * h - 1 :=
  oddMatchAdj_zero_left (oddMatchAdj_symm hm) hb0

private lemma oddMatchAdj_mid_bounds {h : ℕ} (hh2 : 2 ≤ h) {a b : Fin (2 * h)}
    (hm : oddMatchAdj h a b) (ha0 : a.val ≠ 0) (hb0 : b.val ≠ 0) :
    1 ≤ min a.val b.val ∧ min a.val b.val < 2 * h - 1 ∧ min a.val b.val % 2 = 1 := by
  rcases hm with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma oddMatchAdj_mid_odd {h : ℕ} {a b : Fin (2 * h)}
    (hm : oddMatchAdj h a b) (hb0 : b.val ≠ 0) (ha : a.val % 2 = 1) :
    b.val = a.val + 1 := by
  rcases hm with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma oddMatchAdj_mid_even {h : ℕ} {a b : Fin (2 * h)}
    (hm : oddMatchAdj h a b) (ha0 : a.val ≠ 0) (hb0 : b.val ≠ 0) (ha : a.val % 2 ≠ 1) :
    a.val = b.val + 1 := by
  rcases hm with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma oddMatchAdj_uniq {h : ℕ} (hh2 : 2 ≤ h) {a b₁ b₂ : Fin (2 * h)}
    (h1 : oddMatchAdj h a b₁) (h2 : oddMatchAdj h a b₂) : b₁ = b₂ := by
  by_cases ha0 : a.val = 0
  · exact Fin.ext ((oddMatchAdj_zero_left h1 ha0).trans (oddMatchAdj_zero_left h2 ha0).symm)
  · by_cases hb10 : b₁.val = 0
    · have haL := oddMatchAdj_zero_right h1 hb10
      by_cases hb20 : b₂.val = 0
      · exact Fin.ext (hb10.trans hb20.symm)
      · have := oddMatchAdj_mid_odd h2 hb20 (by omega); omega
    · by_cases hb20 : b₂.val = 0
      · have haL := oddMatchAdj_zero_right h2 hb20
        have := oddMatchAdj_mid_odd h1 hb10 (by omega); omega
      · by_cases ha : a.val % 2 = 1
        · have := oddMatchAdj_mid_odd h1 hb10 ha
          have := oddMatchAdj_mid_odd h2 hb20 ha
          exact Fin.ext (by omega)
        · have := oddMatchAdj_mid_even h1 ha0 hb10 ha
          have := oddMatchAdj_mid_even h2 ha0 hb20 ha
          exact Fin.ext (by omega)

private lemma oddMatchAdj_not_both_zero {h : ℕ}
    {a₁ b₁ a₂ b₂ : Fin (2 * h)}
    (hm₁ : oddMatchAdj h a₁ b₁) (hm₂ : oddMatchAdj h a₂ b₂)
    (hne1 : a₁ ≠ a₂) (hne2 : a₁ ≠ b₂)
    (h01 : a₁.val = 0 ∨ b₁.val = 0) (h02 : a₂.val = 0 ∨ b₂.val = 0) : False := by
  rcases h01 with ha1 | hb1 <;> rcases h02 with ha2 | hb2
  · exact hne1 (Fin.ext (ha1.trans ha2.symm))
  · exact hne2 (Fin.ext (ha1.trans hb2.symm))
  · exact hne2 (Fin.ext ((oddMatchAdj_zero_right hm₁ hb1).trans (oddMatchAdj_zero_left hm₂ ha2).symm))
  · exact hne1 (Fin.ext ((oddMatchAdj_zero_right hm₁ hb1).trans (oddMatchAdj_zero_right hm₂ hb2).symm))

private lemma oddMatchAdj_mid_min_ne {h : ℕ}
    {a₁ b₁ a₂ b₂ : Fin (2 * h)}
    (hm₁ : oddMatchAdj h a₁ b₁) (hm₂ : oddMatchAdj h a₂ b₂)
    (hne1 : a₁ ≠ a₂) (hne2 : a₁ ≠ b₂)
    (ha1 : a₁.val ≠ 0) (hb1 : b₁.val ≠ 0) (ha2 : a₂.val ≠ 0) (hb2 : b₂.val ≠ 0) :
    min a₁.val b₁.val ≠ min a₂.val b₂.val := by
  have h1v : a₁.val ≠ a₂.val := fun h => hne1 (Fin.ext h)
  have h2v : a₁.val ≠ b₂.val := fun h => hne2 (Fin.ext h)
  by_cases ho1 : a₁.val % 2 = 1 <;> by_cases ho2 : a₂.val % 2 = 1
  · have := oddMatchAdj_mid_odd hm₁ hb1 ho1; have := oddMatchAdj_mid_odd hm₂ hb2 ho2; omega
  · have := oddMatchAdj_mid_odd hm₁ hb1 ho1; have := oddMatchAdj_mid_even hm₂ ha2 hb2 ho2; omega
  · have := oddMatchAdj_mid_even hm₁ ha1 hb1 ho1; have := oddMatchAdj_mid_odd hm₂ hb2 ho2; omega
  · have := oddMatchAdj_mid_even hm₁ ha1 hb1 ho1; have := oddMatchAdj_mid_even hm₂ ha2 hb2 ho2; omega

/-- Construct a single odd-matching walk `(a, b)` without nested `dite` or `Walk.copy`. -/
private lemma exists_single_oddMatch_walk {V ι : Type*} {H : SimpleGraph V} {Istar : Finset V}
    {h : ℕ} (hh2 : 2 ≤ h)
    {q_cyc : Fin (2 * h + 1) → ι} {w_cyc : Fin (2 * h) → {v : V // v ∈ Istar}}
    {π : {v : V // v ∈ Istar} → ι → V}
    (hπ_w0_q0 : H.Adj (w_cyc (fin0 (one_le_of_two_le hh2))).1
      (π (w_cyc (fin0 (one_le_of_two_le hh2))) (q_cyc (finQ0 h))))
    (hπ_wlast_qlast : H.Adj (w_cyc (finLast (one_le_of_two_le hh2))).1
      (π (w_cyc (finLast (one_le_of_two_le hh2))) (q_cyc (finQLast h))))
    (hπ_mid_l : ∀ k : Fin (2 * h - 1),
      H.Adj (w_cyc (finMidL k)).1 (π (w_cyc (finMidL k)) (q_cyc (finMidQ k))))
    (hπ_mid_r : ∀ k : Fin (2 * h - 1),
      H.Adj (w_cyc (finMidR k)).1 (π (w_cyc (finMidR k)) (q_cyc (finMidQ k))))
    (B_w : H.Walk (π (w_cyc (fin0 (one_le_of_two_le hh2))) (q_cyc (finQ0 h)))
                  (π (w_cyc (finLast (one_le_of_two_le hh2))) (q_cyc (finQLast h))))
    (hBw_path : B_w.IsPath)
    (Γ_mid : ∀ k : Fin (2 * h - 1),
      H.Walk (π (w_cyc (finMidL k)) (q_cyc (finMidQ k)))
             (π (w_cyc (finMidR k)) (q_cyc (finMidQ k))))
    (hΓm_path : ∀ k, (Γ_mid k).IsPath)
    (a b : Fin (2 * h)) (hm : oddMatchAdj h a b) :
    ∃ (s d : V) (W : H.Walk s d),
      W.IsPath ∧ H.Adj (w_cyc a).1 s ∧ H.Adj d (w_cyc b).1 ∧
      ((a.val = 0 ∨ b.val = 0) → ∀ x, x ∈ W.support ↔ x ∈ B_w.support) ∧
      (∀ (ha0 : a.val ≠ 0) (hb0 : b.val ≠ 0) x,
        x ∈ W.support ↔
          x ∈ (Γ_mid ⟨min a.val b.val, (oddMatchAdj_mid_bounds hh2 hm ha0 hb0).2.1⟩).support) := by
  by_cases ha0 : a.val = 0
  · have hbL : b.val = 2 * h - 1 := oddMatchAdj_zero_left hm ha0
    have h1 : fin0 (one_le_of_two_le hh2) = a := Fin.ext ha0.symm
    have h2 : finLast (one_le_of_two_le hh2) = b := Fin.ext hbL.symm
    exact ⟨_, _, B_w, hBw_path, h1 ▸ hπ_w0_q0, h2 ▸ hπ_wlast_qlast.symm,
      fun _ _ => Iff.rfl, fun h _ _ => (h ha0).elim⟩
  · by_cases hb0 : b.val = 0
    · have haL : a.val = 2 * h - 1 := oddMatchAdj_zero_right hm hb0
      have h1 : finLast (one_le_of_two_le hh2) = a := Fin.ext haL.symm
      have h2 : fin0 (one_le_of_two_le hh2) = b := Fin.ext hb0.symm
      exact ⟨_, _, B_w.reverse, hBw_path.reverse, h1 ▸ hπ_wlast_qlast, h2 ▸ hπ_w0_q0.symm,
        fun _ x => by simp, fun _ h _ => (h hb0).elim⟩
    · set k : Fin (2 * h - 1) := ⟨min a.val b.val, (oddMatchAdj_mid_bounds hh2 hm ha0 hb0).2.1⟩
      by_cases ha : a.val % 2 = 1
      · have hb := oddMatchAdj_mid_odd hm hb0 ha
        have h1 : finMidL k = a := Fin.ext (by dsimp [finMidL, k]; omega)
        have h2 : finMidR k = b := Fin.ext (by dsimp [finMidR, k]; omega)
        exact ⟨_, _, Γ_mid k, hΓm_path k, h1 ▸ hπ_mid_l k, h2 ▸ (hπ_mid_r k).symm,
          fun h0 => (h0.elim ha0 hb0).elim, fun _ _ _ => Iff.rfl⟩
      · have ha' := oddMatchAdj_mid_even hm ha0 hb0 ha
        have h1 : finMidR k = a := Fin.ext (by dsimp [finMidR, k]; omega)
        have h2 : finMidL k = b := Fin.ext (by dsimp [finMidL, k]; omega)
        exact ⟨_, _, (Γ_mid k).reverse, (hΓm_path k).reverse, h1 ▸ hπ_mid_r k, h2 ▸ (hπ_mid_l k).symm,
          fun h0 => (h0.elim ha0 hb0).elim, fun _ _ x => by simp [k]⟩

/-- Helper for Lemma 4.2 (`h ≥ 2`): lift `reflectionGraphAbs h` Hamiltonian path to `P_main^+`. -/
private lemma hybrid_switch_main_abs {V ι : Type*} [DecidableEq V]
    {H : SimpleGraph V} {Istar U_route : Finset V}
    (hdisj_IU : Disjoint Istar U_route)
    {J : ι → Finset V} (hJ_sub : ∀ q : ι, J q ⊆ U_route)
    (hJ_disj : Pairwise (fun q₁ q₂ : ι => Disjoint (J q₁) (J q₂)))
    {h : ℕ} (hh2 : 2 ≤ h) {w : {v : V // v ∈ Istar}}
    {q_cyc : Fin (2 * h + 1) → ι} (hq_inj : Function.Injective q_cyc)
    {w_cyc : Fin (2 * h) → {v : V // v ∈ Istar}}
    (hw_val_inj : Function.Injective (fun i => (w_cyc i).1))
    (hw_cyc_ne_w : ∀ i, (w_cyc i).1 ≠ w.1)
    {π : {v : V // v ∈ Istar} → ι → V}
    (hπ_w0_q0 : H.Adj (w_cyc (fin0 (one_le_of_two_le hh2))).1
      (π (w_cyc (fin0 (one_le_of_two_le hh2))) (q_cyc (finQ0 h))))
    (hπ_wlast_qlast : H.Adj (w_cyc (finLast (one_le_of_two_le hh2))).1
      (π (w_cyc (finLast (one_le_of_two_le hh2))) (q_cyc (finQLast h))))
    (hπ_mid_l : ∀ k : Fin (2 * h - 1),
      H.Adj (w_cyc (finMidL k)).1 (π (w_cyc (finMidL k)) (q_cyc (finMidQ k))))
    (hπ_mid_r : ∀ k : Fin (2 * h - 1),
      H.Adj (w_cyc (finMidR k)).1 (π (w_cyc (finMidR k)) (q_cyc (finMidQ k))))
    (B_w : H.Walk (π (w_cyc (fin0 (one_le_of_two_le hh2))) (q_cyc (finQ0 h)))
                  (π (w_cyc (finLast (one_le_of_two_le hh2))) (q_cyc (finQLast h))))
    (hBw_path : B_w.IsPath)
    (hBw_mem : ∀ x, x ∈ B_w.support →
      x ∈ J (q_cyc (finQ0 h)) ∨ x = w.1 ∨ x ∈ J (q_cyc (finQLast h)))
    (Γ_mid : ∀ k : Fin (2 * h - 1),
      H.Walk (π (w_cyc (finMidL k)) (q_cyc (finMidQ k)))
             (π (w_cyc (finMidR k)) (q_cyc (finMidQ k))))
    (hΓm_path : ∀ k, (Γ_mid k).IsPath)
    (hΓm_mem : ∀ k z, z ∈ (Γ_mid k).support → z ∈ J (q_cyc (finMidQ k)))
    (Q : ∀ i : Fin (h - 1), H.Walk (w_cyc (finChordL i)).1 (w_cyc (finChordR i)).1)
    (hQ_path : ∀ i, (Q i).IsPath)
    (hQ_disj : Pairwise (fun i j => ∀ x, x ∈ (Q i).support → x ∉ (Q j).support))
    (hQ_not_w : ∀ i, w.1 ∉ (Q i).support)
    (hQ_not_w0 : ∀ i, (w_cyc (fin0 (one_le_of_two_le hh2))).1 ∉ (Q i).support)
    (hQ_not_wh : ∀ i, (w_cyc (finH (one_le_of_two_le hh2))).1 ∉ (Q i).support)
    (hQ_not_qcyc : ∀ i (j : Fin (2 * h + 1)) x, x ∈ (Q i).support → x ∉ J (q_cyc j)) :
    ∃ P_plus : H.Walk (w_cyc (fin0 (one_le_of_two_le hh2))).1
                      (w_cyc (finH (one_le_of_two_le hh2))).1,
      P_plus.IsPath ∧
      ∀ x : V, x ∈ P_plus.support ↔
        x = (w_cyc (fin0 (one_le_of_two_le hh2))).1 ∨
        x = (w_cyc (finH (one_le_of_two_le hh2))).1 ∨
        (∃ i : Fin (h - 1), x ∈ (Q i).support) ∨
        x ∈ B_w.support ∨
        (∃ j : Fin (h - 1), x ∈ (Γ_mid (finOddMid j)).support) := by
  obtain ⟨_, ⟨p_abs, hp_abs_path, hp_abs_ham⟩⟩ := reflectionSwitch_paths hh2
  have hex := fun a b hm => exists_single_oddMatch_walk hh2 hπ_w0_q0 hπ_wlast_qlast
    hπ_mid_l hπ_mid_r B_w hBw_path Γ_mid hΓm_path a b hm
  let oddSrc := fun a b hm => (hex a b hm).choose
  let oddDst := fun a b hm => (hex a b hm).choose_spec.choose
  let oddWalk := fun a b hm => (hex a b hm).choose_spec.choose_spec.choose
  have hodd_spec := fun a b hm => (hex a b hm).choose_spec.choose_spec.choose_spec
  have hodd_mem : ∀ a b hm x, x ∈ (oddWalk a b hm).support →
      ((a.val = 0 ∨ b.val = 0) ∧
        (x ∈ J (q_cyc (finQ0 h)) ∨ x = w.1 ∨ x ∈ J (q_cyc (finQLast h)))) ∨
      (∃ (ha0 : a.val ≠ 0) (hb0 : b.val ≠ 0),
        x ∈ J (q_cyc (finMidQ ⟨min a.val b.val,
          (oddMatchAdj_mid_bounds hh2 hm ha0 hb0).2.1⟩))) := by
    intro a b hm x hx
    by_cases h0 : a.val = 0 ∨ b.val = 0
    · exact Or.inl ⟨h0, hBw_mem x ((hodd_spec a b hm).2.2.2.1 h0 x |>.mp hx)⟩
    · rcases not_or.mp h0 with ⟨ha0, hb0⟩
      exact Or.inr ⟨ha0, hb0, hΓm_mem _ x ((hodd_spec a b hm).2.2.2.2 ha0 hb0 x |>.mp hx)⟩
  have hdisj_self : ∀ a₁ b₁ hm₁ a₂ b₂ hm₂, a₁ ≠ a₂ → a₁ ≠ b₂ →
      ∀ x, x ∈ (oddWalk a₁ b₁ hm₁).support → x ∉ (oddWalk a₂ b₂ hm₂).support := by
    intro a₁ b₁ hm₁ a₂ b₂ hm₂ hne1 hne2 x hx1 hx2
    rcases hodd_mem a₁ b₁ hm₁ x hx1 with ⟨h01, hc1⟩ | ⟨ha1, hb1, hJ1⟩ <;>
      rcases hodd_mem a₂ b₂ hm₂ x hx2 with ⟨h02, hc2⟩ | ⟨ha2, hb2, hJ2⟩
    · exact oddMatchAdj_not_both_zero hm₁ hm₂ hne1 hne2 h01 h02
    · have hb2' := oddMatchAdj_mid_bounds hh2 hm₂ ha2 hb2
      rcases hc1 with hJ0 | rfl | hJlast
      · exact Finset.disjoint_left.mp (hJ_disj fun hEq => by
          have := congrArg Fin.val (hq_inj hEq); dsimp [finQ0, finMidQ] at this; omega) hJ0 hJ2
      · exact Finset.disjoint_left.mp hdisj_IU w.2 (hJ_sub _ hJ2)
      · exact Finset.disjoint_left.mp (hJ_disj fun hEq => by
          have := congrArg Fin.val (hq_inj hEq); dsimp [finQLast, finMidQ] at this; omega) hJlast hJ2
    · have hb1' := oddMatchAdj_mid_bounds hh2 hm₁ ha1 hb1
      rcases hc2 with hJ0 | rfl | hJlast
      · exact Finset.disjoint_left.mp (hJ_disj fun hEq => by
          have := congrArg Fin.val (hq_inj hEq); dsimp [finQ0, finMidQ] at this; omega) hJ1 hJ0
      · exact Finset.disjoint_left.mp hdisj_IU w.2 (hJ_sub _ hJ1)
      · exact Finset.disjoint_left.mp (hJ_disj fun hEq => by
          have := congrArg Fin.val (hq_inj hEq); dsimp [finQLast, finMidQ] at this; omega) hJ1 hJlast
    · have hmin_ne := oddMatchAdj_mid_min_ne hm₁ hm₂ hne1 hne2 ha1 hb1 ha2 hb2
      exact Finset.disjoint_left.mp (hJ_disj fun hEq => by
        have := congrArg Fin.val (hq_inj hEq); dsimp [finMidQ] at this; omega) hJ1 hJ2
  obtain ⟨P_plus, hPp_path, hPp_supp⟩ :=
    glue_reflection_switch_path hh2 (fun _ _ => oddMatchAdj_symm)
      (fun _ _ _ => oddMatchAdj_uniq hh2) (G := reflectionGraphAbs h) (fun _ _ => Iff.rfl)
      p_abs hp_abs_path hp_abs_ham (fun i => (w_cyc i).1) hw_val_inj
      Q hQ_path hQ_disj hQ_not_w0 hQ_not_wh oddSrc oddDst oddWalk
      (fun a b hm => (hodd_spec a b hm).1)
      (fun a b hm => (hodd_spec a b hm).2.1)
      (fun a b hm => (hodd_spec a b hm).2.2.1)
      (fun a b hm hx => by
        rcases hodd_mem a b hm _ hx with ⟨_, h1 | h2 | h3⟩ | ⟨_, _, hJ⟩
        · exact Finset.disjoint_left.mp hdisj_IU (w_cyc _).2 (hJ_sub _ h1)
        · exact hw_cyc_ne_w _ h2
        · exact Finset.disjoint_left.mp hdisj_IU (w_cyc _).2 (hJ_sub _ h3)
        · exact Finset.disjoint_left.mp hdisj_IU (w_cyc _).2 (hJ_sub _ hJ))
      (fun a b hm hx => by
        rcases hodd_mem a b hm _ hx with ⟨_, h1 | h2 | h3⟩ | ⟨_, _, hJ⟩
        · exact Finset.disjoint_left.mp hdisj_IU (w_cyc _).2 (hJ_sub _ h1)
        · exact hw_cyc_ne_w _ h2
        · exact Finset.disjoint_left.mp hdisj_IU (w_cyc _).2 (hJ_sub _ h3)
        · exact Finset.disjoint_left.mp hdisj_IU (w_cyc _).2 (hJ_sub _ hJ))
      (fun a b hm i x hxm hxQ => by
        rcases hodd_mem a b hm x hxm with ⟨_, h1 | rfl | h3⟩ | ⟨_, _, hJ⟩
        · exact hQ_not_qcyc i (finQ0 h) x hxQ h1
        · exact hQ_not_w i hxQ
        · exact hQ_not_qcyc i (finQLast h) x hxQ h3
        · exact hQ_not_qcyc i _ x hxQ hJ)
      hdisj_self
  obtain ⟨_, hu_abs_bij, habs_match, _⟩ :=
    hamPath_chord_match_alternation hh2 (fun _ _ => oddMatchAdj_symm)
      (fun _ _ _ => oddMatchAdj_uniq hh2) (G := reflectionGraphAbs h) (fun _ _ => Iff.rfl)
      p_abs hp_abs_path hp_abs_ham
  refine ⟨P_plus, hPp_path, fun x => ?_⟩
  rw [hPp_supp x]
  constructor
  · rintro (h0 | hh' | hQ' | ⟨r, hm, hxr⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inl hh')
    · exact Or.inr (Or.inr (Or.inl hQ'))
    · by_cases hzero : (p_abs.getVert (2 * r.val)).val = 0 ∨
          (p_abs.getVert (2 * r.val + 1)).val = 0
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((hodd_spec _ _ hm).2.2.2.1 hzero x |>.mp hxr))))
      · rcases not_or.mp hzero with ⟨ha0, hb0⟩
        right; right; right; right
        set m := min (p_abs.getVert (2 * r.val)).val (p_abs.getVert (2 * r.val + 1)).val
        have hm_b := oddMatchAdj_mid_bounds hh2 hm ha0 hb0
        refine ⟨⟨m / 2, by omega⟩, ?_⟩
        have hx' := (hodd_spec _ _ hm).2.2.2.2 ha0 hb0 x |>.mp hxr
        have hidx : finOddMid ⟨m / 2, by omega⟩ = ⟨m, hm_b.2.1⟩ :=
          Fin.ext (by dsimp [finOddMid]; omega)
        rwa [hidx]
  · rintro (h0 | hh' | hQ' | hBw | ⟨j, hj⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inl hh')
    · exact Or.inr (Or.inr (Or.inl hQ'))
    · right; right; right
      have hm0 := habs_match ⟨0, by omega⟩
      have hz0 : (p_abs.getVert 0).val = 0 := by rw [Walk.getVert_zero]
      exact ⟨⟨0, by omega⟩, hm0, (hodd_spec _ _ hm0).2.2.2.1 (Or.inl hz0) x |>.mpr hBw⟩
    · right; right; right
      obtain ⟨t, ht⟩ := hu_abs_bij.2 ⟨2 * j.val + 1, by have := j.isLt; omega⟩
      let r : Fin h := ⟨t.val / 2, by have := t.isLt; omega⟩
      have hm := habs_match r
      have hne_and_min : (p_abs.getVert (2 * r.val)).val ≠ 0 ∧
          (p_abs.getVert (2 * r.val + 1)).val ≠ 0 ∧
          min (p_abs.getVert (2 * r.val)).val (p_abs.getVert (2 * r.val + 1)).val = 2 * j.val + 1 := by
        by_cases hte : t.val % 2 = 0
        · have hval : (p_abs.getVert (2 * r.val)).val = 2 * j.val + 1 := by
            rw [show 2 * r.val = t.val by dsimp [r]; omega]; exact congrArg Fin.val ht
          have hb0 : (p_abs.getVert (2 * r.val + 1)).val ≠ 0 := fun hb0 => by
            have := oddMatchAdj_zero_right hm hb0; have := j.isLt; omega
          have hb := oddMatchAdj_mid_odd hm hb0 (by omega)
          exact ⟨by omega, hb0, by omega⟩
        · have hval : (p_abs.getVert (2 * r.val + 1)).val = 2 * j.val + 1 := by
            rw [show 2 * r.val + 1 = t.val by dsimp [r]; omega]; exact congrArg Fin.val ht
          have ha0 : (p_abs.getVert (2 * r.val)).val ≠ 0 := fun ha0 => by
            have := oddMatchAdj_zero_left hm ha0; have := j.isLt; omega
          have ha := oddMatchAdj_mid_odd (oddMatchAdj_symm hm) ha0 (by omega)
          exact ⟨ha0, by omega, by omega⟩
      refine ⟨r, hm, (hodd_spec _ _ hm).2.2.2.2 hne_and_min.1 hne_and_min.2.1 x |>.mpr ?_⟩
      have hidx : (⟨min (p_abs.getVert (2 * r.val)).val (p_abs.getVert (2 * r.val + 1)).val,
          (oddMatchAdj_mid_bounds hh2 hm hne_and_min.1 hne_and_min.2.1).2.1⟩ : Fin (2 * h - 1)) =
          finOddMid j := Fin.ext (by dsimp [finOddMid]; exact hne_and_min.2.2)
      rwa [hidx]

/-! ### 5. Reverse-Absorption Assembly -/

/-- Build an `AbsorberPathPair` from a simple `Absorber`, either in forward orientation
(`rev = false`: `base` spans `S`, `abs` spans `{v} ∪ S`) or reverse orientation (`rev = true`). -/
private noncomputable def absorberPairOf {V : Type*} {H : SimpleGraph V} {v : V} {S : Finset V}
    (h : Absorber H v S) (rev : Bool) : AbsorberPathPair H :=
  let a := h.2.choose
  let ha := h.2.choose_spec
  let b := ha.choose
  let hb := ha.choose_spec
  let hab := hb.2.2.1
  let Pbase := hb.2.2.2.1.choose
  let hPbase := hb.2.2.2.1.choose_spec
  let Pabs := hb.2.2.2.2.choose
  let hPabs := hb.2.2.2.2.choose_spec
  if rev then
    ⟨a, b, hab, Pabs, Pbase, hPabs.1, hPbase.1⟩
  else
    ⟨a, b, hab, Pbase, Pabs, hPbase.1, hPabs.1⟩

private lemma absorberPairOf_false_base {V : Type*} {H : SimpleGraph V} {v : V} {S : Finset V}
    (h : Absorber H v S) (x : V) :
    x ∈ (absorberPairOf h false).base.support ↔ x ∈ S :=
  h.2.choose_spec.choose_spec.2.2.2.1.choose_spec.2 x

private lemma absorberPairOf_false_abs {V : Type*} {H : SimpleGraph V} {v : V} {S : Finset V}
    (h : Absorber H v S) (x : V) :
    x ∈ (absorberPairOf h false).abs.support ↔ x = v ∨ x ∈ S :=
  h.2.choose_spec.choose_spec.2.2.2.2.choose_spec.2 x

private lemma absorberPairOf_true_base {V : Type*} {H : SimpleGraph V} {v : V} {S : Finset V}
    (h : Absorber H v S) (x : V) :
    x ∈ (absorberPairOf h true).base.support ↔ x = v ∨ x ∈ S :=
  h.2.choose_spec.choose_spec.2.2.2.2.choose_spec.2 x

private lemma absorberPairOf_true_abs {V : Type*} {H : SimpleGraph V} {v : V} {S : Finset V}
    (h : Absorber H v S) (x : V) :
    x ∈ (absorberPairOf h true).abs.support ↔ x ∈ S :=
  h.2.choose_spec.choose_spec.2.2.2.1.choose_spec.2 x

/-- Pairwise disjointness of the base supports in reverse-absorption assembly. -/
private lemma reverse_abs_base_pairwise {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {V_fixed U₀ U₁ W_abs : Finset V}
    (hdisj_f1 : Disjoint V_fixed U₁) (hdisj_01 : Disjoint U₀ U₁)
    (hdisj_fW : Disjoint V_fixed W_abs) (hdisj_0W : Disjoint U₀ W_abs)
    (hdisj_1W : Disjoint U₁ W_abs)
    (A : V → Finset V)
    (hA_abs : ∀ v ∈ U₀ ∪ U₁, Absorber H v (A v))
    (hA_sub : ∀ v ∈ U₀ ∪ U₁, A v ⊆ W_abs)
    (hA_disj : ∀ u ∈ U₀ ∪ U₁, ∀ v ∈ U₀ ∪ U₁, u ≠ v → Disjoint (A u) (A v))
    (mainPair : AbsorberPathPair H)
    (hmain_base : ∀ x, x ∈ mainPair.base.support ↔ x ∈ V_fixed ∨ x ∈ U₀)
    (L0 : List {v : V // v ∈ U₀}) (hL0_nd : L0.Nodup)
    (L1 : List {v : V // v ∈ U₁}) (hL1_nd : L1.Nodup) :
    let pair0 : {v : V // v ∈ U₀} → AbsorberPathPair H :=
      fun v => absorberPairOf (hA_abs v.1 (Finset.mem_union_left _ v.2)) false
    let pair1 : {v : V // v ∈ U₁} → AbsorberPathPair H :=
      fun v => absorberPairOf (hA_abs v.1 (Finset.mem_union_right _ v.2)) true
    (mainPair :: (L0.map pair0 ++ L1.map pair1)).Pairwise
      (fun p q => ∀ x : V, x ∈ p.base.support → x ∉ q.base.support) := by
  intro pair0 pair1
  rw [List.pairwise_cons]
  refine ⟨?_, ?_⟩
  · intro q hq x hxm hxq
    have hx_in := (hmain_base x).mp hxm
    rcases List.mem_append.mp hq with hq0 | hq1
    · rcases List.mem_map.mp hq0 with ⟨v, _, rfl⟩
      have hxW := hA_sub v.1 (Finset.mem_union_left _ v.2) ((absorberPairOf_false_base _ x).mp hxq)
      exact hx_in.elim (fun hf => Finset.disjoint_left.mp hdisj_fW hf hxW)
        (fun h0 => Finset.disjoint_left.mp hdisj_0W h0 hxW)
    · rcases List.mem_map.mp hq1 with ⟨v, _, rfl⟩
      rcases (absorberPairOf_true_base _ x).mp hxq with rfl | hxA
      · exact hx_in.elim (fun hf => Finset.disjoint_left.mp hdisj_f1 hf v.2)
          (fun h0 => Finset.disjoint_left.mp hdisj_01 h0 v.2)
      · have hxW := hA_sub v.1 (Finset.mem_union_right _ v.2) hxA
        exact hx_in.elim (fun hf => Finset.disjoint_left.mp hdisj_fW hf hxW)
          (fun h0 => Finset.disjoint_left.mp hdisj_0W h0 hxW)
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine hL0_nd.imp fun {v₁ v₂} hne x hx1 hx2 =>
        Finset.disjoint_left.mp
          (hA_disj v₁.1 (Finset.mem_union_left _ v₁.2) v₂.1 (Finset.mem_union_left _ v₂.2)
            (fun h => hne (Subtype.ext h)))
          ((absorberPairOf_false_base _ x).mp hx1) ((absorberPairOf_false_base _ x).mp hx2)
    · rw [List.pairwise_map]
      refine hL1_nd.imp fun {v₁ v₂} hne x hx1 hx2 => ?_
      have hval_ne : v₁.1 ≠ v₂.1 := fun h => hne (Subtype.ext h)
      rcases (absorberPairOf_true_base _ x).mp hx1 with h1 | hxA1 <;>
        rcases (absorberPairOf_true_base _ x).mp hx2 with h2 | hxA2
      · exact hval_ne (h1.symm.trans h2)
      · exact Finset.disjoint_left.mp hdisj_1W v₁.2
          (hA_sub v₂.1 (Finset.mem_union_right _ v₂.2) (h1 ▸ hxA2))
      · exact Finset.disjoint_left.mp hdisj_1W v₂.2
          (hA_sub v₁.1 (Finset.mem_union_right _ v₁.2) (h2 ▸ hxA1))
      · exact Finset.disjoint_left.mp
          (hA_disj v₁.1 (Finset.mem_union_right _ v₁.2) v₂.1 (Finset.mem_union_right _ v₂.2) hval_ne)
          hxA1 hxA2
    · intro p hp q hq x hxp hxq
      rcases List.mem_map.mp hp with ⟨v₁, _, rfl⟩
      rcases List.mem_map.mp hq with ⟨v₂, _, rfl⟩
      have hxA1 := (absorberPairOf_false_base _ x).mp hxp
      have hval_ne : v₁.1 ≠ v₂.1 := fun h => Finset.disjoint_left.mp hdisj_01 v₁.2 (h ▸ v₂.2)
      rcases (absorberPairOf_true_base _ x).mp hxq with rfl | hxA2
      · exact Finset.disjoint_left.mp hdisj_1W v₂.2 (hA_sub v₁.1 (Finset.mem_union_left _ v₁.2) hxA1)
      · exact Finset.disjoint_left.mp
          (hA_disj v₁.1 (Finset.mem_union_left _ v₁.2) v₂.1 (Finset.mem_union_right _ v₂.2) hval_ne)
          hxA1 hxA2

/-- Pairwise disjointness of the absorbing supports in reverse-absorption assembly. -/
private lemma reverse_abs_abs_pairwise {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {w : V} {V_fixed U₀ U₁ W_abs : Finset V}
    (hw_U₀ : w ∉ U₀) (hw_W : w ∉ W_abs)
    (hdisj_f0 : Disjoint V_fixed U₀) (hdisj_01 : Disjoint U₀ U₁)
    (hdisj_fW : Disjoint V_fixed W_abs) (hdisj_0W : Disjoint U₀ W_abs)
    (hdisj_1W : Disjoint U₁ W_abs)
    (A : V → Finset V)
    (hA_abs : ∀ v ∈ U₀ ∪ U₁, Absorber H v (A v))
    (hA_sub : ∀ v ∈ U₀ ∪ U₁, A v ⊆ W_abs)
    (hA_disj : ∀ u ∈ U₀ ∪ U₁, ∀ v ∈ U₀ ∪ U₁, u ≠ v → Disjoint (A u) (A v))
    (mainPair : AbsorberPathPair H)
    (hmain_abs : ∀ x, x ∈ mainPair.abs.support ↔ x = w ∨ x ∈ V_fixed ∨ x ∈ U₁)
    (L0 : List {v : V // v ∈ U₀}) (hL0_nd : L0.Nodup)
    (L1 : List {v : V // v ∈ U₁}) (hL1_nd : L1.Nodup) :
    let pair0 : {v : V // v ∈ U₀} → AbsorberPathPair H :=
      fun v => absorberPairOf (hA_abs v.1 (Finset.mem_union_left _ v.2)) false
    let pair1 : {v : V // v ∈ U₁} → AbsorberPathPair H :=
      fun v => absorberPairOf (hA_abs v.1 (Finset.mem_union_right _ v.2)) true
    (mainPair :: (L0.map pair0 ++ L1.map pair1)).Pairwise
      (fun p q => ∀ x : V, x ∈ p.abs.support → x ∉ q.abs.support) := by
  intro pair0 pair1
  rw [List.pairwise_cons]
  refine ⟨?_, ?_⟩
  · intro q hq x hxm hxq
    have hx_in := (hmain_abs x).mp hxm
    rcases List.mem_append.mp hq with hq0 | hq1
    · rcases List.mem_map.mp hq0 with ⟨v, _, rfl⟩
      rcases (absorberPairOf_false_abs _ x).mp hxq with rfl | hxA
      · rcases hx_in with rfl | hf | h1
        · exact hw_U₀ v.2
        · exact Finset.disjoint_left.mp hdisj_f0 hf v.2
        · exact Finset.disjoint_left.mp hdisj_01 v.2 h1
      · have hxW := hA_sub v.1 (Finset.mem_union_left _ v.2) hxA
        rcases hx_in with rfl | hf | h1
        · exact hw_W hxW
        · exact Finset.disjoint_left.mp hdisj_fW hf hxW
        · exact Finset.disjoint_left.mp hdisj_1W h1 hxW
    · rcases List.mem_map.mp hq1 with ⟨v, _, rfl⟩
      have hxW := hA_sub v.1 (Finset.mem_union_right _ v.2) ((absorberPairOf_true_abs _ x).mp hxq)
      rcases hx_in with rfl | hf | h1
      · exact hw_W hxW
      · exact Finset.disjoint_left.mp hdisj_fW hf hxW
      · exact Finset.disjoint_left.mp hdisj_1W h1 hxW
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine hL0_nd.imp fun {v₁ v₂} hne x hx1 hx2 => ?_
      have hval_ne : v₁.1 ≠ v₂.1 := fun h => hne (Subtype.ext h)
      rcases (absorberPairOf_false_abs _ x).mp hx1 with h1 | hxA1 <;>
        rcases (absorberPairOf_false_abs _ x).mp hx2 with h2 | hxA2
      · exact hval_ne (h1.symm.trans h2)
      · exact Finset.disjoint_left.mp hdisj_0W v₁.2
          (hA_sub v₂.1 (Finset.mem_union_left _ v₂.2) (h1 ▸ hxA2))
      · exact Finset.disjoint_left.mp hdisj_0W v₂.2
          (hA_sub v₁.1 (Finset.mem_union_left _ v₁.2) (h2 ▸ hxA1))
      · exact Finset.disjoint_left.mp
          (hA_disj v₁.1 (Finset.mem_union_left _ v₁.2) v₂.1 (Finset.mem_union_left _ v₂.2) hval_ne)
          hxA1 hxA2
    · rw [List.pairwise_map]
      refine hL1_nd.imp fun {v₁ v₂} hne x hx1 hx2 =>
        Finset.disjoint_left.mp
          (hA_disj v₁.1 (Finset.mem_union_right _ v₁.2) v₂.1 (Finset.mem_union_right _ v₂.2)
            (fun h => hne (Subtype.ext h)))
          ((absorberPairOf_true_abs _ x).mp hx1) ((absorberPairOf_true_abs _ x).mp hx2)
    · intro p hp q hq x hxp hxq
      rcases List.mem_map.mp hp with ⟨v₁, _, rfl⟩
      rcases List.mem_map.mp hq with ⟨v₂, _, rfl⟩
      have hxA2 := (absorberPairOf_true_abs _ x).mp hxq
      have hval_ne : v₁.1 ≠ v₂.1 := fun h => Finset.disjoint_left.mp hdisj_01 v₁.2 (h ▸ v₂.2)
      rcases (absorberPairOf_false_abs _ x).mp hxp with rfl | hxA1
      · exact Finset.disjoint_left.mp hdisj_0W v₁.2 (hA_sub v₂.1 (Finset.mem_union_right _ v₂.2) hxA2)
      · exact Finset.disjoint_left.mp
          (hA_disj v₁.1 (Finset.mem_union_left _ v₁.2) v₂.1 (Finset.mem_union_right _ v₂.2) hval_ne)
          hxA1 hxA2

/-- **Reverse-absorption assembly:** Combines a main path pair `(P_main^-, P_main^+)` with forward
private absorbers on `U₀` and reversed private absorbers on `U₁` to form a `MultiPathAbsorber`. -/
private lemma multiPathAbsorber_of_reverse_absorption {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {w : V}
    {V_fixed U₀ U₁ W_abs : Finset V}
    (hw_fixed : w ∉ V_fixed) (hw_U₀ : w ∉ U₀) (hw_U₁ : w ∉ U₁) (hw_W : w ∉ W_abs)
    (hdisj_f0 : Disjoint V_fixed U₀) (hdisj_f1 : Disjoint V_fixed U₁)
    (hdisj_01 : Disjoint U₀ U₁)
    (hdisj_fW : Disjoint V_fixed W_abs) (hdisj_0W : Disjoint U₀ W_abs)
    (hdisj_1W : Disjoint U₁ W_abs)
    (A : V → Finset V)
    (hA_abs : ∀ v ∈ U₀ ∪ U₁, Absorber H v (A v))
    (hA_sub : ∀ v ∈ U₀ ∪ U₁, A v ⊆ W_abs)
    (hA_disj : ∀ u ∈ U₀ ∪ U₁, ∀ v ∈ U₀ ∪ U₁, u ≠ v → Disjoint (A u) (A v))
    (mainPair : AbsorberPathPair H)
    (hmain_base : ∀ x, x ∈ mainPair.base.support ↔ x ∈ V_fixed ∨ x ∈ U₀)
    (hmain_abs : ∀ x, x ∈ mainPair.abs.support ↔ x = w ∨ x ∈ V_fixed ∨ x ∈ U₁) :
    MultiPathAbsorber H w (V_fixed ∪ U₀ ∪ U₁ ∪ (U₀ ∪ U₁).biUnion A) := by
  classical
  have hwS : w ∉ V_fixed ∪ U₀ ∪ U₁ ∪ (U₀ ∪ U₁).biUnion A := by
    intro hmem
    simp only [Finset.mem_union, Finset.mem_biUnion] at hmem
    rcases hmem with ((hf | h0) | h1) | ⟨v, hv, hvA⟩
    · exact hw_fixed hf
    · exact hw_U₀ h0
    · exact hw_U₁ h1
    · exact hw_W (hA_sub v (Finset.mem_union.mpr hv) hvA)
  let pair0 : {v : V // v ∈ U₀} → AbsorberPathPair H :=
    fun v => absorberPairOf (hA_abs v.1 (Finset.mem_union_left _ v.2)) false
  let pair1 : {v : V // v ∈ U₁} → AbsorberPathPair H :=
    fun v => absorberPairOf (hA_abs v.1 (Finset.mem_union_right _ v.2)) true
  let L0 : List {v : V // v ∈ U₀} := U₀.attach.toList
  let L1 : List {v : V // v ∈ U₁} := U₁.attach.toList
  have hL0_mem : ∀ v : {x : V // x ∈ U₀}, v ∈ L0 := fun v => by simp [L0]
  have hL1_mem : ∀ v : {x : V // x ∈ U₁}, v ∈ L1 := fun v => by simp [L1]
  refine ⟨hwS, mainPair :: (L0.map pair0 ++ L1.map pair1),
    reverse_abs_base_pairwise hdisj_f1 hdisj_01 hdisj_fW hdisj_0W hdisj_1W A hA_abs hA_sub hA_disj
      mainPair hmain_base L0 (Finset.nodup_toList _) L1 (Finset.nodup_toList _),
    reverse_abs_abs_pairwise hw_U₀ hw_W hdisj_f0 hdisj_01 hdisj_fW hdisj_0W hdisj_1W A hA_abs hA_sub
      hA_disj mainPair hmain_abs L0 (Finset.nodup_toList _) L1 (Finset.nodup_toList _),
    ?_, ?_⟩
  · intro x
    simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_cons, List.mem_append, List.mem_map]
    constructor
    · rintro (((hf | h0) | h1) | ⟨v, hv0 | hv1, hxA⟩)
      · exact ⟨mainPair, Or.inl rfl, (hmain_base x).mpr (Or.inl hf)⟩
      · exact ⟨mainPair, Or.inl rfl, (hmain_base x).mpr (Or.inr h0)⟩
      · exact ⟨pair1 ⟨x, h1⟩, Or.inr (Or.inr ⟨⟨x, h1⟩, hL1_mem _, rfl⟩),
          (absorberPairOf_true_base _ x).mpr (Or.inl rfl)⟩
      · exact ⟨pair0 ⟨v, hv0⟩, Or.inr (Or.inl ⟨⟨v, hv0⟩, hL0_mem _, rfl⟩),
          (absorberPairOf_false_base _ x).mpr hxA⟩
      · exact ⟨pair1 ⟨v, hv1⟩, Or.inr (Or.inr ⟨⟨v, hv1⟩, hL1_mem _, rfl⟩),
          (absorberPairOf_true_base _ x).mpr (Or.inr hxA)⟩
    · rintro ⟨p, rfl | ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩, hxp⟩
      · rcases (hmain_base x).mp hxp with hf | h0
        · exact Or.inl (Or.inl (Or.inl hf))
        · exact Or.inl (Or.inl (Or.inr h0))
      · exact Or.inr ⟨v.1, Or.inl v.2, (absorberPairOf_false_base _ x).mp hxp⟩
      · rcases (absorberPairOf_true_base _ x).mp hxp with rfl | hxA
        · exact Or.inl (Or.inr v.2)
        · exact Or.inr ⟨v.1, Or.inr v.2, hxA⟩
  · intro x
    simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_cons, List.mem_append, List.mem_map]
    constructor
    · rintro (hxw | (((hf | h0) | h1) | ⟨v, hv0 | hv1, hxA⟩))
      · exact ⟨mainPair, Or.inl rfl, (hmain_abs x).mpr (Or.inl hxw)⟩
      · exact ⟨mainPair, Or.inl rfl, (hmain_abs x).mpr (Or.inr (Or.inl hf))⟩
      · exact ⟨pair0 ⟨x, h0⟩, Or.inr (Or.inl ⟨⟨x, h0⟩, hL0_mem _, rfl⟩),
          (absorberPairOf_false_abs _ x).mpr (Or.inl rfl)⟩
      · exact ⟨mainPair, Or.inl rfl, (hmain_abs x).mpr (Or.inr (Or.inr h1))⟩
      · exact ⟨pair0 ⟨v, hv0⟩, Or.inr (Or.inl ⟨⟨v, hv0⟩, hL0_mem _, rfl⟩),
          (absorberPairOf_false_abs _ x).mpr (Or.inr hxA)⟩
      · exact ⟨pair1 ⟨v, hv1⟩, Or.inr (Or.inr ⟨⟨v, hv1⟩, hL1_mem _, rfl⟩),
          (absorberPairOf_true_abs _ x).mpr hxA⟩
    · rintro ⟨p, rfl | ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩, hxp⟩
      · rcases (hmain_abs x).mp hxp with hxw | hf | h1
        · exact Or.inl hxw
        · exact Or.inr (Or.inl (Or.inl (Or.inl hf)))
        · exact Or.inr (Or.inl (Or.inr h1))
      · rcases (absorberPairOf_false_abs _ x).mp hxp with rfl | hxA
        · exact Or.inr (Or.inl (Or.inl (Or.inr v.2)))
        · exact Or.inr (Or.inr ⟨v.1, Or.inl v.2, hxA⟩)
      · exact Or.inr (Or.inr ⟨v.1, Or.inr v.2, (absorberPairOf_true_abs _ x).mp hxp⟩)

/-! ### 6. Cycle Cluster Paths, Chords, Main Path Cases, and Cardinality Bounds -/

/-- Fix portal-to-portal paths inside every cycle cluster `q_cyc` and build the `w`-bridge `B_w`. -/
private lemma build_cycle_cluster_paths_and_bridge {V ι : Type*} [DecidableEq V]
    {D₁ : ℕ} {H : SimpleGraph V} {Istar U_route : Finset V}
    (hdisj_IU : Disjoint Istar U_route)
    {J : ι → Finset V}
    (hJ_sub : ∀ q : ι, J q ⊆ U_route)
    (hJ_disj : Pairwise (fun q₁ q₂ : ι => Disjoint (J q₁) (J q₂)))
    (hJ_diam : ∀ (q : ι) (a b : {x : V // x ∈ J q}),
      ∃ p : (H.induce (J q : Set V)).Walk a b, p.IsPath ∧ p.length ≤ D₁)
    {J_aux : SimpleGraph ({x : V // x ∈ Istar} ⊕ ι)}
    {π : {x : V // x ∈ Istar} → ι → V}
    (hπ_spec : ∀ (x : {v : V // v ∈ Istar}) (q : ι),
      J_aux.Adj (Sum.inl x) (Sum.inr q) → π x q ∈ J q ∧ H.Adj x.1 (π x q))
    {w : {x : V // x ∈ Istar}} {h : ℕ} (hh1 : 1 ≤ h)
    {q_cyc : Fin (2 * h + 1) → ι} (hq_inj : Function.Injective q_cyc)
    {w_cyc : Fin (2 * h) → {v : V // v ∈ Istar}}
    (hadj_w_q0 : J_aux.Adj (Sum.inl w) (Sum.inr (q_cyc (finQ0 h))))
    (hadj_w_qlast : J_aux.Adj (Sum.inl w) (Sum.inr (q_cyc (finQLast h))))
    (hadj_w0_q0 : J_aux.Adj (Sum.inl (w_cyc (fin0 hh1))) (Sum.inr (q_cyc (finQ0 h))))
    (hadj_wlast_qlast :
      J_aux.Adj (Sum.inl (w_cyc (finLast hh1))) (Sum.inr (q_cyc (finQLast h))))
    (hadj_mid_l : ∀ k : Fin (2 * h - 1),
      J_aux.Adj (Sum.inl (w_cyc (finMidL k))) (Sum.inr (q_cyc (finMidQ k))))
    (hadj_mid_r : ∀ k : Fin (2 * h - 1),
      J_aux.Adj (Sum.inl (w_cyc (finMidR k))) (Sum.inr (q_cyc (finMidQ k)))) :
    ∃ (Γ_left : H.Walk (π w (q_cyc (finQ0 h)))
                       (π (w_cyc (fin0 hh1)) (q_cyc (finQ0 h))))
      (Γ_right : H.Walk (π (w_cyc (finLast hh1)) (q_cyc (finQLast h)))
                        (π w (q_cyc (finQLast h))))
      (Γ_mid : ∀ k : Fin (2 * h - 1),
        H.Walk (π (w_cyc (finMidL k)) (q_cyc (finMidQ k)))
               (π (w_cyc (finMidR k)) (q_cyc (finMidQ k))))
      (B_w : H.Walk (π (w_cyc (fin0 hh1)) (q_cyc (finQ0 h)))
                    (π (w_cyc (finLast hh1)) (q_cyc (finQLast h)))),
      Γ_left.IsPath ∧ Γ_left.length ≤ D₁ ∧ (∀ z ∈ Γ_left.support, z ∈ J (q_cyc (finQ0 h))) ∧
      Γ_right.IsPath ∧ Γ_right.length ≤ D₁ ∧
        (∀ z ∈ Γ_right.support, z ∈ J (q_cyc (finQLast h))) ∧
      (∀ k, (Γ_mid k).IsPath) ∧ (∀ k, (Γ_mid k).length ≤ D₁) ∧
      (∀ k z, z ∈ (Γ_mid k).support → z ∈ J (q_cyc (finMidQ k))) ∧
      B_w.IsPath ∧
      (∀ x, x ∈ B_w.support ↔ x ∈ Γ_left.support ∨ x = w.1 ∨ x ∈ Γ_right.support) := by
  obtain ⟨Γ_left, hΓl_path, hΓl_len, hΓl_mem⟩ :=
    exists_cluster_path (hJ_diam (q_cyc (finQ0 h)))
      (hπ_spec w _ hadj_w_q0).1 (hπ_spec (w_cyc (fin0 hh1)) _ hadj_w0_q0).1
  obtain ⟨Γ_right, hΓr_path, hΓr_len, hΓr_mem⟩ :=
    exists_cluster_path (hJ_diam (q_cyc (finQLast h)))
      (hπ_spec (w_cyc (finLast hh1)) _ hadj_wlast_qlast).1 (hπ_spec w _ hadj_w_qlast).1
  have hex_Γmid := fun k : Fin (2 * h - 1) =>
    exists_cluster_path (hJ_diam (q_cyc (finMidQ k)))
      (hπ_spec _ _ (hadj_mid_l k)).1 (hπ_spec _ _ (hadj_mid_r k)).1
  let Γ_mid := fun k => (hex_Γmid k).choose
  let B_w : H.Walk (π (w_cyc (fin0 hh1)) (q_cyc (finQ0 h)))
                   (π (w_cyc (finLast hh1)) (q_cyc (finQLast h))) :=
    Γ_left.reverse.append
      (Walk.cons (hπ_spec w _ hadj_w_q0).2.symm
        (Walk.cons (hπ_spec w _ hadj_w_qlast).2 Γ_right.reverse))
  have hq0_ne_qlast : q_cyc (finQ0 h) ≠ q_cyc (finQLast h) := fun hEq => by
    have := congrArg Fin.val (hq_inj hEq); dsimp [finQ0, finQLast] at this; omega
  have hBw_path : B_w.IsPath := by
    have hw_not_Γr : w.1 ∉ Γ_right.reverse.support := by
      rw [Walk.support_reverse, List.mem_reverse]
      exact fun hw' => Finset.disjoint_left.mp hdisj_IU w.2 (hJ_sub _ (hΓr_mem w.1 hw'))
    have hstep1 : (Walk.cons (hπ_spec w _ hadj_w_qlast).2 Γ_right.reverse).IsPath :=
      Walk.IsPath.cons hΓr_path.reverse hw_not_Γr
    have hp0_not_step1 : π w (q_cyc (finQ0 h)) ∉
        (Walk.cons (hπ_spec w _ hadj_w_qlast).2 Γ_right.reverse).support := by
      rw [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse]
      rintro (h1 | h2)
      · exact Finset.disjoint_left.mp hdisj_IU w.2 (h1 ▸ hJ_sub _ (hπ_spec w _ hadj_w_q0).1)
      · exact Finset.disjoint_left.mp (hJ_disj hq0_ne_qlast) (hπ_spec w _ hadj_w_q0).1 (hΓr_mem _ h2)
    refine isPath_append_of_inter_eq hΓl_path.reverse (Walk.IsPath.cons hstep1 hp0_not_step1)
      fun z hz1 hz2 => ?_
    rw [Walk.support_reverse, List.mem_reverse] at hz1
    rw [Walk.support_cons, List.mem_cons, Walk.support_cons, List.mem_cons,
      Walk.support_reverse, List.mem_reverse] at hz2
    rcases hz2 with rfl | rfl | hzΓr
    · rfl
    · exact (Finset.disjoint_left.mp hdisj_IU w.2 (hJ_sub _ (hΓl_mem w.1 hz1))).elim
    · exact (Finset.disjoint_left.mp (hJ_disj hq0_ne_qlast) (hΓl_mem z hz1) (hΓr_mem z hzΓr)).elim
  have hBw_supp : ∀ x, x ∈ B_w.support ↔ x ∈ Γ_left.support ∨ x = w.1 ∨ x ∈ Γ_right.support := by
    intro x
    simp only [B_w, Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons,
      Walk.support_reverse, List.mem_reverse]
    constructor
    · rintro (h1 | h2 | h3 | h4)
      · exact Or.inl h1
      · exact Or.inl (h2 ▸ Γ_left.start_mem_support)
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h4)
    · rintro (h1 | h2 | h3)
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
  exact ⟨Γ_left, Γ_right, Γ_mid, B_w,
    hΓl_path, hΓl_len, hΓl_mem, hΓr_path, hΓr_len, hΓr_mem,
    fun k => (hex_Γmid k).choose_spec.1, fun k => (hex_Γmid k).choose_spec.2.1,
    fun k => (hex_Γmid k).choose_spec.2.2, hBw_path, hBw_supp⟩

/-- Route the `h - 1` chords `R_i` in `J_aux` and lift them to pairwise disjoint simple paths
`Q_i` in `H` avoiding `w`, `w_cyc 0`, `w_cyc h`, and all cycle clusters `J (q_cyc j)`. -/
private lemma route_and_lift_hybrid_chords {V ι : Type*}
    [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {d D₁ : ℕ} (hd : 77 ≤ d)
    {H : SimpleGraph V} {Istar U_route : Finset V}
    (hdisj_IU : Disjoint Istar U_route)
    {J : ι → Finset V}
    (hJ_sub : ∀ q : ι, J q ⊆ U_route)
    (hJ_disj : Pairwise (fun q₁ q₂ : ι => Disjoint (J q₁) (J q₂)))
    (hJ_diam : ∀ (q : ι) (a b : {x : V // x ∈ J q}),
      ∃ p : (H.induce (J q : Set V)).Walk a b, p.IsPath ∧ p.length ≤ D₁)
    {J_aux : SimpleGraph ({x : V // x ∈ Istar} ⊕ ι)}
    (hJaux_bip : ∀ a b, J_aux.Adj a b → (a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft))
    (hJaux_rob : IsRobust J_aux d (shyb d))
    {π : {x : V // x ∈ Istar} → ι → V}
    (hπ_spec : ∀ (x : {v : V // v ∈ Istar}) (q : ι),
      J_aux.Adj (Sum.inl x) (Sum.inr q) → π x q ∈ J q ∧ H.Adj x.1 (π x q))
    {w : {x : V // x ∈ Istar}} {h : ℕ} (hh1 : 1 ≤ h) (hhd : h ≤ d / 2)
    {q_cyc : Fin (2 * h + 1) → ι}
    {w_cyc : Fin (2 * h) → {v : V // v ∈ Istar}}
    (hw_inj : Function.Injective w_cyc)
    (hw_cyc_ne_w : ∀ i, (w_cyc i).1 ≠ w.1)
    {C_verts : Finset ({x : V // x ∈ Istar} ⊕ ι)}
    (hC_card : C_verts.card ≤ 4 * h + 2)
    (hC_w : Sum.inl w ∈ C_verts)
    (hC_q : ∀ j : Fin (2 * h + 1), Sum.inr (q_cyc j) ∈ C_verts)
    (hC_wc : ∀ i : Fin (2 * h), Sum.inl (w_cyc i) ∈ C_verts) :
    ∃ Q : ∀ i : Fin (h - 1), H.Walk (w_cyc (finChordL i)).1 (w_cyc (finChordR i)).1,
      (∀ i, (Q i).IsPath) ∧
      Pairwise (fun i j => ∀ x, x ∈ (Q i).support → x ∉ (Q j).support) ∧
      (∀ i, w.1 ∉ (Q i).support) ∧
      (∀ i, (w_cyc (fin0 hh1)).1 ∉ (Q i).support) ∧
      (∀ i, (w_cyc (finH hh1)).1 ∉ (Q i).support) ∧
      (∀ i (j : Fin (2 * h + 1)) x, x ∈ (Q i).support → x ∉ J (q_cyc j)) ∧
      (∀ i x, x ∈ (Q i).support → x ∈ (Istar.erase w.1) ∪ Finset.univ.biUnion J) ∧
      (∀ i, ((Q i).support.toFinset ∩ Istar).card ≤ d / 2 + 1) ∧
      (∀ i, ((Q i).support.toFinset ∩ U_route).card ≤ (d / 2) * (D₁ + 1)) := by
  let a_ch : Fin (h - 1) → ({v : V // v ∈ Istar} ⊕ ι) := fun i => Sum.inl (w_cyc (finChordL i))
  let b_ch : Fin (h - 1) → ({v : V // v ∈ Istar} ⊕ ι) := fun i => Sum.inl (w_cyc (finChordR i))
  let baseForbid := C_verts \ (Finset.univ.image a_ch ∪ Finset.univ.image b_ch)
  have haF : ∀ i, a_ch i ∉ baseForbid := fun i hi =>
    (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hbF : ∀ i, b_ch i ∉ baseForbid := fun i hi =>
    (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have ha_inj : Function.Injective a_ch := fun i j hEq => by
    have := congrArg Fin.val (hw_inj (Sum.inl.inj hEq)); dsimp [finChordL] at this; exact Fin.ext (by omega)
  have hb_inj : Function.Injective b_ch := fun i j hEq => by
    have := congrArg Fin.val (hw_inj (Sum.inl.inj hEq)); dsimp [finChordR] at this; exact Fin.ext (by omega)
  have hab : ∀ i j, a_ch i ≠ b_ch j := fun i j hEq => by
    have hval := congrArg Fin.val (hw_inj (Sum.inl.inj hEq))
    have := i.isLt; have := j.isLt; dsimp [finChordL, finChordR] at hval; omega
  have hbudget : baseForbid.card + (h - 1 - 1) * (d + 1) ≤ shyb d := by
    have h1 : baseForbid.card ≤ 4 * h + 2 := le_trans (Finset.card_le_card Finset.sdiff_subset) hC_card
    have h2 : (h - 1 - 1) * (d + 1) ≤ (d / 2) * (d + 1) := Nat.mul_le_mul_right _ (by omega)
    have hd2 : 2 * (d / 2) ≤ d := Nat.mul_div_le d 2
    have hshyb : shyb d = 4 * d ^ 2 := rfl
    nlinarith
  obtain ⟨R, hR_path, hR_len, hR_avoid, hR_disj⟩ :=
    exists_disjoint_paths_of_isRobust hJaux_rob (h - 1) baseForbid a_ch b_ch
      haF hbF ha_inj hb_inj hab hbudget
  have hR_not_w : ∀ i, Sum.inl w ∉ (R i).support := fun i hwR => by
    apply hR_avoid i (Sum.inl w) hwR
    refine Finset.mem_sdiff.mpr ⟨hC_w, ?_⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, a_ch, b_ch,
      Sum.inl.injEq]
    rintro (⟨_, hj⟩ | ⟨_, hj⟩) <;> exact hw_cyc_ne_w _ (congrArg Subtype.val hj)
  have hR_not_qcyc : ∀ i (j : Fin (2 * h + 1)), Sum.inr (q_cyc j) ∉ (R i).support := fun i j hqR =>
    hR_avoid i (Sum.inr (q_cyc j)) hqR (Finset.mem_sdiff.mpr ⟨hC_q j, by simp [a_ch, b_ch]⟩)
  have hR_not_w0 : ∀ i, Sum.inl (w_cyc (fin0 hh1)) ∉ (R i).support := fun i h0R => by
    apply hR_avoid i _ h0R
    refine Finset.mem_sdiff.mpr ⟨hC_wc (fin0 hh1), ?_⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, a_ch, b_ch,
      Sum.inl.injEq]
    rintro (⟨j, hj⟩ | ⟨j, hj⟩) <;>
      (have hval := congrArg Fin.val (hw_inj hj); have := j.isLt; dsimp [fin0, finChordL, finChordR] at hval; omega)
  have hR_not_wh : ∀ i, Sum.inl (w_cyc (finH hh1)) ∉ (R i).support := fun i hhR => by
    apply hR_avoid i _ hhR
    refine Finset.mem_sdiff.mpr ⟨hC_wc (finH hh1), ?_⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, a_ch, b_ch,
      Sum.inl.injEq]
    rintro (⟨j, hj⟩ | ⟨j, hj⟩) <;>
      (have hval := congrArg Fin.val (hw_inj hj); have := j.isLt; dsimp [finH, finChordL, finChordR] at hval; omega)
  have hex_Q := fun i : Fin (h - 1) =>
    lift_bipartite_path_to_H hdisj_IU hJ_sub hJ_disj hJ_diam hJaux_bip hπ_spec
      (R i).length (R i) rfl (hR_path i)
  let Q := fun i => (hex_Q i).choose
  have hQ_mem := fun i => (hex_Q i).choose_spec.2.1
  refine ⟨Q, fun i => (hex_Q i).choose_spec.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij x hxi hxj
    rcases hQ_mem i x hxi with ⟨xi, rfl, hxiR⟩ | ⟨qi, hqiR, hxqi⟩
    · rcases hQ_mem j xi.1 hxj with ⟨xj, hEq, hxjR⟩ | ⟨qj, _, hxqj⟩
      · exact hR_disj hij (Sum.inl xi) hxiR ((Subtype.ext hEq : xi = xj) ▸ hxjR)
      · exact Finset.disjoint_left.mp hdisj_IU xi.2 (hJ_sub qj hxqj)
    · rcases hQ_mem j x hxj with ⟨xj, rfl, _⟩ | ⟨qj, hqjR, hxqj⟩
      · exact Finset.disjoint_left.mp hdisj_IU xj.2 (hJ_sub qi hxqi)
      · have hqeq : qi = qj := by
          by_contra hne; exact Finset.disjoint_left.mp (hJ_disj hne) hxqi hxqj
        exact hR_disj hij (Sum.inr qi) hqiR (hqeq ▸ hqjR)
  · intro i hwQ
    rcases hQ_mem i w.1 hwQ with ⟨x, hEq, hxR⟩ | ⟨q, _, hqw⟩
    · exact hR_not_w i ((Subtype.ext hEq : w = x) ▸ hxR)
    · exact Finset.disjoint_left.mp hdisj_IU w.2 (hJ_sub q hqw)
  · intro i h0Q
    rcases hQ_mem i _ h0Q with ⟨x, hEq, hxR⟩ | ⟨q, _, hq0'⟩
    · exact hR_not_w0 i ((Subtype.ext hEq : w_cyc (fin0 hh1) = x) ▸ hxR)
    · exact Finset.disjoint_left.mp hdisj_IU (w_cyc (fin0 hh1)).2 (hJ_sub q hq0')
  · intro i hhQ
    rcases hQ_mem i _ hhQ with ⟨x, hEq, hxR⟩ | ⟨q, _, hqh⟩
    · exact hR_not_wh i ((Subtype.ext hEq : w_cyc (finH hh1) = x) ▸ hxR)
    · exact Finset.disjoint_left.mp hdisj_IU (w_cyc (finH hh1)).2 (hJ_sub q hqh)
  · intro i j x hxQ hxj
    rcases hQ_mem i x hxQ with ⟨y, rfl, _⟩ | ⟨q, hqR, hxq⟩
    · exact Finset.disjoint_left.mp hdisj_IU y.2 (hJ_sub _ hxj)
    · have hqeq : q = q_cyc j := by
        by_contra hne; exact Finset.disjoint_left.mp (hJ_disj hne) hxq hxj
      exact hR_not_qcyc i j (hqeq ▸ hqR)
  · intro i x hxQ
    rcases hQ_mem i x hxQ with ⟨y, rfl, hyR⟩ | ⟨q, _, hyq⟩
    · exact Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨fun hEq => hR_not_w i ((Subtype.ext hEq : y = w) ▸ hyR), y.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hyq⟩)
  · intro i
    have h1 : ((Q i).support.toFinset ∩ Istar).card ≤ (R i).length / 2 + 1 :=
      (hex_Q i).choose_spec.2.2.2.1
    have h2 := hR_len i
    omega
  · intro i
    exact le_trans (hex_Q i).choose_spec.2.2.2.2
      (Nat.mul_le_mul_right _ (by have := hR_len i; omega))

/-- Direct construction of the main path pair `(P_main^-, P_main^+)` when `h = 1`. -/
private lemma hybrid_switch_case_h1 {V ι : Type*} [DecidableEq V]
    {H : SimpleGraph V} {Istar U_route : Finset V}
    (hdisj_IU : Disjoint Istar U_route)
    {J : ι → Finset V} (hJ_sub : ∀ q : ι, J q ⊆ U_route)
    {w : {x : V // x ∈ Istar}} {h : ℕ} (hh1 : 1 ≤ h) (hh1_eq : h = 1)
    {q_cyc : Fin (2 * h + 1) → ι} {w_cyc : Fin (2 * h) → {v : V // v ∈ Istar}}
    (hw0_ne_wh : (w_cyc (fin0 hh1)).1 ≠ (w_cyc (finH hh1)).1)
    (hw_cyc_ne_w : ∀ i, (w_cyc i).1 ≠ w.1)
    {π : {v : V // v ∈ Istar} → ι → V}
    (hπ_w0_q0 : H.Adj (w_cyc (fin0 hh1)).1 (π (w_cyc (fin0 hh1)) (q_cyc (finQ0 h))))
    (hπ_wlast_qlast : H.Adj (w_cyc (finLast hh1)).1
      (π (w_cyc (finLast hh1)) (q_cyc (finQLast h))))
    (hπ_mid_l : ∀ k : Fin (2 * h - 1),
      H.Adj (w_cyc (finMidL k)).1 (π (w_cyc (finMidL k)) (q_cyc (finMidQ k))))
    (hπ_mid_r : ∀ k : Fin (2 * h - 1),
      H.Adj (w_cyc (finMidR k)).1 (π (w_cyc (finMidR k)) (q_cyc (finMidQ k))))
    {Γ_left : H.Walk (π w (q_cyc (finQ0 h))) (π (w_cyc (fin0 hh1)) (q_cyc (finQ0 h)))}
    (hΓl_mem : ∀ z ∈ Γ_left.support, z ∈ J (q_cyc (finQ0 h)))
    {Γ_right : H.Walk (π (w_cyc (finLast hh1)) (q_cyc (finQLast h)))
                      (π w (q_cyc (finQLast h)))}
    (hΓr_mem : ∀ z ∈ Γ_right.support, z ∈ J (q_cyc (finQLast h)))
    {Γ_mid : ∀ k : Fin (2 * h - 1),
      H.Walk (π (w_cyc (finMidL k)) (q_cyc (finMidQ k)))
             (π (w_cyc (finMidR k)) (q_cyc (finMidQ k)))}
    (hΓm_path : ∀ k, (Γ_mid k).IsPath)
    (hΓm_mem : ∀ k z, z ∈ (Γ_mid k).support → z ∈ J (q_cyc (finMidQ k)))
    {B_w : H.Walk (π (w_cyc (fin0 hh1)) (q_cyc (finQ0 h)))
                  (π (w_cyc (finLast hh1)) (q_cyc (finQLast h)))}
    (hBw_path : B_w.IsPath)
    (hBw_supp : ∀ x, x ∈ B_w.support ↔ x ∈ Γ_left.support ∨ x = w.1 ∨ x ∈ Γ_right.support)
    {Q : ∀ i : Fin (h - 1), H.Walk (w_cyc (finChordL i)).1 (w_cyc (finChordR i)).1}
    {V_fixed U₀ U₁ : Finset V}
    (hVfixed_mem : ∀ x, x ∈ V_fixed ↔
      x = (w_cyc (fin0 hh1)).1 ∨ x = (w_cyc (finH hh1)).1 ∨
      ∃ i : Fin (h - 1), x ∈ (Q i).support)
    (hU₀_def : U₀ = Finset.univ.biUnion (fun j : Fin h => (Γ_mid (finEvenMid j)).support.toFinset))
    (hU₁_def : U₁ = Γ_left.support.toFinset ∪ Γ_right.support.toFinset ∪
      Finset.univ.biUnion (fun j : Fin (h - 1) => (Γ_mid (finOddMid j)).support.toFinset)) :
    ∃ mainPair : AbsorberPathPair H,
      (∀ x, x ∈ mainPair.base.support ↔ x ∈ V_fixed ∨ x ∈ U₀) ∧
      (∀ x, x ∈ mainPair.abs.support ↔ x = w.1 ∨ x ∈ V_fixed ∨ x ∈ U₁) := by
  have h0_lt : 0 < 2 * h - 1 := by omega
  let Γ0 := Γ_mid ⟨0, h0_lt⟩
  have hml0 : finMidL ⟨0, h0_lt⟩ = fin0 hh1 := Fin.ext rfl
  have hmr0 : finMidR ⟨0, h0_lt⟩ = finH hh1 := Fin.ext (by dsimp [finMidR, finH]; omega)
  have hlast_eq : finLast hh1 = finH hh1 := Fin.ext (by dsimp [finLast, finH]; omega)
  have hadj_0l : H.Adj (w_cyc (fin0 hh1)).1
      (π (w_cyc (finMidL ⟨0, h0_lt⟩)) (q_cyc (finMidQ ⟨0, h0_lt⟩))) := by
    rw [← hml0]; exact hπ_mid_l ⟨0, h0_lt⟩
  have hadj_0r : H.Adj (π (w_cyc (finMidR ⟨0, h0_lt⟩)) (q_cyc (finMidQ ⟨0, h0_lt⟩)))
      (w_cyc (finH hh1)).1 := by
    rw [← hmr0]; exact (hπ_mid_r ⟨0, h0_lt⟩).symm
  have hw0_not_Γ0 : (w_cyc (fin0 hh1)).1 ∉ Γ0.support := fun hm =>
    Finset.disjoint_left.mp hdisj_IU (w_cyc _).2 (hJ_sub _ (hΓm_mem ⟨0, h0_lt⟩ _ hm))
  have hwh_not_Γ0 : (w_cyc (finH hh1)).1 ∉ Γ0.support := fun hm =>
    Finset.disjoint_left.mp hdisj_IU (w_cyc _).2 (hJ_sub _ (hΓm_mem ⟨0, h0_lt⟩ _ hm))
  let P_minus : H.Walk (w_cyc (fin0 hh1)).1 (w_cyc (finH hh1)).1 :=
    Walk.cons hadj_0l (Γ0.concat hadj_0r)
  have hPm_path : P_minus.IsPath := by
    refine Walk.IsPath.cons (Walk.IsPath.concat (hΓm_path ⟨0, h0_lt⟩) hwh_not_Γ0 hadj_0r) ?_
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    exact fun h' => h'.elim hw0_not_Γ0 hw0_ne_wh
  have hadj_br : H.Adj (π (w_cyc (finLast hh1)) (q_cyc (finQLast h))) (w_cyc (finH hh1)).1 := by
    rw [← hlast_eq]; exact hπ_wlast_qlast.symm
  have hwc_not_Bw : ∀ k : Fin (2 * h), (w_cyc k).1 ∉ B_w.support := fun k hk => by
    rcases (hBw_supp _).mp hk with h1 | h2 | h3
    · exact Finset.disjoint_left.mp hdisj_IU (w_cyc k).2 (hJ_sub _ (hΓl_mem _ h1))
    · exact hw_cyc_ne_w k h2
    · exact Finset.disjoint_left.mp hdisj_IU (w_cyc k).2 (hJ_sub _ (hΓr_mem _ h3))
  let P_plus : H.Walk (w_cyc (fin0 hh1)).1 (w_cyc (finH hh1)).1 :=
    Walk.cons hπ_w0_q0 (B_w.concat hadj_br)
  have hPp_path : P_plus.IsPath := by
    refine Walk.IsPath.cons (Walk.IsPath.concat hBw_path (hwc_not_Bw _) hadj_br) ?_
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    exact fun h' => h'.elim (hwc_not_Bw _) hw0_ne_wh
  refine ⟨⟨_, _, hw0_ne_wh, P_minus, P_plus, hPm_path, hPp_path⟩, fun x => ?_, fun x => ?_⟩
  · rw [hVfixed_mem x, hU₀_def]
    simp only [P_minus, Γ0, Walk.support_cons, List.mem_cons, Walk.support_concat,
      List.mem_append, List.not_mem_nil, or_false, Finset.mem_biUnion, Finset.mem_univ, true_and,
      List.mem_toFinset]
    constructor
    · rintro (h0 | hΓ | hh')
      · exact Or.inl (Or.inl h0)
      · exact Or.inr ⟨⟨0, by omega⟩, hΓ⟩
      · exact Or.inl (Or.inr (Or.inl hh'))
    · rintro ((h0 | hh' | ⟨i, _⟩) | ⟨j, hj⟩)
      · exact Or.inl h0
      · exact Or.inr (Or.inr hh')
      · have := i.isLt; omega
      · have hj0 : finEvenMid j = ⟨0, h0_lt⟩ := Fin.ext (by have := j.isLt; dsimp [finEvenMid]; omega)
        rw [hj0] at hj; exact Or.inr (Or.inl hj)
  · rw [hVfixed_mem x, hU₁_def]
    simp only [P_plus, Walk.support_cons, List.mem_cons, Walk.support_concat,
      List.mem_append, List.not_mem_nil, or_false, hBw_supp, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro (h0 | (hΓl | hxw | hΓr) | hh')
      · exact Or.inr (Or.inl (Or.inl h0))
      · exact Or.inr (Or.inr (Or.inl (Or.inl hΓl)))
      · exact Or.inl hxw
      · exact Or.inr (Or.inr (Or.inl (Or.inr hΓr)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl hh')))
    · rintro (hxw | (h0 | hh' | ⟨i, _⟩) | ((hΓl | hΓr) | ⟨j, _⟩))
      · exact Or.inr (Or.inl (Or.inr (Or.inl hxw)))
      · exact Or.inl h0
      · exact Or.inr (Or.inr hh')
      · have := i.isLt; omega
      · exact Or.inr (Or.inl (Or.inl hΓl))
      · exact Or.inr (Or.inl (Or.inr (Or.inr hΓr)))
      · have := j.isLt; omega

/-- Main path pair `(P_main^-, P_main^+)` when `h ≥ 2`, combining `hybrid_switch_main_base` and
`hybrid_switch_main_abs`. -/
private lemma hybrid_switch_case_h_ge_2 {V ι : Type*} [DecidableEq V]
    {H : SimpleGraph V} {Istar U_route : Finset V}
    (hdisj_IU : Disjoint Istar U_route)
    {J : ι → Finset V} (hJ_sub : ∀ q : ι, J q ⊆ U_route)
    (hJ_disj : Pairwise (fun q₁ q₂ : ι => Disjoint (J q₁) (J q₂)))
    {w : {x : V // x ∈ Istar}} {h : ℕ} (hh2 : 2 ≤ h)
    {q_cyc : Fin (2 * h + 1) → ι} (hq_inj : Function.Injective q_cyc)
    {w_cyc : Fin (2 * h) → {v : V // v ∈ Istar}}
    (hw_val_inj : Function.Injective (fun i => (w_cyc i).1))
    (hw0_ne_wh : (w_cyc (fin0 (one_le_of_two_le hh2))).1 ≠
                 (w_cyc (finH (one_le_of_two_le hh2))).1)
    (hw_cyc_ne_w : ∀ i, (w_cyc i).1 ≠ w.1)
    {π : {v : V // v ∈ Istar} → ι → V}
    (hπ_w0_q0 : H.Adj (w_cyc (fin0 (one_le_of_two_le hh2))).1
      (π (w_cyc (fin0 (one_le_of_two_le hh2))) (q_cyc (finQ0 h))))
    (hπ_wlast_qlast : H.Adj (w_cyc (finLast (one_le_of_two_le hh2))).1
      (π (w_cyc (finLast (one_le_of_two_le hh2))) (q_cyc (finQLast h))))
    (hπ_mid_l : ∀ k : Fin (2 * h - 1),
      H.Adj (w_cyc (finMidL k)).1 (π (w_cyc (finMidL k)) (q_cyc (finMidQ k))))
    (hπ_mid_r : ∀ k : Fin (2 * h - 1),
      H.Adj (w_cyc (finMidR k)).1 (π (w_cyc (finMidR k)) (q_cyc (finMidQ k))))
    {Γ_left : H.Walk (π w (q_cyc (finQ0 h)))
                     (π (w_cyc (fin0 (one_le_of_two_le hh2))) (q_cyc (finQ0 h)))}
    (hΓl_mem : ∀ z ∈ Γ_left.support, z ∈ J (q_cyc (finQ0 h)))
    {Γ_right : H.Walk (π (w_cyc (finLast (one_le_of_two_le hh2))) (q_cyc (finQLast h)))
                      (π w (q_cyc (finQLast h)))}
    (hΓr_mem : ∀ z ∈ Γ_right.support, z ∈ J (q_cyc (finQLast h)))
    {Γ_mid : ∀ k : Fin (2 * h - 1),
      H.Walk (π (w_cyc (finMidL k)) (q_cyc (finMidQ k)))
             (π (w_cyc (finMidR k)) (q_cyc (finMidQ k)))}
    (hΓm_path : ∀ k, (Γ_mid k).IsPath)
    (hΓm_mem : ∀ k z, z ∈ (Γ_mid k).support → z ∈ J (q_cyc (finMidQ k)))
    {B_w : H.Walk (π (w_cyc (fin0 (one_le_of_two_le hh2))) (q_cyc (finQ0 h)))
                  (π (w_cyc (finLast (one_le_of_two_le hh2))) (q_cyc (finQLast h)))}
    (hBw_path : B_w.IsPath)
    (hBw_supp : ∀ x, x ∈ B_w.support ↔ x ∈ Γ_left.support ∨ x = w.1 ∨ x ∈ Γ_right.support)
    {Q : ∀ i : Fin (h - 1), H.Walk (w_cyc (finChordL i)).1 (w_cyc (finChordR i)).1}
    (hQ_path : ∀ i, (Q i).IsPath)
    (hQ_disj : Pairwise (fun i j => ∀ x, x ∈ (Q i).support → x ∉ (Q j).support))
    (hQ_not_w : ∀ i, w.1 ∉ (Q i).support)
    (hQ_not_w0 : ∀ i, (w_cyc (fin0 (one_le_of_two_le hh2))).1 ∉ (Q i).support)
    (hQ_not_wh : ∀ i, (w_cyc (finH (one_le_of_two_le hh2))).1 ∉ (Q i).support)
    (hQ_not_qcyc : ∀ i (j : Fin (2 * h + 1)) x, x ∈ (Q i).support → x ∉ J (q_cyc j))
    {V_fixed U₀ U₁ : Finset V}
    (hVfixed_mem : ∀ x, x ∈ V_fixed ↔
      x = (w_cyc (fin0 (one_le_of_two_le hh2))).1 ∨
      x = (w_cyc (finH (one_le_of_two_le hh2))).1 ∨
      ∃ i : Fin (h - 1), x ∈ (Q i).support)
    (hU₀_def : U₀ = Finset.univ.biUnion (fun j : Fin h => (Γ_mid (finEvenMid j)).support.toFinset))
    (hU₁_def : U₁ = Γ_left.support.toFinset ∪ Γ_right.support.toFinset ∪
      Finset.univ.biUnion (fun j : Fin (h - 1) => (Γ_mid (finOddMid j)).support.toFinset)) :
    ∃ mainPair : AbsorberPathPair H,
      (∀ x, x ∈ mainPair.base.support ↔ x ∈ V_fixed ∨ x ∈ U₀) ∧
      (∀ x, x ∈ mainPair.abs.support ↔ x = w.1 ∨ x ∈ V_fixed ∨ x ∈ U₁) := by
  have hBw_mem : ∀ x, x ∈ B_w.support →
      x ∈ J (q_cyc (finQ0 h)) ∨ x = w.1 ∨ x ∈ J (q_cyc (finQLast h)) := by
    intro x hx
    rcases (hBw_supp x).mp hx with h1 | h2 | h3
    · exact Or.inl (hΓl_mem x h1)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (hΓr_mem x h3))
  obtain ⟨P_minus, hPm_path, hPm_supp⟩ :=
    hybrid_switch_main_base hdisj_IU hJ_sub hJ_disj hh2 hq_inj hw_val_inj
      hπ_mid_l hπ_mid_r Γ_mid hΓm_path hΓm_mem Q hQ_path hQ_disj hQ_not_w0 hQ_not_wh hQ_not_qcyc
  obtain ⟨P_plus, hPp_path, hPp_supp⟩ :=
    hybrid_switch_main_abs hdisj_IU hJ_sub hJ_disj hh2 hq_inj hw_val_inj hw_cyc_ne_w
      hπ_w0_q0 hπ_wlast_qlast hπ_mid_l hπ_mid_r B_w hBw_path hBw_mem
      Γ_mid hΓm_path hΓm_mem Q hQ_path hQ_disj hQ_not_w hQ_not_w0 hQ_not_wh hQ_not_qcyc
  refine ⟨⟨_, _, hw0_ne_wh, P_minus, P_plus, hPm_path, hPp_path⟩, fun x => ?_, fun x => ?_⟩
  · rw [hPm_supp x, hVfixed_mem x, hU₀_def]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
    tauto
  · rw [hPp_supp x, hVfixed_mem x, hBw_supp x, hU₁_def]
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
    tauto

/-- Disjointness and containment properties of `V_fixed`, `U₀`, `U₁`, `U_swap`, `S_w`. -/
private lemma hybrid_switch_disjointness {V ι : Type*} [DecidableEq V] [Fintype ι]
    {H : SimpleGraph V} {Istar U_route W_abs : Finset V}
    (hdisj_IU : Disjoint Istar U_route)
    (hdisj_IW : Disjoint Istar W_abs)
    (hdisj_UW : Disjoint U_route W_abs)
    {J : ι → Finset V} (hJ_sub : ∀ q : ι, J q ⊆ U_route)
    (hJ_disj : Pairwise (fun q₁ q₂ : ι => Disjoint (J q₁) (J q₂)))
    {A : V → Finset V} (hA_sub : ∀ v ∈ Finset.univ.biUnion J, A v ⊆ W_abs)
    {w : {x : V // x ∈ Istar}} {h : ℕ} (hh1 : 1 ≤ h)
    {q_cyc : Fin (2 * h + 1) → ι} (hq_inj : Function.Injective q_cyc)
    {w_cyc : Fin (2 * h) → {v : V // v ∈ Istar}} (hw_cyc_ne_w : ∀ i, (w_cyc i).1 ≠ w.1)
    {π : {v : V // v ∈ Istar} → ι → V}
    {Γ_left : H.Walk (π w (q_cyc (finQ0 h))) (π (w_cyc (fin0 hh1)) (q_cyc (finQ0 h)))}
    (hΓl_mem : ∀ z ∈ Γ_left.support, z ∈ J (q_cyc (finQ0 h)))
    {Γ_right : H.Walk (π (w_cyc (finLast hh1)) (q_cyc (finQLast h)))
                      (π w (q_cyc (finQLast h)))}
    (hΓr_mem : ∀ z ∈ Γ_right.support, z ∈ J (q_cyc (finQLast h)))
    {Γ_mid : ∀ k : Fin (2 * h - 1),
      H.Walk (π (w_cyc (finMidL k)) (q_cyc (finMidQ k)))
             (π (w_cyc (finMidR k)) (q_cyc (finMidQ k)))}
    (hΓm_mem : ∀ k z, z ∈ (Γ_mid k).support → z ∈ J (q_cyc (finMidQ k)))
    {Q : ∀ i : Fin (h - 1), H.Walk (w_cyc (finChordL i)).1 (w_cyc (finChordR i)).1}
    (hQ_not_w : ∀ i, w.1 ∉ (Q i).support)
    (hQ_not_qcyc : ∀ i (j : Fin (2 * h + 1)) x, x ∈ (Q i).support → x ∉ J (q_cyc j))
    (hQ_sub : ∀ i x, x ∈ (Q i).support → x ∈ (Istar.erase w.1) ∪ Finset.univ.biUnion J) :
    let V_fixed : Finset V :=
      (Finset.univ.image (fun i : Fin (2 * h) => (w_cyc i).1)) ∪
      Finset.univ.biUnion (fun i : Fin (h - 1) => (Q i).support.toFinset)
    let U₀ : Finset V :=
      Finset.univ.biUnion (fun j : Fin h => (Γ_mid (finEvenMid j)).support.toFinset)
    let U₁ : Finset V :=
      Γ_left.support.toFinset ∪ Γ_right.support.toFinset ∪
      Finset.univ.biUnion (fun j : Fin (h - 1) => (Γ_mid (finOddMid j)).support.toFinset)
    let U_swap : Finset V := U₀ ∪ U₁
    let S_w : Finset V := V_fixed ∪ U₀ ∪ U₁ ∪ U_swap.biUnion A
    (∀ x, x ∈ V_fixed ↔
      x = (w_cyc (fin0 hh1)).1 ∨ x = (w_cyc (finH hh1)).1 ∨
      ∃ i : Fin (h - 1), x ∈ (Q i).support) ∧
    U_swap ⊆ Finset.univ.biUnion J ∧
    w.1 ∉ V_fixed ∧ w.1 ∉ U₀ ∧ w.1 ∉ U₁ ∧ w.1 ∉ W_abs ∧
    Disjoint V_fixed U₀ ∧ Disjoint V_fixed U₁ ∧ Disjoint U₀ U₁ ∧
    Disjoint V_fixed W_abs ∧ Disjoint U₀ W_abs ∧ Disjoint U₁ W_abs ∧
    S_w ⊆ (Istar.erase w.1) ∪ U_route ∪ W_abs ∧
    S_w ∩ U_route ⊆ Finset.univ.biUnion J ∧
    U_swap ⊆ S_w ∩ U_route ∧
    S_w ∩ W_abs = U_swap.biUnion A := by
  intro V_fixed U₀ U₁ U_swap S_w
  have hVfixed_mem : ∀ x, x ∈ V_fixed ↔
      x = (w_cyc (fin0 hh1)).1 ∨ x = (w_cyc (finH hh1)).1 ∨
      ∃ i : Fin (h - 1), x ∈ (Q i).support := by
    intro x
    simp only [V_fixed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_biUnion, List.mem_toFinset]
    constructor
    · rintro (⟨k, rfl⟩ | ⟨i, hi⟩)
      · by_cases hk0 : k.val = 0
        · left; congr 2; exact Fin.ext hk0
        · by_cases hkh : k.val = h
          · right; left; congr 2; exact Fin.ext hkh
          · right; right
            by_cases hlt : k.val < h
            · refine ⟨⟨k.val - 1, by omega⟩, ?_⟩
              have hidx : finChordL ⟨k.val - 1, by omega⟩ = k :=
                Fin.ext (by dsimp [finChordL]; omega)
              simpa only [hidx] using (Q ⟨k.val - 1, by omega⟩).start_mem_support
            · refine ⟨⟨2 * h - k.val - 1, by have := k.isLt; omega⟩, ?_⟩
              have hidx : finChordR ⟨2 * h - k.val - 1, by have := k.isLt; omega⟩ = k :=
                Fin.ext (by dsimp [finChordR]; omega)
              simpa only [hidx] using (Q ⟨2 * h - k.val - 1, by have := k.isLt; omega⟩).end_mem_support
      · exact Or.inr (Or.inr ⟨i, hi⟩)
    · rintro (rfl | rfl | ⟨i, hi⟩)
      · exact Or.inl ⟨fin0 hh1, rfl⟩
      · exact Or.inl ⟨finH hh1, rfl⟩
      · exact Or.inr ⟨i, hi⟩
  have hU₀_sub_J : U₀ ⊆ Finset.univ.biUnion J := fun x hx => by
    rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
    exact Finset.mem_biUnion.mpr ⟨q_cyc (finMidQ (finEvenMid j)), Finset.mem_univ _,
      hΓm_mem _ x (List.mem_toFinset.mp hxj)⟩
  have hU₁_sub_J : U₁ ⊆ Finset.univ.biUnion J := fun x hx => by
    simp only [U₁, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      List.mem_toFinset] at hx
    rcases hx with (h1 | h2) | ⟨j, hj⟩
    · exact Finset.mem_biUnion.mpr ⟨q_cyc (finQ0 h), Finset.mem_univ _, hΓl_mem x h1⟩
    · exact Finset.mem_biUnion.mpr ⟨q_cyc (finQLast h), Finset.mem_univ _, hΓr_mem x h2⟩
    · exact Finset.mem_biUnion.mpr ⟨q_cyc (finMidQ (finOddMid j)), Finset.mem_univ _,
        hΓm_mem _ x hj⟩
  have hUswap_sub_J : U_swap ⊆ Finset.univ.biUnion J := Finset.union_subset hU₀_sub_J hU₁_sub_J
  have hbiJ_sub_U : Finset.univ.biUnion J ⊆ U_route := Finset.biUnion_subset.mpr fun q _ => hJ_sub q
  have hU₀_sub_U : U₀ ⊆ U_route := hU₀_sub_J.trans hbiJ_sub_U
  have hU₁_sub_U : U₁ ⊆ U_route := hU₁_sub_J.trans hbiJ_sub_U
  have hVfixed_sub : V_fixed ⊆ (Istar.erase w.1) ∪ Finset.univ.biUnion J := fun x hx => by
    rcases (hVfixed_mem x).mp hx with rfl | rfl | ⟨i, hi⟩
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hw_cyc_ne_w _, (w_cyc _).2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hw_cyc_ne_w _, (w_cyc _).2⟩)
    · exact hQ_sub i x hi
  have hdisj_f0 : Disjoint V_fixed U₀ := Finset.disjoint_left.mpr fun x hxf hx0 => by
    rcases Finset.mem_biUnion.mp hx0 with ⟨j, _, hxj⟩
    have hxJ := hΓm_mem _ x (List.mem_toFinset.mp hxj)
    rcases (hVfixed_mem x).mp hxf with rfl | rfl | ⟨i, hi⟩
    · exact Finset.disjoint_left.mp hdisj_IU (w_cyc _).2 (hJ_sub _ hxJ)
    · exact Finset.disjoint_left.mp hdisj_IU (w_cyc _).2 (hJ_sub _ hxJ)
    · exact hQ_not_qcyc i (finMidQ (finEvenMid j)) x hi hxJ
  have hdisj_f1 : Disjoint V_fixed U₁ := Finset.disjoint_left.mpr fun x hxf hx1 => by
    have hcases : ∃ j : Fin (2 * h + 1), x ∈ J (q_cyc j) := by
      simp only [U₁, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        List.mem_toFinset] at hx1
      rcases hx1 with (h1 | h2) | ⟨j, hj⟩
      · exact ⟨finQ0 h, hΓl_mem x h1⟩
      · exact ⟨finQLast h, hΓr_mem x h2⟩
      · exact ⟨finMidQ (finOddMid j), hΓm_mem _ x hj⟩
    rcases hcases with ⟨j, hxJ⟩
    rcases (hVfixed_mem x).mp hxf with rfl | rfl | ⟨i, hi⟩
    · exact Finset.disjoint_left.mp hdisj_IU (w_cyc _).2 (hJ_sub _ hxJ)
    · exact Finset.disjoint_left.mp hdisj_IU (w_cyc _).2 (hJ_sub _ hxJ)
    · exact hQ_not_qcyc i j x hi hxJ
  have hdisj_01 : Disjoint U₀ U₁ := Finset.disjoint_left.mpr fun x hx0 hx1 => by
    rcases Finset.mem_biUnion.mp hx0 with ⟨j₀, _, hxj₀⟩
    have hxJ0 := hΓm_mem _ x (List.mem_toFinset.mp hxj₀)
    simp only [U₁, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      List.mem_toFinset] at hx1
    rcases hx1 with (h1 | h2) | ⟨j₁, hj₁⟩
    · exact Finset.disjoint_left.mp (hJ_disj fun hEq => by
        have := congrArg Fin.val (hq_inj hEq); dsimp [finMidQ, finEvenMid, finQ0] at this; omega)
        hxJ0 (hΓl_mem x h1)
    · exact Finset.disjoint_left.mp (hJ_disj fun hEq => by
        have := congrArg Fin.val (hq_inj hEq); dsimp [finMidQ, finEvenMid, finQLast] at this; omega)
        hxJ0 (hΓr_mem x h2)
    · exact Finset.disjoint_left.mp (hJ_disj fun hEq => by
        have := congrArg Fin.val (hq_inj hEq); dsimp [finMidQ, finEvenMid, finOddMid] at this; omega)
        hxJ0 (hΓm_mem _ x hj₁)
  have hdisj_fW : Disjoint V_fixed W_abs := Finset.disjoint_left.mpr fun x hxf hxW => by
    rcases Finset.mem_union.mp (hVfixed_sub hxf) with hxI | hxJ
    · exact Finset.disjoint_left.mp hdisj_IW (Finset.mem_erase.mp hxI).2 hxW
    · exact Finset.disjoint_left.mp hdisj_UW (hbiJ_sub_U hxJ) hxW
  have hdisj_0W : Disjoint U₀ W_abs := hdisj_UW.mono_left hU₀_sub_U
  have hdisj_1W : Disjoint U₁ W_abs := hdisj_UW.mono_left hU₁_sub_U
  refine ⟨hVfixed_mem, hUswap_sub_J, ?_,
    fun hm => Finset.disjoint_left.mp hdisj_IU w.2 (hU₀_sub_U hm),
    fun hm => Finset.disjoint_left.mp hdisj_IU w.2 (hU₁_sub_U hm),
    fun hm => Finset.disjoint_left.mp hdisj_IW w.2 hm,
    hdisj_f0, hdisj_f1, hdisj_01, hdisj_fW, hdisj_0W, hdisj_1W, ?_, ?_, ?_, ?_⟩
  · rw [hVfixed_mem]
    rintro (h1 | h2 | ⟨i, hi⟩)
    · exact hw_cyc_ne_w _ h1.symm
    · exact hw_cyc_ne_w _ h2.symm
    · exact hQ_not_w i hi
  · intro x hx
    simp only [S_w, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with ((hf | h0) | h1) | ⟨v, hv, hxA⟩
    · rcases Finset.mem_union.mp (hVfixed_sub hf) with hI | hJ
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hI)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hbiJ_sub_U hJ))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hU₀_sub_U h0))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hU₁_sub_U h1))
    · exact Finset.mem_union_right _ (hA_sub v (hUswap_sub_J hv) hxA)
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxS, hxU⟩
    simp only [S_w, Finset.mem_union, Finset.mem_biUnion] at hxS
    rcases hxS with ((hf | h0) | h1) | ⟨v, hv, hxA⟩
    · rcases Finset.mem_union.mp (hVfixed_sub hf) with hI | hJ
      · exact (Finset.disjoint_left.mp hdisj_IU (Finset.mem_erase.mp hI).2 hxU).elim
      · exact hJ
    · exact hU₀_sub_J h0
    · exact hU₁_sub_J h1
    · exact (Finset.disjoint_left.mp hdisj_UW hxU (hA_sub v (hUswap_sub_J hv) hxA)).elim
  · intro x hx
    refine Finset.mem_inter.mpr ⟨?_, hbiJ_sub_U (hUswap_sub_J hx)⟩
    rcases Finset.mem_union.mp hx with h0 | h1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h0))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
  · ext x
    simp only [S_w, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ⟨((hf | h0) | h1) | hbi, hxW⟩
      · exact (Finset.disjoint_left.mp hdisj_fW hf hxW).elim
      · exact (Finset.disjoint_left.mp hdisj_0W h0 hxW).elim
      · exact (Finset.disjoint_left.mp hdisj_1W h1 hxW).elim
      · exact hbi
    · rintro ⟨v, hv, hxA⟩
      exact ⟨Or.inr ⟨v, hv, hxA⟩, hA_sub v (hUswap_sub_J hv) hxA⟩

/-- Cardinality bounds `|S_w ∩ Istar| ≤ srest d` and `|S_w ∩ U_route| ≤ sroute d D₁`. -/
private lemma hybrid_switch_card_bounds {V ι : Type*} [DecidableEq V] [Fintype ι]
    {d D₁ : ℕ} (hd : 77 ≤ d)
    {H : SimpleGraph V} {Istar U_route W_abs : Finset V}
    (hdisj_IU : Disjoint Istar U_route)
    (hdisj_IW : Disjoint Istar W_abs)
    (hdisj_UW : Disjoint U_route W_abs)
    {J : ι → Finset V}
    {A : V → Finset V} (hA_sub : ∀ v ∈ Finset.univ.biUnion J, A v ⊆ W_abs)
    {w : {x : V // x ∈ Istar}} {h : ℕ} (hh1 : 1 ≤ h) (hhd : h ≤ d / 2)
    {q_cyc : Fin (2 * h + 1) → ι} {w_cyc : Fin (2 * h) → {v : V // v ∈ Istar}}
    {π : {v : V // v ∈ Istar} → ι → V}
    {Γ_left : H.Walk (π w (q_cyc (finQ0 h))) (π (w_cyc (fin0 hh1)) (q_cyc (finQ0 h)))}
    (hΓl_len : Γ_left.length ≤ D₁)
    {Γ_right : H.Walk (π (w_cyc (finLast hh1)) (q_cyc (finQLast h)))
                      (π w (q_cyc (finQLast h)))}
    (hΓr_len : Γ_right.length ≤ D₁)
    {Γ_mid : ∀ k : Fin (2 * h - 1),
      H.Walk (π (w_cyc (finMidL k)) (q_cyc (finMidQ k)))
             (π (w_cyc (finMidR k)) (q_cyc (finMidQ k)))}
    (hΓm_len : ∀ k, (Γ_mid k).length ≤ D₁)
    {Q : ∀ i : Fin (h - 1), H.Walk (w_cyc (finChordL i)).1 (w_cyc (finChordR i)).1}
    (hQ_Icard : ∀ i, ((Q i).support.toFinset ∩ Istar).card ≤ d / 2 + 1)
    (hQ_Ucard : ∀ i, ((Q i).support.toFinset ∩ U_route).card ≤ (d / 2) * (D₁ + 1))
    {V_fixed U₀ U₁ U_swap S_w : Finset V}
    (hVfixed_def : V_fixed = (Finset.univ.image (fun i : Fin (2 * h) => (w_cyc i).1)) ∪
      Finset.univ.biUnion (fun i : Fin (h - 1) => (Q i).support.toFinset))
    (hU₀_def : U₀ = Finset.univ.biUnion (fun j : Fin h => (Γ_mid (finEvenMid j)).support.toFinset))
    (hU₁_def : U₁ = Γ_left.support.toFinset ∪ Γ_right.support.toFinset ∪
      Finset.univ.biUnion (fun j : Fin (h - 1) => (Γ_mid (finOddMid j)).support.toFinset))
    (hUswap_sub_J : U_swap ⊆ Finset.univ.biUnion J)
    (hSw_def : S_w = V_fixed ∪ U₀ ∪ U₁ ∪ U_swap.biUnion A)
    (hU₀_sub_U : U₀ ⊆ U_route) (hU₁_sub_U : U₁ ⊆ U_route) :
    (S_w ∩ Istar).card ≤ srest d ∧ (S_w ∩ U_route).card ≤ sroute d D₁ := by
  have hd2 : 2 * (d / 2) ≤ d := Nat.mul_div_le d 2
  constructor
  · have hSw_I_sub : S_w ∩ Istar ⊆
        (Finset.univ.image (fun i : Fin (2 * h) => (w_cyc i).1)) ∪
        Finset.univ.biUnion (fun i : Fin (h - 1) => (Q i).support.toFinset ∩ Istar) := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxS, hxI⟩
      rw [hSw_def] at hxS
      simp only [Finset.mem_union, Finset.mem_biUnion] at hxS
      rcases hxS with ((hf | h0) | h1) | ⟨v, hv, hxA⟩
      · rw [hVfixed_def] at hf
        rcases Finset.mem_union.mp hf with hwc | hQ'
        · exact Finset.mem_union_left _ hwc
        · rcases Finset.mem_biUnion.mp hQ' with ⟨i, _, hxi⟩
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hxi, hxI⟩⟩)
      · exact (Finset.disjoint_left.mp hdisj_IU hxI (hU₀_sub_U h0)).elim
      · exact (Finset.disjoint_left.mp hdisj_IU hxI (hU₁_sub_U h1)).elim
      · exact (Finset.disjoint_left.mp hdisj_IW hxI (hA_sub v (hUswap_sub_J hv) hxA)).elim
    have hwc_card : (Finset.univ.image (fun i : Fin (2 * h) => (w_cyc i).1)).card ≤ 2 * h :=
      le_trans Finset.card_image_le (by simp)
    have hQ_I_sum :
        (Finset.univ.biUnion (fun i : Fin (h - 1) => (Q i).support.toFinset ∩ Istar)).card ≤
          (h - 1) * (d / 2 + 1) :=
      calc (Finset.univ.biUnion (fun i : Fin (h - 1) => (Q i).support.toFinset ∩ Istar)).card
          ≤ ∑ i : Fin (h - 1), ((Q i).support.toFinset ∩ Istar).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin (h - 1), (d / 2 + 1) := Finset.sum_le_sum fun i _ => hQ_Icard i
        _ = (h - 1) * (d / 2 + 1) := by simp
    have h1 := Finset.card_le_card hSw_I_sub
    have h2 := Finset.card_union_le
      (Finset.univ.image (fun i : Fin (2 * h) => (w_cyc i).1))
      (Finset.univ.biUnion (fun i : Fin (h - 1) => (Q i).support.toFinset ∩ Istar))
    have h3 : (h - 1) * (d / 2 + 1) ≤ (d / 2) * (d / 2 + 1) := Nat.mul_le_mul_right _ (by omega)
    unfold srest; nlinarith
  · have hU_cover : S_w ∩ U_route ⊆
        (Γ_left.support.toFinset ∪ Γ_right.support.toFinset ∪
          Finset.univ.biUnion (fun k : Fin (2 * h - 1) => (Γ_mid k).support.toFinset)) ∪
        Finset.univ.biUnion (fun i : Fin (h - 1) => (Q i).support.toFinset ∩ U_route) := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxS, hxU⟩
      rw [hSw_def] at hxS
      simp only [Finset.mem_union, Finset.mem_biUnion] at hxS
      rcases hxS with ((hf | h0) | h1) | ⟨v, hv, hxA⟩
      · rw [hVfixed_def] at hf
        rcases Finset.mem_union.mp hf with hwc | hQ'
        · rcases Finset.mem_image.mp hwc with ⟨k, _, rfl⟩
          exact (Finset.disjoint_left.mp hdisj_IU (w_cyc k).2 hxU).elim
        · rcases Finset.mem_biUnion.mp hQ' with ⟨i, _, hxi⟩
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hxi, hxU⟩⟩)
      · rw [hU₀_def] at h0
        rcases Finset.mem_biUnion.mp h0 with ⟨j, _, hxj⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨finEvenMid j, Finset.mem_univ _, hxj⟩))
      · rw [hU₁_def] at h1
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at h1
        rcases h1 with (hl | hr) | ⟨j, hj⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hl))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hr))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨finOddMid j, Finset.mem_univ _, hj⟩))
      · exact (Finset.disjoint_left.mp hdisj_UW hxU (hA_sub v (hUswap_sub_J hv) hxA)).elim
    have hΓl_card : Γ_left.support.toFinset.card ≤ D₁ + 1 :=
      le_trans (List.toFinset_card_le _) (by rw [Walk.length_support]; omega)
    have hΓr_card : Γ_right.support.toFinset.card ≤ D₁ + 1 :=
      le_trans (List.toFinset_card_le _) (by rw [Walk.length_support]; omega)
    have hΓm_sum :
        (Finset.univ.biUnion (fun k : Fin (2 * h - 1) => (Γ_mid k).support.toFinset)).card ≤
          (2 * h - 1) * (D₁ + 1) :=
      calc (Finset.univ.biUnion (fun k : Fin (2 * h - 1) => (Γ_mid k).support.toFinset)).card
          ≤ ∑ k : Fin (2 * h - 1), (Γ_mid k).support.toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _k : Fin (2 * h - 1), (D₁ + 1) := Finset.sum_le_sum fun k _ =>
            le_trans (List.toFinset_card_le _) (by rw [Walk.length_support]; exact Nat.add_le_add_right (hΓm_len k) 1)
        _ = (2 * h - 1) * (D₁ + 1) := by simp
    have hQ_U_sum :
        (Finset.univ.biUnion (fun i : Fin (h - 1) => (Q i).support.toFinset ∩ U_route)).card ≤
          (h - 1) * (d / 2) * (D₁ + 1) :=
      calc (Finset.univ.biUnion (fun i : Fin (h - 1) => (Q i).support.toFinset ∩ U_route)).card
          ≤ ∑ i : Fin (h - 1), ((Q i).support.toFinset ∩ U_route).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin (h - 1), ((d / 2) * (D₁ + 1)) := Finset.sum_le_sum fun i _ => hQ_Ucard i
        _ = (h - 1) * ((d / 2) * (D₁ + 1)) := by simp
        _ = (h - 1) * (d / 2) * (D₁ + 1) := (Nat.mul_assoc _ _ _).symm
    have h1 := Finset.card_le_card hU_cover
    have h2 := Finset.card_union_le
      (Γ_left.support.toFinset ∪ Γ_right.support.toFinset ∪
        Finset.univ.biUnion (fun k : Fin (2 * h - 1) => (Γ_mid k).support.toFinset))
      (Finset.univ.biUnion (fun i : Fin (h - 1) => (Q i).support.toFinset ∩ U_route))
    have h3 := Finset.card_union_le
      (Γ_left.support.toFinset ∪ Γ_right.support.toFinset)
      (Finset.univ.biUnion (fun k : Fin (2 * h - 1) => (Γ_mid k).support.toFinset))
    have h4 := Finset.card_union_le Γ_left.support.toFinset Γ_right.support.toFinset
    have htot_count : 2 + (2 * h - 1) + (h - 1) * (d / 2) ≤ d ^ 2 := by
      have hmul : (h - 1) * (d / 2) ≤ (d / 2) * (d / 2) := Nat.mul_le_mul_right _ (by omega)
      have h2h : 2 + (2 * h - 1) = 2 * h + 1 := by omega
      nlinarith
    have htot_mul : (2 + (2 * h - 1) + (h - 1) * (d / 2)) * (D₁ + 1) ≤ d ^ 2 * (D₁ + 1) :=
      Nat.mul_le_mul_right (D₁ + 1) htot_count
    have hexpand :
        (D₁ + 1) + (D₁ + 1) + (2 * h - 1) * (D₁ + 1) + (h - 1) * (d / 2) * (D₁ + 1) =
          (2 + (2 * h - 1) + (h - 1) * (d / 2)) * (D₁ + 1) := by ring
    unfold sroute; omega

/-! ### 7. Main Theorem: Lemma 4.2 (`exists_hybrid_multipath_switch`) -/

/-- **Lemma 4.2 (Hybrid multi-path reflection switch):**
Given pairwise disjoint vertex sets `Istar, U_route, W_abs`, bounded-diameter pairwise disjoint
clusters `J q ⊆ U_route`, private pairwise disjoint simple absorbers `A v ⊆ W_abs` for every
`v ∈ ⋃ J q`, and a `(d, shyb d)`-robust bipartite auxiliary graph `J_aux` on `Istar ⊕ ι` with
minimum degree `> shyb d` and pairwise distinct portals `π x q ∈ J q ∩ N_H(x)`, every root
`w ∈ Istar` admits a multi-path absorber on a support `S_w ⊆ (Istar \ {w}) ∪ U_route ∪ W_abs`
with `|S_w ∩ Istar| ≤ srest d`, `|S_w ∩ U_route| ≤ sroute d D₁`, and `S_w ∩ W_abs = U_swap.biUnion A`
for some `U_swap ⊆ S_w ∩ U_route`. -/
-- `_hD₁`, `_hJ_ne`, `_hπ_inj` are retained for verbatim Lemma 4.2 parity; the proof establishes
-- the strictly stronger statement without using them.
theorem exists_hybrid_multipath_switch {V ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (n D₁ : ℕ) (hn : 5 ≤ n) (_hD₁ : 1 ≤ D₁)
    (H : SimpleGraph V) (Istar U_route W_abs : Finset V)
    (hdisj_IU : Disjoint Istar U_route)
    (hdisj_IW : Disjoint Istar W_abs)
    (hdisj_UW : Disjoint U_route W_abs)
    (J : ι → Finset V)
    (hJ_sub : ∀ q : ι, J q ⊆ U_route)
    (_hJ_ne : ∀ q : ι, (J q).Nonempty)
    (hJ_disj : Pairwise (fun q₁ q₂ : ι => Disjoint (J q₁) (J q₂)))
    (hJ_diam : ∀ (q : ι) (a b : {x : V // x ∈ J q}),
      ∃ p : (H.induce (J q : Set V)).Walk a b, p.IsPath ∧ p.length ≤ D₁)
    (A : V → Finset V)
    (hA_abs : ∀ v ∈ Finset.univ.biUnion J, Absorber H v (A v))
    (hA_sub : ∀ v ∈ Finset.univ.biUnion J, A v ⊆ W_abs)
    (hA_disj : ∀ u ∈ Finset.univ.biUnion J, ∀ v ∈ Finset.univ.biUnion J,
      u ≠ v → Disjoint (A u) (A v))
    (J_aux : SimpleGraph ({x : V // x ∈ Istar} ⊕ ι))
    (hJaux_bip : ∀ a b, J_aux.Adj a b → (a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft))
    (hJaux_rob : IsRobust J_aux (Daux n) (shyb (Daux n)))
    (hJaux_deg : ∀ z, shyb (Daux n) < Nat.card (J_aux.neighborSet z))
    (π : {x : V // x ∈ Istar} → ι → V)
    (hπ_spec : ∀ (x : {v : V // v ∈ Istar}) (q : ι),
      J_aux.Adj (Sum.inl x) (Sum.inr q) → π x q ∈ J q ∧ H.Adj x.1 (π x q))
    (_hπ_inj : ∀ (x₁ x₂ : {v : V // v ∈ Istar}) (q₁ q₂ : ι),
      J_aux.Adj (Sum.inl x₁) (Sum.inr q₁) → J_aux.Adj (Sum.inl x₂) (Sum.inr q₂) →
      π x₁ q₁ = π x₂ q₂ → x₁ = x₂ ∧ q₁ = q₂)
    (w : {x : V // x ∈ Istar}) :
    ∃ S_w U_swap : Finset V,
      MultiPathAbsorber H w.1 S_w ∧
      S_w ⊆ (Istar.erase w.1) ∪ U_route ∪ W_abs ∧
      (S_w ∩ Istar).card ≤ srest (Daux n) ∧
      S_w ∩ U_route ⊆ Finset.univ.biUnion J ∧
      (S_w ∩ U_route).card ≤ sroute (Daux n) D₁ ∧
      U_swap ⊆ S_w ∩ U_route ∧
      S_w ∩ W_abs = U_swap.biUnion A := by
  classical
  have hd : 77 ≤ Daux n := Daux_ge_of_five_le hn
  obtain ⟨h, hh1, q_cyc, w_cyc, C_verts, hhd, hq_inj, hw_inj, hw_cyc_ne_w,
      hadj_w_q0, hadj_w_qlast, hadj_w0_q0, hadj_wlast_qlast, hadj_mid_l, hadj_mid_r,
      hC_card, hC_w, hC_q, hC_wc⟩ :=
    unpack_aux_cycle hd hJaux_bip hJaux_rob hJaux_deg w
  obtain ⟨Γ_left, Γ_right, Γ_mid, B_w, _hΓl_path, hΓl_len, hΓl_mem, _hΓr_path, hΓr_len, hΓr_mem,
      hΓm_path, hΓm_len, hΓm_mem, hBw_path, hBw_supp⟩ :=
    build_cycle_cluster_paths_and_bridge hdisj_IU hJ_sub hJ_disj hJ_diam hπ_spec hh1 hq_inj
      hadj_w_q0 hadj_w_qlast hadj_w0_q0 hadj_wlast_qlast hadj_mid_l hadj_mid_r
  obtain ⟨Q, hQ_path, hQ_disj, hQ_not_w, hQ_not_w0, hQ_not_wh, hQ_not_qcyc, hQ_sub,
      hQ_Icard, hQ_Ucard⟩ :=
    route_and_lift_hybrid_chords hd hdisj_IU hJ_sub hJ_disj hJ_diam hJaux_bip hJaux_rob hπ_spec
      hh1 hhd hw_inj hw_cyc_ne_w hC_card hC_w hC_q hC_wc
  let V_fixed : Finset V :=
    (Finset.univ.image (fun i : Fin (2 * h) => (w_cyc i).1)) ∪
    Finset.univ.biUnion (fun i : Fin (h - 1) => (Q i).support.toFinset)
  let U₀ : Finset V :=
    Finset.univ.biUnion (fun j : Fin h => (Γ_mid (finEvenMid j)).support.toFinset)
  let U₁ : Finset V :=
    Γ_left.support.toFinset ∪ Γ_right.support.toFinset ∪
    Finset.univ.biUnion (fun j : Fin (h - 1) => (Γ_mid (finOddMid j)).support.toFinset)
  let U_swap : Finset V := U₀ ∪ U₁
  let S_w : Finset V := V_fixed ∪ U₀ ∪ U₁ ∪ U_swap.biUnion A
  obtain ⟨hVfixed_mem, hUswap_sub_J, hw_not_f, hw_not_0, hw_not_1, hw_not_W,
      hdisj_f0, hdisj_f1, hdisj_01, hdisj_fW, hdisj_0W, hdisj_1W,
      hSw_sub, hSw_U_sub_J, hUswap_sub_SwU, hSw_W_eq⟩ :=
    hybrid_switch_disjointness hdisj_IU hdisj_IW hdisj_UW hJ_sub hJ_disj hA_sub hh1 hq_inj
      hw_cyc_ne_w hΓl_mem hΓr_mem hΓm_mem hQ_not_w hQ_not_qcyc hQ_sub
  have hbiJ_sub_U : Finset.univ.biUnion J ⊆ U_route := Finset.biUnion_subset.mpr fun q _ => hJ_sub q
  obtain ⟨hSw_I_card, hSw_U_card⟩ :=
    hybrid_switch_card_bounds hd hdisj_IU hdisj_IW hdisj_UW hA_sub hh1 hhd
      hΓl_len hΓr_len hΓm_len hQ_Icard hQ_Ucard rfl rfl rfl hUswap_sub_J rfl
      ((Finset.subset_union_left.trans hUswap_sub_J).trans hbiJ_sub_U)
      ((Finset.subset_union_right.trans hUswap_sub_J).trans hbiJ_sub_U)
  have hw_val_inj : Function.Injective (fun i : Fin (2 * h) => (w_cyc i).1) :=
    Subtype.val_injective.comp hw_inj
  have hw0_ne_wh : (w_cyc (fin0 hh1)).1 ≠ (w_cyc (finH hh1)).1 := fun hEq => by
    have := congrArg Fin.val (hw_val_inj hEq); dsimp [fin0, finH] at this; omega
  obtain ⟨mainPair, hmain_base, hmain_abs⟩ : ∃ mainPair : AbsorberPathPair H,
      (∀ x, x ∈ mainPair.base.support ↔ x ∈ V_fixed ∨ x ∈ U₀) ∧
      (∀ x, x ∈ mainPair.abs.support ↔ x = w.1 ∨ x ∈ V_fixed ∨ x ∈ U₁) := by
    by_cases hh1_eq : h = 1
    · exact hybrid_switch_case_h1 hdisj_IU hJ_sub hh1 hh1_eq hw0_ne_wh hw_cyc_ne_w
        (hπ_spec _ _ hadj_w0_q0).2 (hπ_spec _ _ hadj_wlast_qlast).2
        (fun k => (hπ_spec _ _ (hadj_mid_l k)).2) (fun k => (hπ_spec _ _ (hadj_mid_r k)).2)
        hΓl_mem hΓr_mem hΓm_path hΓm_mem hBw_path hBw_supp hVfixed_mem rfl rfl
    · have hh2 : 2 ≤ h := by omega
      exact hybrid_switch_case_h_ge_2 hdisj_IU hJ_sub hJ_disj hh2 hq_inj hw_val_inj
        hw0_ne_wh hw_cyc_ne_w (hπ_spec _ _ hadj_w0_q0).2 (hπ_spec _ _ hadj_wlast_qlast).2
        (fun k => (hπ_spec _ _ (hadj_mid_l k)).2) (fun k => (hπ_spec _ _ (hadj_mid_r k)).2)
        hΓl_mem hΓr_mem hΓm_path hΓm_mem hBw_path hBw_supp
        hQ_path hQ_disj hQ_not_w hQ_not_w0 hQ_not_wh hQ_not_qcyc hVfixed_mem rfl rfl
  have hmpa : MultiPathAbsorber H w.1 S_w :=
    multiPathAbsorber_of_reverse_absorption
      hw_not_f hw_not_0 hw_not_1 hw_not_W
      hdisj_f0 hdisj_f1 hdisj_01 hdisj_fW hdisj_0W hdisj_1W
      A (fun v hv => hA_abs v (hUswap_sub_J hv))
      (fun v hv => hA_sub v (hUswap_sub_J hv))
      (fun u hu v hv => hA_disj u (hUswap_sub_J hu) v (hUswap_sub_J hv))
      mainPair hmain_base hmain_abs
  exact ⟨S_w, U_swap, hmpa, hSw_sub, hSw_I_card, hSw_U_sub_J, hSw_U_card, hUswap_sub_SwU, hSw_W_eq⟩

end HybridSwitch

end SubSqrtToughness
