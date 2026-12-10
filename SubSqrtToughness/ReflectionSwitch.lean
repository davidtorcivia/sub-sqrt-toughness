import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import SubSqrtToughness.Defs

/-!
# Odd-Cycle & Reflection-Switch Absorber Machinery

Deterministic combinatorial absorber constructions for `SubSqrtToughness`:
1. Combinatorial `ℤ / (2k)` reflection switch (`reflectionSwitch_paths`).
2. Path expansion of an odd cycle with pairwise disjoint reflection chords
   (`absorber_of_oddCycle_and_chords`).
3. Short odd cycle extraction from nonbipartiteness and bounded diameter
   (`exists_short_oddCycle_of_nonbipartite`).
4. Local reflection-switch absorber inside a robust piece (`local_reflection_absorber`).
5. Ported reflection-switch absorber via three ports (`ported_reflection_absorber`).
6. Finite pigeonhole rooted selection (`exists_ported_piece_of_counting`) and the complete
   deterministic rooted absorber theorem (`rooted_absorber_of_finite_budget`).
-/

namespace SubSqrtToughness

open SimpleGraph Finset

/-! ## 1. Combinatorial `ℤ / (2k)` Reflection Switch -/

section ReflectionSwitch

/-- Chord adjacency on `Fin (2 * k)`: pairs `j` with `2 * k - j` for `1 ≤ j < k`. -/
def chordAdj (k : ℕ) (u v : Fin (2 * k)) : Prop :=
  u ≠ v ∧ u.val + v.val = 2 * k

/-- Even alternating matching `{(0, 1), (2, 3), ..., (2k - 2, 2k - 1)}` on `Fin (2 * k)`. -/
def evenMatchAdj (k : ℕ) (u v : Fin (2 * k)) : Prop :=
  (u.val % 2 = 0 ∧ v.val = u.val + 1) ∨ (v.val % 2 = 0 ∧ u.val = v.val + 1)

/-- Odd alternating matching `{(0, 2k - 1)} ∪ {(1, 2), (3, 4), ..., (2k - 3, 2k - 2)}`
on `Fin (2 * k)`. -/
def oddMatchAdj (k : ℕ) (u v : Fin (2 * k)) : Prop :=
  (u.val = 0 ∧ v.val = 2 * k - 1) ∨
  (v.val = 0 ∧ u.val = 2 * k - 1) ∨
  (u.val % 2 = 1 ∧ v.val = u.val + 1) ∨
  (v.val % 2 = 1 ∧ u.val = v.val + 1)

/-- Base reflection-switch graph on `Fin (2 * k)`: chords together with the even matching. -/
def reflectionGraphBase (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj u v := chordAdj k u v ∨ evenMatchAdj k u v
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hne, hsum⟩ | (⟨he, hv⟩ | ⟨he, hu⟩)
    · exact Or.inl ⟨hne.symm, by omega⟩
    · exact Or.inr (Or.inr ⟨he, hv⟩)
    · exact Or.inr (Or.inl ⟨he, hu⟩)⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨hne, _⟩ | (⟨_, hv⟩ | ⟨_, hu⟩)
    · exact hne rfl
    · omega
    · omega⟩

/-- Reflected (absorbing) switch graph on `Fin (2 * k)`: chords together with `(0, 2k - 1)`
and the odd matching. -/
def reflectionGraphAbs (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj u v := chordAdj k u v ∨ oddMatchAdj k u v
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hne, hsum⟩ | h
    · exact Or.inl ⟨hne.symm, by omega⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨hne, _⟩ | h
    · exact hne rfl
    · rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega⟩

/-- Reflection `i ↦ -i (mod 2k)` on `Fin (2 * k)`. -/
def reflectFin (k : ℕ) : Fin (2 * k) ≃ Fin (2 * k) where
  toFun i := if h : i.val = 0 then ⟨0, by omega⟩ else ⟨2 * k - i.val, by omega⟩
  invFun i := if h : i.val = 0 then ⟨0, by omega⟩ else ⟨2 * k - i.val, by omega⟩
  left_inv i := by
    by_cases h : i.val = 0
    · apply Fin.ext; simp [h]
    · apply Fin.ext
      have hne : 2 * k - i.val ≠ 0 := by omega
      simp [h, hne]
      omega
  right_inv i := by
    by_cases h : i.val = 0
    · apply Fin.ext; simp [h]
    · apply Fin.ext
      have hne : 2 * k - i.val ≠ 0 := by omega
      simp [h, hne]
      omega

lemma reflectFin_val {k : ℕ} (i : Fin (2 * k)) :
    (reflectFin k i).val = if i.val = 0 then 0 else 2 * k - i.val := by
  dsimp only [reflectFin, Equiv.coe_fn_mk]
  split_ifs <;> rfl

lemma reflectFin_zero {k : ℕ} (hk : 0 < k) :
    reflectFin k ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  apply Fin.ext
  simp [reflectFin_val]

lemma reflectFin_mid {k : ℕ} (hk : 0 < k) :
    reflectFin k ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
  apply Fin.ext
  have hne : k ≠ 0 := by omega
  simp [reflectFin_val, hne]
  omega

/-- Reflection is a graph isomorphism from `reflectionGraphBase k` to `reflectionGraphAbs k`. -/
def reflectionIso (k : ℕ) : reflectionGraphBase k ≃g reflectionGraphAbs k where
  toEquiv := reflectFin k
  map_rel_iff' := by
    intro u v
    change (chordAdj k (reflectFin k u) (reflectFin k v) ∨
      oddMatchAdj k (reflectFin k u) (reflectFin k v)) ↔
      (chordAdj k u v ∨ evenMatchAdj k u v)
    have hru := reflectFin_val u
    have hrv := reflectFin_val v
    have hchord : chordAdj k (reflectFin k u) (reflectFin k v) ↔ chordAdj k u v := by
      simp only [chordAdj, ne_eq, Fin.ext_iff, hru, hrv]
      split_ifs <;> omega
    have hmatch : oddMatchAdj k (reflectFin k u) (reflectFin k v) ↔ evenMatchAdj k u v := by
      by_cases hu : u.val = 0 <;> by_cases hv : v.val = 0
      · have hru' : (reflectFin k u).val = 0 := by rw [hru]; simp [hu]
        have hrv' : (reflectFin k v).val = 0 := by rw [hrv]; simp [hv]
        simp only [oddMatchAdj, evenMatchAdj, hru', hrv']
        omega
      · have hru' : (reflectFin k u).val = 0 := by rw [hru]; simp [hu]
        have hrv' : (reflectFin k v).val = 2 * k - v.val := by rw [hrv]; simp [hv]
        simp only [oddMatchAdj, evenMatchAdj, hru', hrv']
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨by omega, by omega⟩
          · omega
          · omega
          · omega
        · rintro (⟨_, h⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨trivial, by omega⟩
          · omega
      · have hru' : (reflectFin k u).val = 2 * k - u.val := by rw [hru]; simp [hu]
        have hrv' : (reflectFin k v).val = 0 := by rw [hrv]; simp [hv]
        simp only [oddMatchAdj, evenMatchAdj, hru', hrv']
        constructor
        · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h1, h2⟩ | ⟨h, _⟩)
          · omega
          · exact Or.inr ⟨by omega, by omega⟩
          · omega
          · omega
        · rintro (⟨h1, h2⟩ | ⟨_, h⟩)
          · omega
          · exact Or.inr (Or.inl ⟨trivial, by omega⟩)
      · have hru' : (reflectFin k u).val = 2 * k - u.val := by rw [hru]; simp [hu]
        have hrv' : (reflectFin k v).val = 2 * k - v.val := by rw [hrv]; simp [hv]
        simp only [oddMatchAdj, evenMatchAdj, hru', hrv']
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · omega
          · omega
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inl ⟨by omega, by omega⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    rw [hchord, hmatch]

/-- Explicit vertex ordering `0, 1, 2k-1, 2k-2, 2, 3, ..., k` for the base Hamiltonian path
on `Fin (2 * k)`. -/
def switchSeqVal (k t : ℕ) : ℕ :=
  if t = 0 then 0
  else if t = 2 * k - 1 then k
  else if t % 2 = 1 then
    if ((t + 1) / 2) % 2 = 1 then (t + 1) / 2 else 2 * k - (t + 1) / 2
  else
    if ((t + 1) / 2) % 2 = 1 then 2 * k - (t + 1) / 2 else (t + 1) / 2

lemma switchSeqVal_lt {k t : ℕ} (hk : 2 ≤ k) (ht : t < 2 * k) :
    switchSeqVal k t < 2 * k := by
  unfold switchSeqVal
  split_ifs <;> omega

lemma switchSeqVal_zero (k : ℕ) : switchSeqVal k 0 = 0 := rfl

lemma switchSeqVal_one {k : ℕ} (hk : 2 ≤ k) : switchSeqVal k 1 = 1 := by
  unfold switchSeqVal
  have h1 : (1 : ℕ) ≠ 2 * k - 1 := by omega
  simp [h1]

lemma switchSeqVal_last {k : ℕ} (hk : 2 ≤ k) : switchSeqVal k (2 * k - 1) = k := by
  unfold switchSeqVal
  have h1 : 2 * k - 1 ≠ 0 := by omega
  simp [h1]

lemma switchSeqVal_odd {k t : ℕ} (h2 : t < 2 * k - 1) (hodd : t % 2 = 1) :
    switchSeqVal k t =
      if ((t + 1) / 2) % 2 = 1 then (t + 1) / 2 else 2 * k - (t + 1) / 2 := by
  unfold switchSeqVal
  have ht0 : t ≠ 0 := by omega
  have htl : t ≠ 2 * k - 1 := by omega
  simp only [ht0, htl, hodd, ↓reduceIte]

lemma switchSeqVal_even {k t : ℕ} (h1 : 1 ≤ t) (h2 : t < 2 * k - 1) (heven : t % 2 = 0) :
    switchSeqVal k t =
      if ((t + 1) / 2) % 2 = 1 then 2 * k - (t + 1) / 2 else (t + 1) / 2 := by
  unfold switchSeqVal
  have ht0 : t ≠ 0 := by omega
  have htl : t ≠ 2 * k - 1 := by omega
  have hnotodd : t % 2 ≠ 1 := by omega
  simp only [ht0, htl, hnotodd, ↓reduceIte]

/-- The base Hamiltonian path ordering as a map `Fin (2 * k) → Fin (2 * k)`. -/
def switchSeq (k : ℕ) (hk : 2 ≤ k) (t : Fin (2 * k)) : Fin (2 * k) :=
  ⟨switchSeqVal k t.val, switchSeqVal_lt hk t.isLt⟩

lemma switchSeqVal_inj {k t₁ t₂ : ℕ} (hk : 2 ≤ k) (ht₁ : t₁ < 2 * k) (ht₂ : t₂ < 2 * k)
    (heq : switchSeqVal k t₁ = switchSeqVal k t₂) : t₁ = t₂ := by
  unfold switchSeqVal at heq
  split_ifs at heq <;> omega

lemma switchSeq_injective {k : ℕ} (hk : 2 ≤ k) : Function.Injective (switchSeq k hk) := by
  intro t₁ t₂ h
  apply Fin.ext
  exact switchSeqVal_inj hk t₁.isLt t₂.isLt (congrArg Fin.val h)

lemma switchSeq_adj_succ {k t : ℕ} (hk : 2 ≤ k) (ht : t + 1 < 2 * k) :
    (reflectionGraphBase k).Adj (switchSeq k hk ⟨t, by omega⟩) (switchSeq k hk ⟨t + 1, ht⟩) := by
  change chordAdj k _ _ ∨ evenMatchAdj k _ _
  by_cases ht0 : t = 0
  · subst ht0
    right; left
    change switchSeqVal k 0 % 2 = 0 ∧ switchSeqVal k 1 = switchSeqVal k 0 + 1
    rw [switchSeqVal_zero, switchSeqVal_one hk]
    omega
  · by_cases htlast : t + 1 = 2 * k - 1
    · right
      have h1 : switchSeqVal k t =
          if ((t + 1) / 2) % 2 = 1 then 2 * k - (t + 1) / 2 else (t + 1) / 2 :=
        switchSeqVal_even (by omega) (by omega) (by omega)
      have h2 : switchSeqVal k (t + 1) = k := by rw [htlast, switchSeqVal_last hk]
      have hj : (t + 1) / 2 = k - 1 := by omega
      change (switchSeqVal k t % 2 = 0 ∧ switchSeqVal k (t + 1) = switchSeqVal k t + 1) ∨
        (switchSeqVal k (t + 1) % 2 = 0 ∧ switchSeqVal k t = switchSeqVal k (t + 1) + 1)
      rw [h1, h2, hj]
      by_cases hpar : (k - 1) % 2 = 1
      · right; simp only [hpar, ↓reduceIte]; omega
      · left; simp only [hpar, ↓reduceIte]; omega
    · by_cases hodd : t % 2 = 1
      · left
        have h1 : switchSeqVal k t =
            if ((t + 1) / 2) % 2 = 1 then (t + 1) / 2 else 2 * k - (t + 1) / 2 :=
          switchSeqVal_odd (by omega) hodd
        have h2 : switchSeqVal k (t + 1) =
            if ((t + 1 + 1) / 2) % 2 = 1 then 2 * k - (t + 1 + 1) / 2 else (t + 1 + 1) / 2 :=
          switchSeqVal_even (by omega) (by omega) (by omega)
        have hj : (t + 1 + 1) / 2 = (t + 1) / 2 := by omega
        refine ⟨?_, ?_⟩
        · intro heq
          have hval : switchSeqVal k t = switchSeqVal k (t + 1) := congrArg Fin.val heq
          simp only [h1, h2, hj] at hval
          split_ifs at hval <;> omega
        · change switchSeqVal k t + switchSeqVal k (t + 1) = 2 * k
          simp only [h1, h2, hj]
          split_ifs <;> omega
      · right
        have h1 : switchSeqVal k t =
            if ((t + 1) / 2) % 2 = 1 then 2 * k - (t + 1) / 2 else (t + 1) / 2 :=
          switchSeqVal_even (by omega) (by omega) (by omega)
        have h2 : switchSeqVal k (t + 1) =
            if ((t + 1 + 1) / 2) % 2 = 1 then (t + 1 + 1) / 2 else 2 * k - (t + 1 + 1) / 2 :=
          switchSeqVal_odd (by omega) (by omega)
        have hj : (t + 1 + 1) / 2 = (t + 1) / 2 + 1 := by omega
        change (switchSeqVal k t % 2 = 0 ∧ switchSeqVal k (t + 1) = switchSeqVal k t + 1) ∨
          (switchSeqVal k (t + 1) % 2 = 0 ∧ switchSeqVal k t = switchSeqVal k (t + 1) + 1)
        simp only [h1, h2, hj]
        by_cases hpar : ((t + 1) / 2) % 2 = 1
        · right
          have hpar' : ((t + 1) / 2 + 1) % 2 ≠ 1 := by omega
          simp only [hpar, hpar', ↓reduceIte]
          omega
        · left
          have hpar' : ((t + 1) / 2 + 1) % 2 = 1 := by omega
          simp [hpar, hpar']
          omega

/-- Base Hamiltonian path from `0` to `k` in `reflectionGraphBase k`. -/
theorem reflectionSwitch_base_path {k : ℕ} (hk : 2 ≤ k) :
    IsHamiltonPath (reflectionGraphBase k) ⟨0, by omega⟩ ⟨k, by omega⟩ := by
  let L : List (Fin (2 * k)) := (List.finRange (2 * k)).map (switchSeq k hk)
  have hLlen : L.length = 2 * k := by simp [L]
  have hLne : L ≠ [] := by
    intro h
    rw [h] at hLlen
    simp at hLlen
    omega
  have hLnodup : L.Nodup := (List.nodup_finRange (2 * k)).map (switchSeq_injective hk)
  have hLchain : L.IsChain (reflectionGraphBase k).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [L, List.length_map, List.length_finRange] at hi
    simp only [L, List.getElem_map, List.getElem_finRange]
    exact switchSeq_adj_succ hk (by omega)
  let res := walkOfChain L hLne hLchain
  have hhead : L.head hLne = ⟨0, by omega⟩ := by
    rw [List.head_eq_getElem_zero]
    apply Fin.ext
    simp [L, switchSeq, switchSeqVal]
  have hlast : L.getLast hLne = ⟨k, by omega⟩ := by
    rw [List.getLast_eq_getElem]
    apply Fin.ext
    simp [L, hLlen, switchSeq, switchSeqVal_last hk]
  let p : (reflectionGraphBase k).Walk ⟨0, by omega⟩ ⟨k, by omega⟩ := res.1.copy hhead hlast
  have hpsupp : p.support = L := by rw [Walk.support_copy, res.2]
  refine ⟨p, Walk.IsPath.mk' (hpsupp ▸ hLnodup), fun x => ?_⟩
  rw [hpsupp]
  have hbij : Function.Bijective (switchSeq k hk) :=
    (Finite.injective_iff_bijective).mp (switchSeq_injective hk)
  obtain ⟨t, rfl⟩ := hbij.2 x
  exact List.mem_map_of_mem (List.mem_finRange t)

/-- **Combinatorial `ℤ / (2k)` Reflection Switch:**
For any `k ≥ 2`, `reflectionGraphBase k` (chords plus even matching) has a Hamiltonian path from
`0` to `k`, and its reflection `reflectionGraphAbs k` (chords plus `(0, 2k - 1)` and odd matching)
also has a Hamiltonian path from `0` to `k`. -/
theorem reflectionSwitch_paths {k : ℕ} (hk : 2 ≤ k) :
    IsHamiltonPath (reflectionGraphBase k) ⟨0, by omega⟩ ⟨k, by omega⟩ ∧
    IsHamiltonPath (reflectionGraphAbs k) ⟨0, by omega⟩ ⟨k, by omega⟩ := by
  have hbase := reflectionSwitch_base_path hk
  refine ⟨hbase, ?_⟩
  have habs := hbase.of_iso (reflectionIso k)
  simpa only [reflectionIso, RelIso.coe_fn_mk, reflectFin_zero (by omega : 0 < k),
    reflectFin_mid (by omega : 0 < k)] using habs

end ReflectionSwitch

/-! ## 2. Path Expansion Lemma -/

section PathExpansion

/-- Appending two simple paths whose supports meet only at their shared endpoint yields a
simple path. -/
lemma isPath_append_of_inter_eq {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ x, x ∈ p.support → x ∈ q.support → x = v) :
    (p.append q).IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun x hxp y hyq hxy => ?_⟩
  subst hxy
  have hxqv : x ∈ q.support := List.mem_of_mem_tail hyq
  have hxv : x = v := hinter x hxp hxqv
  subst hxv
  have hnd := hq.support_nodup
  rw [← Walk.cons_tail_support q, List.nodup_cons] at hnd
  exact hnd.1 hyq

/-- Copying endpoints of a simple path preserves simplicity. -/
lemma isPath_copy_of_isPath {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    {p : G.Walk u v} (hp : p.IsPath) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).IsPath :=
  Walk.IsPath.mk' (by rw [Walk.support_copy]; exact hp.support_nodup)

/-- A walk between distinct vertices has length at least `1`. -/
lemma one_le_length_of_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hne : u ≠ v) : 1 ≤ p.length := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons _ _ => simp

/-- Glue a positive-length chain of pairwise vertex-disjoint simple paths connected by edges
between consecutive endpoints into a single simple path. -/
lemma glueDisjointPaths {V : Type*} {G : SimpleGraph V} :
    ∀ (m : ℕ) (hm : 1 ≤ m) (src dst : Fin m → V)
      (P : ∀ i : Fin m, G.Walk (src i) (dst i))
      (_hpath : ∀ i, (P i).IsPath)
      (_hdisj : Pairwise (fun i j => ∀ x, x ∈ (P i).support → x ∉ (P j).support))
      (_hadj : ∀ (i : ℕ) (hi : i + 1 < m),
        G.Adj (dst ⟨i, by omega⟩) (src ⟨i + 1, hi⟩)),
      ∃ W : G.Walk (src ⟨0, by omega⟩) (dst ⟨m - 1, by omega⟩),
        W.IsPath ∧ ∀ x, x ∈ W.support ↔ ∃ i : Fin m, x ∈ (P i).support
  | 0, hm, _, _, _, _, _, _ => by omega
  | 1, _, src, dst, P, hpath, _, _ => by
    refine ⟨P ⟨0, by omega⟩, hpath ⟨0, by omega⟩, fun x => ?_⟩
    constructor
    · intro hx; exact ⟨⟨0, by omega⟩, hx⟩
    · rintro ⟨i, hi⟩
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      exact hi0 ▸ hi
  | m + 2, _, src, dst, P, hpath, hdisj, hadj => by
    let src' : Fin (m + 1) → V := fun i => src i.castSucc
    let dst' : Fin (m + 1) → V := fun i => dst i.castSucc
    let P' : ∀ i : Fin (m + 1), G.Walk (src' i) (dst' i) := fun i => P i.castSucc
    have hpath' : ∀ i, (P' i).IsPath := fun i => hpath i.castSucc
    have hdisj' : Pairwise (fun i j => ∀ x, x ∈ (P' i).support → x ∉ (P' j).support) := by
      intro i j hij
      exact hdisj (fun heq => hij (Fin.castSucc_injective _ heq))
    have hadj' : ∀ (i : ℕ) (hi : i + 1 < m + 1),
        G.Adj (dst' ⟨i, by omega⟩) (src' ⟨i + 1, hi⟩) := by
      intro i hi
      exact hadj i (by omega)
    obtain ⟨W', hW'path, hW'supp⟩ :=
      glueDisjointPaths (m + 1) (by omega) src' dst' P' hpath' hdisj' hadj'
    let lastIdx : Fin (m + 2) := ⟨m + 1, by omega⟩
    let prevIdx : Fin (m + 2) := ⟨m, by omega⟩
    have hedge : G.Adj (dst' ⟨m, by omega⟩) (src lastIdx) := hadj m (by omega)
    let tailWalk : G.Walk (dst' ⟨m, by omega⟩) (dst lastIdx) := Walk.cons hedge (P lastIdx)
    have hdst_not_last : dst' ⟨m, by omega⟩ ∉ (P lastIdx).support := by
      have hne : prevIdx ≠ lastIdx := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only [prevIdx, lastIdx] at hval
        omega
      exact hdisj hne (dst prevIdx) (P prevIdx).end_mem_support
    have htail_path : tailWalk.IsPath := Walk.IsPath.cons (hpath lastIdx) hdst_not_last
    have hinter : ∀ x, x ∈ W'.support → x ∈ tailWalk.support → x = dst' ⟨m, by omega⟩ := by
      intro x hxW hxtail
      have hxcons : x = dst' ⟨m, by omega⟩ ∨ x ∈ (P lastIdx).support := by
        simpa [tailWalk, Walk.support_cons] using hxtail
      rcases hxcons with rfl | hxlast
      · rfl
      · rcases (hW'supp x).mp hxW with ⟨i, hi⟩
        have hne : i.castSucc ≠ lastIdx := by
          intro heq
          have hval := congrArg Fin.val heq
          dsimp only [Fin.val_castSucc, lastIdx] at hval
          omega
        exact False.elim (hdisj hne x hi hxlast)
    refine ⟨W'.append tailWalk, isPath_append_of_inter_eq hW'path htail_path hinter, fun x => ?_⟩
    rw [Walk.mem_support_append_iff]
    constructor
    · rintro (hxW | hxtail)
      · rcases (hW'supp x).mp hxW with ⟨i, hi⟩
        exact ⟨i.castSucc, hi⟩
      · have hxcons : x = dst' ⟨m, by omega⟩ ∨ x ∈ (P lastIdx).support := by
          simpa [tailWalk, Walk.support_cons] using hxtail
        rcases hxcons with rfl | hxlast
        · exact ⟨prevIdx, (P prevIdx).end_mem_support⟩
        · exact ⟨lastIdx, hxlast⟩
    · rintro ⟨i, hi⟩
      by_cases hlt : i.val < m + 1
      · left
        exact (hW'supp x).mpr ⟨⟨i.val, hlt⟩, hi⟩
      · right
        have hilast : i = lastIdx := by
          apply Fin.ext
          dsimp only [lastIdx]
          omega
        subst hilast
        exact List.mem_cons_of_mem _ hi

/-- **Path Expansion Lemma:**
Given a simple odd cycle `w, v_0, ..., v_{2k-1}, w` (`k ≥ 2`) and `k - 1` pairwise vertex-disjoint
simple paths `Q_j` (`1 ≤ j < k`) joining `v_j` to `v_{2k-j}` avoiding `{w, v_0, v_k}`, the union
`S = {v_0, ..., v_{2k-1}} ∪ ⋃ V(Q_j)` is an absorber support for `w` in `G` (with endpoints `v_0`
and `v_k`). -/
theorem absorber_of_oddCycle_and_chords {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} (hk : 2 ≤ k) {w : V} (v : Fin (2 * k) → V)
    (hv_inj : Function.Injective v)
    (hvw : ∀ i : Fin (2 * k), v i ≠ w)
    (hw0 : G.Adj w (v ⟨0, by omega⟩))
    (hwlast : G.Adj w (v ⟨2 * k - 1, by omega⟩))
    (hcyc : ∀ (i : ℕ) (hi : i + 1 < 2 * k), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩))
    (Q : ∀ j : Fin (k - 1), G.Walk (v ⟨j.val + 1, by omega⟩) (v ⟨2 * k - (j.val + 1), by omega⟩))
    (hQ_path : ∀ j, (Q j).IsPath)
    (hQ_disj : Pairwise (fun i j => ∀ x, x ∈ (Q i).support → x ∉ (Q j).support))
    (hQw : ∀ j, w ∉ (Q j).support)
    (hQv0 : ∀ j, v ⟨0, by omega⟩ ∉ (Q j).support)
    (hQvk : ∀ j, v ⟨k, by omega⟩ ∉ (Q j).support) :
    Absorber G w
      ((Finset.univ.image v) ∪ Finset.univ.biUnion (fun j : Fin (k - 1) => (Q j).support.toFinset)) := by
  let S : Finset V :=
    (Finset.univ.image v) ∪ Finset.univ.biUnion (fun j : Fin (k - 1) => (Q j).support.toFinset)
  have hmemS_iff : ∀ x : V,
      x ∈ S ↔ x = v ⟨0, by omega⟩ ∨ x = v ⟨k, by omega⟩ ∨ ∃ j : Fin (k - 1), x ∈ (Q j).support := by
    intro x
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_biUnion, List.mem_toFinset]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, hj⟩)
      · by_cases hi0 : i.val = 0
        · left; congr 1; exact Fin.ext hi0
        · by_cases hik : i.val = k
          · right; left; congr 1; exact Fin.ext hik
          · right; right
            by_cases hlt : i.val < k
            · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
              have hstart := (Q ⟨i.val - 1, by omega⟩).start_mem_support
              have hidx : (⟨(i.val - 1) + 1, by omega⟩ : Fin (2 * k)) = i := by
                apply Fin.ext; dsimp only; omega
              simpa only [hidx] using hstart
            · refine ⟨⟨2 * k - i.val - 1, by omega⟩, ?_⟩
              have hend := (Q ⟨2 * k - i.val - 1, by omega⟩).end_mem_support
              have hidx : (⟨2 * k - ((2 * k - i.val - 1) + 1), by omega⟩ : Fin (2 * k)) = i := by
                apply Fin.ext; dsimp only; omega
              simpa only [hidx] using hend
      · exact Or.inr (Or.inr ⟨j, hj⟩)
    · rintro (rfl | rfl | ⟨j, hj⟩)
      · exact Or.inl ⟨⟨0, by omega⟩, rfl⟩
      · exact Or.inl ⟨⟨k, by omega⟩, rfl⟩
      · exact Or.inr ⟨j, hj⟩
  have hwS : w ∉ S := by
    rw [hmemS_iff]
    rintro (h0 | hk' | ⟨j, hj⟩)
    · exact hvw ⟨0, by omega⟩ h0.symm
    · exact hvw ⟨k, by omega⟩ hk'.symm
    · exact hQw j hj
  have hv0S : v ⟨0, by omega⟩ ∈ S := (hmemS_iff _).mpr (Or.inl rfl)
  have hvkS : v ⟨k, by omega⟩ ∈ S := (hmemS_iff _).mpr (Or.inr (Or.inl rfl))
  have hv0_ne_vk : v ⟨0, by omega⟩ ≠ v ⟨k, by omega⟩ := by
    intro heq
    have hval := congrArg Fin.val (hv_inj heq)
    dsimp only at hval
    omega
  have hcyc_symm : ∀ (a b : Fin (2 * k)),
      (b.val = a.val + 1 ∨ a.val = b.val + 1) → G.Adj (v a) (v b) := by
    intro a b h
    rcases h with h1 | h2
    · have hEq : b = ⟨a.val + 1, by omega⟩ := Fin.ext h1
      rw [hEq]
      exact hcyc a.val (by omega)
    · have hEq : a = ⟨b.val + 1, by omega⟩ := Fin.ext h2
      rw [hEq]
      exact (hcyc b.val (by omega)).symm
  let src1Idx : Fin (k - 1) → Fin (2 * k) := fun j =>
    if (j.val + 1) % 2 = 1 then ⟨j.val + 1, by omega⟩ else ⟨2 * k - (j.val + 1), by omega⟩
  let dst1Idx : Fin (k - 1) → Fin (2 * k) := fun j =>
    if (j.val + 1) % 2 = 1 then ⟨2 * k - (j.val + 1), by omega⟩ else ⟨j.val + 1, by omega⟩
  have hsrc1_val : ∀ j : Fin (k - 1),
      (src1Idx j).val = if (j.val + 1) % 2 = 1 then j.val + 1 else 2 * k - (j.val + 1) := by
    intro j; dsimp only [src1Idx]; split_ifs <;> rfl
  have hdst1_val : ∀ j : Fin (k - 1),
      (dst1Idx j).val = if (j.val + 1) % 2 = 1 then 2 * k - (j.val + 1) else j.val + 1 := by
    intro j; dsimp only [dst1Idx]; split_ifs <;> rfl
  let P1 : ∀ j : Fin (k - 1), G.Walk (v (src1Idx j)) (v (dst1Idx j)) := fun j =>
    if h : (j.val + 1) % 2 = 1 then
      (Q j).copy (by simp [src1Idx, h]) (by simp [dst1Idx, h])
    else
      (Q j).reverse.copy (by simp [src1Idx, h]) (by simp [dst1Idx, h])
  have hP1_supp : ∀ (j : Fin (k - 1)) (x : V), x ∈ (P1 j).support ↔ x ∈ (Q j).support := by
    intro j x
    dsimp only [P1]
    split_ifs <;> simp [Walk.support_copy, Walk.support_reverse]
  have hP1_path : ∀ j, (P1 j).IsPath := by
    intro j
    dsimp only [P1]
    split_ifs
    · exact isPath_copy_of_isPath (hQ_path j) _ _
    · exact isPath_copy_of_isPath (hQ_path j).reverse _ _
  have hP1_disj : Pairwise (fun i j => ∀ x, x ∈ (P1 i).support → x ∉ (P1 j).support) := by
    intro i j hij x hxi hxj
    exact hQ_disj hij x ((hP1_supp i x).mp hxi) ((hP1_supp j x).mp hxj)
  have hP1_adj : ∀ (i : ℕ) (hi : i + 1 < k - 1),
      G.Adj (v (dst1Idx ⟨i, by omega⟩)) (v (src1Idx ⟨i + 1, hi⟩)) := by
    intro i hi
    apply hcyc_symm
    rw [hdst1_val, hsrc1_val]
    dsimp only
    split_ifs <;> omega
  obtain ⟨W1, hW1_path, hW1_supp⟩ :=
    glueDisjointPaths (k - 1) (by omega) (fun j => v (src1Idx j)) (fun j => v (dst1Idx j))
      P1 hP1_path hP1_disj hP1_adj
  have hW1_suppQ : ∀ x, x ∈ W1.support ↔ ∃ j : Fin (k - 1), x ∈ (Q j).support := by
    intro x
    rw [hW1_supp x]
    exact exists_congr (fun j => hP1_supp j x)
  have hW1_start : G.Adj (v ⟨0, by omega⟩) (v (src1Idx ⟨0, by omega⟩)) := by
    apply hcyc_symm
    left
    rw [hsrc1_val]
    simp
  have hW1_end : G.Adj (v (dst1Idx ⟨k - 1 - 1, by omega⟩)) (v ⟨k, by omega⟩) := by
    apply hcyc_symm
    rw [hdst1_val]
    dsimp only
    split_ifs <;> omega
  have hvk_not_W1 : v ⟨k, by omega⟩ ∉ W1.support := by
    rw [hW1_suppQ]
    rintro ⟨j, hj⟩
    exact hQvk j hj
  have hv0_not_W1 : v ⟨0, by omega⟩ ∉ W1.support := by
    rw [hW1_suppQ]
    rintro ⟨j, hj⟩
    exact hQv0 j hj
  let baseWalk : G.Walk (v ⟨0, by omega⟩) (v ⟨k, by omega⟩) :=
    Walk.cons hW1_start (W1.concat hW1_end)
  have hbase_path : baseWalk.IsPath := by
    have hcat : (W1.concat hW1_end).IsPath := Walk.IsPath.concat hW1_path hvk_not_W1 hW1_end
    refine Walk.IsPath.cons hcat ?_
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (h1 | h2)
    · exact hv0_not_W1 h1
    · exact hv0_ne_vk h2
  have hbase_supp : ∀ x, x ∈ baseWalk.support ↔ x ∈ S := by
    intro x
    rw [hmemS_iff x]
    dsimp only [baseWalk]
    rw [Walk.support_cons, List.mem_cons, Walk.support_concat, List.mem_append, List.mem_singleton,
      hW1_suppQ]
    constructor
    · rintro (h0 | hW | hk')
      · exact Or.inl h0
      · exact Or.inr (Or.inr hW)
      · exact Or.inr (Or.inl hk')
    · rintro (h0 | hk' | hW)
      · exact Or.inl h0
      · exact Or.inr (Or.inr hk')
      · exact Or.inr (Or.inl hW)
  -- Path 2 (absorbing `w`): reverse every chord orientation
  let src2Idx : Fin (k - 1) → Fin (2 * k) := fun j => dst1Idx j
  let dst2Idx : Fin (k - 1) → Fin (2 * k) := fun j => src1Idx j
  let P2 : ∀ j : Fin (k - 1), G.Walk (v (src2Idx j)) (v (dst2Idx j)) := fun j => (P1 j).reverse
  have hP2_supp : ∀ (j : Fin (k - 1)) (x : V), x ∈ (P2 j).support ↔ x ∈ (Q j).support := by
    intro j x
    simp only [P2, Walk.support_reverse, List.mem_reverse, hP1_supp j x]
  have hP2_path : ∀ j, (P2 j).IsPath := fun j => (hP1_path j).reverse
  have hP2_disj : Pairwise (fun i j => ∀ x, x ∈ (P2 i).support → x ∉ (P2 j).support) := by
    intro i j hij x hxi hxj
    exact hQ_disj hij x ((hP2_supp i x).mp hxi) ((hP2_supp j x).mp hxj)
  have hP2_adj : ∀ (i : ℕ) (hi : i + 1 < k - 1),
      G.Adj (v (dst2Idx ⟨i, by omega⟩)) (v (src2Idx ⟨i + 1, hi⟩)) := by
    intro i hi
    apply hcyc_symm
    change (src2Idx ⟨i + 1, hi⟩).val = (dst2Idx ⟨i, by omega⟩).val + 1 ∨
      (dst2Idx ⟨i, by omega⟩).val = (src2Idx ⟨i + 1, hi⟩).val + 1
    dsimp only [src2Idx, dst2Idx]
    rw [hdst1_val, hsrc1_val]
    dsimp only
    split_ifs <;> omega
  obtain ⟨W2, hW2_path, hW2_supp⟩ :=
    glueDisjointPaths (k - 1) (by omega) (fun j => v (src2Idx j)) (fun j => v (dst2Idx j))
      P2 hP2_path hP2_disj hP2_adj
  have hW2_suppQ : ∀ x, x ∈ W2.support ↔ ∃ j : Fin (k - 1), x ∈ (Q j).support := by
    intro x
    rw [hW2_supp x]
    exact exists_congr (fun j => hP2_supp j x)
  have hW2_start_eq : src2Idx ⟨0, by omega⟩ = ⟨2 * k - 1, by omega⟩ := by
    apply Fin.ext
    change (dst1Idx ⟨0, by omega⟩).val = 2 * k - 1
    rw [hdst1_val]
    simp
  have hW2_start : G.Adj w (v (src2Idx ⟨0, by omega⟩)) := by
    rw [hW2_start_eq]
    exact hwlast
  have hW2_end : G.Adj (v (dst2Idx ⟨k - 1 - 1, by omega⟩)) (v ⟨k, by omega⟩) := by
    apply hcyc_symm
    change k = (src1Idx ⟨k - 1 - 1, by omega⟩).val + 1 ∨
      (src1Idx ⟨k - 1 - 1, by omega⟩).val = k + 1
    rw [hsrc1_val]
    dsimp only
    split_ifs <;> omega
  have hvk_not_W2 : v ⟨k, by omega⟩ ∉ W2.support := by
    rw [hW2_suppQ]
    rintro ⟨j, hj⟩
    exact hQvk j hj
  have hw_not_W2 : w ∉ W2.support := by
    rw [hW2_suppQ]
    rintro ⟨j, hj⟩
    exact hQw j hj
  have hv0_not_W2 : v ⟨0, by omega⟩ ∉ W2.support := by
    rw [hW2_suppQ]
    rintro ⟨j, hj⟩
    exact hQv0 j hj
  let absWalk : G.Walk (v ⟨0, by omega⟩) (v ⟨k, by omega⟩) :=
    Walk.cons hw0.symm (Walk.cons hW2_start (W2.concat hW2_end))
  have habs_path : absWalk.IsPath := by
    have hcat : (W2.concat hW2_end).IsPath := Walk.IsPath.concat hW2_path hvk_not_W2 hW2_end
    have hstep : (Walk.cons hW2_start (W2.concat hW2_end)).IsPath := by
      refine Walk.IsPath.cons hcat ?_
      rw [Walk.support_concat, List.mem_append, List.mem_singleton]
      rintro (h1 | h2)
      · exact hw_not_W2 h1
      · exact hvw ⟨k, by omega⟩ h2.symm
    refine Walk.IsPath.cons hstep ?_
    rw [Walk.support_cons, List.mem_cons, Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (h1 | h2 | h3)
    · exact hvw ⟨0, by omega⟩ h1
    · exact hv0_not_W2 h2
    · exact hv0_ne_vk h3
  have habs_supp : ∀ x, x ∈ absWalk.support ↔ x = w ∨ x ∈ S := by
    intro x
    rw [hmemS_iff x]
    dsimp only [absWalk]
    rw [Walk.support_cons, List.mem_cons, Walk.support_cons, List.mem_cons,
      Walk.support_concat, List.mem_append, List.mem_singleton, hW2_suppQ]
    constructor
    · rintro (h0 | hw | hW | hk')
      · exact Or.inr (Or.inl h0)
      · exact Or.inl hw
      · exact Or.inr (Or.inr (Or.inr hW))
      · exact Or.inr (Or.inr (Or.inl hk'))
    · rintro (hw | h0 | hk' | hW)
      · exact Or.inr (Or.inl hw)
      · exact Or.inl h0
      · exact Or.inr (Or.inr (Or.inr hk'))
      · exact Or.inr (Or.inr (Or.inl hW))
  exact ⟨hwS, v ⟨0, by omega⟩, v ⟨k, by omega⟩, hv0S, hvkS, hv0_ne_vk,
    ⟨baseWalk, hbase_path, hbase_supp⟩, ⟨absWalk, habs_path, habs_supp⟩⟩

end PathExpansion

/-! ## 3. Short Odd Cycle from Nonbipartiteness and Bounded Diameter -/

section ShortOddCycle

/-- Any walk that is not a simple path contains a positive-length closed subwalk. -/
lemma Walk.exists_loop_of_not_isPath {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), ¬ p.IsPath →
      ∃ (x : V) (q₁ : G.Walk u x) (q₂ : G.Walk x x) (q₃ : G.Walk x v),
        p = q₁.append (q₂.append q₃) ∧ 0 < q₂.length
  | _, _, Walk.nil, h => (h Walk.IsPath.nil).elim
  | u, _, Walk.cons hadj p', h => by
    classical
    by_cases hu : u ∈ p'.support
    · refine ⟨u, Walk.nil, Walk.cons hadj (p'.takeUntil u hu), p'.dropUntil u hu, ?_, ?_⟩
      · simp
      · simp
    · have hp' : ¬ p'.IsPath := fun hp' => h (Walk.IsPath.cons hp' hu)
      obtain ⟨x, q₁, q₂, q₃, hp'eq, hq₂⟩ := Walk.exists_loop_of_not_isPath p' hp'
      refine ⟨x, Walk.cons hadj q₁, q₂, q₃, ?_, hq₂⟩
      rw [hp'eq]
      rfl

/-- Every closed walk of odd length `L` contains a simple odd cycle of length at most `L`. -/
lemma exists_odd_isCycle_of_odd_closedWalk {V : Type*} {G : SimpleGraph V} :
    ∀ (n : ℕ) {a : V} (W : G.Walk a a), W.length = n → W.length % 2 = 1 →
      ∃ (v₀ : V) (C : G.Walk v₀ v₀), C.IsCycle ∧ C.length % 2 = 1 ∧ C.length ≤ W.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a W hlen hodd
    cases W with
    | nil =>
      simp at hodd
    | @cons _ b _ hadj p =>
      by_cases hp : p.IsPath
      · have hne : a ≠ b := hadj.ne
        have hp_pos : 0 < p.length := by
          cases p with
          | nil => exact (hne rfl).elim
          | cons _ _ => simp
        have hlen3 : 3 ≤ (Walk.cons hadj p).length := by
          simp only [Walk.length_cons] at hodd ⊢
          omega
        have hcyc : (Walk.cons hadj p).IsCycle :=
          Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using hp, hlen3⟩
        exact ⟨a, Walk.cons hadj p, hcyc, hodd, le_rfl⟩
      · obtain ⟨x, q₁, q₂, q₃, hpeq, hq₂_pos⟩ := Walk.exists_loop_of_not_isPath p hp
        let W₁ : G.Walk x x := q₂
        let W₂ : G.Walk a a := Walk.cons hadj (q₁.append q₃)
        have hplen : p.length = q₁.length + q₂.length + q₃.length := by
          rw [hpeq]
          simp [Walk.length_append, Nat.add_assoc]
        have hW₁_eq : W₁.length = q₂.length := rfl
        have hW₂_eq : W₂.length = 1 + q₁.length + q₃.length := by
          simp only [W₂, Walk.length_cons, Walk.length_append]
          omega
        have hWlen : (Walk.cons hadj p).length = W₁.length + W₂.length := by
          rw [Walk.length_cons, hplen, hW₁_eq, hW₂_eq]
          omega
        have hW₁_lt : W₁.length < n := by omega
        have hW₂_lt : W₂.length < n := by omega
        by_cases h1 : W₁.length % 2 = 1
        · obtain ⟨v₀, C, hC, hCodd, hCle⟩ := ih W₁.length hW₁_lt W₁ rfl h1
          exact ⟨v₀, C, hC, hCodd, le_trans hCle (by omega)⟩
        · have h2 : W₂.length % 2 = 1 := by omega
          obtain ⟨v₀, C, hC, hCodd, hCle⟩ := ih W₂.length hW₂_lt W₂ rfl h2
          exact ⟨v₀, C, hC, hCodd, le_trans hCle (by omega)⟩

/-- If `IsRobust G D f`, then every pair of vertices is reachable within distance `D`. -/
lemma IsRobust.reachable_and_dist_le {V : Type*} {G : SimpleGraph V} {D f : ℕ}
    (hrob : IsRobust G D f) (u v : V) :
    G.Reachable u v ∧ G.dist u v ≤ D := by
  let iso := deleteVertsEmptyIso G
  obtain ⟨p, _, hplen⟩ := hrob ∅ (by simp) ⟨u, Finset.notMem_empty u⟩ ⟨v, Finset.notMem_empty v⟩
  let q : G.Walk u v := p.map iso.toHom
  refine ⟨q.reachable, ?_⟩
  calc G.dist u v ≤ q.length := SimpleGraph.dist_le q
    _ = p.length := Walk.length_map _ _
    _ ≤ D := hplen

/-- **BFS Short Odd Cycle Lemma:**
Every nonbipartite graph of diameter at most `D` (i.e. `IsRobust J' D 0`) contains a simple odd
cycle of length `2 * m + 1` with `1 ≤ m ≤ D`. -/
theorem exists_short_oddCycle_of_nonbipartite {V : Type*} [Fintype V] {J' : SimpleGraph V}
    {D : ℕ} (hrob : IsRobust J' D 0) (hnb : ¬ IsBipartite J') :
    ∃ (v₀ : V) (C : J'.Walk v₀ v₀) (m : ℕ),
      C.IsCycle ∧ C.length = 2 * m + 1 ∧ 1 ≤ m ∧ m ≤ D := by
  have hneV : Nonempty V := by
    by_contra hempty
    apply hnb
    refine ⟨fun _ => true, fun u _ _ => (hempty ⟨u⟩).elim⟩
  obtain ⟨r⟩ := hneV
  let c : V → Bool := fun v => decide (J'.dist r v % 2 = 0)
  have hbad : ∃ u v : V, J'.Adj u v ∧ c u = c v := by
    by_contra hall
    push Not at hall
    exact hnb ⟨c, hall⟩
  rcases hbad with ⟨u, v, hadj, hc⟩
  have hpar : J'.dist r u % 2 = J'.dist r v % 2 := by
    have h1 : decide (J'.dist r u % 2 = 0) = decide (J'.dist r v % 2 = 0) := hc
    have h2 : (J'.dist r u % 2 = 0) ↔ (J'.dist r v % 2 = 0) := by
      simpa only [decide_eq_decide] using h1
    omega
  obtain ⟨hru, hdu⟩ := hrob.reachable_and_dist_le r u
  obtain ⟨hrv, hdv⟩ := hrob.reachable_and_dist_le r v
  obtain ⟨pu, _, hpulen⟩ := hru.exists_path_of_dist
  obtain ⟨pv, _, hpvlen⟩ := hrv.exists_path_of_dist
  let W : J'.Walk u u := (Walk.cons hadj pv.reverse).append pu
  have hWlen : W.length = 1 + J'.dist r v + J'.dist r u := by
    simp only [W, Walk.length_append, Walk.length_cons, Walk.length_reverse, hpulen, hpvlen]
    omega
  have hWodd : W.length % 2 = 1 := by omega
  obtain ⟨v₀, C, hC, hCodd, hCle⟩ := exists_odd_isCycle_of_odd_closedWalk W.length W rfl hWodd
  have hC3 : 3 ≤ C.length := hC.three_le_length
  refine ⟨v₀, C, C.length / 2, hC, by omega, by omega, by omega⟩

end ShortOddCycle

/-! ## 4. Robust Routing Helpers and Local Reflection-Switch Absorber -/

section LocalAbsorber

lemma expand_absorber_budget (D : ℕ) :
    100 * (D + 2) ^ 2 = 100 * (D * D) + 400 * D + 400 := by
  simp only [sq, Nat.add_mul, Nat.mul_add]
  omega

lemma IsBipartite.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) (h : IsBipartite G) : IsBipartite H := by
  rcases h with ⟨c, hc⟩
  refine ⟨fun w => c (iso.symm w), fun u v hadj => ?_⟩
  exact hc _ _ (iso.symm.map_rel_iff.mpr hadj)

lemma IsNearBipartite.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (iso : G ≃g H) (h : IsNearBipartite G k) : IsNearBipartite H k := by
  rcases h with ⟨S, hSk, hbip⟩
  let S' : Finset W := S.map iso.toEquiv.toEmbedding
  have hcard : S'.card = S.card := Finset.card_map _
  let e : {v : V // v ∉ S} ≃ {w : W // w ∉ S'} :=
    { toFun := fun v => ⟨iso v.1, by
        intro hw
        rcases Finset.mem_map.mp hw with ⟨y, hy, hyEq⟩
        exact v.2 (iso.injective hyEq ▸ hy)⟩
      invFun := fun w => ⟨iso.symm w.1, by
        intro hv
        exact w.2 (Finset.mem_map.mpr ⟨iso.symm w.1, hv, iso.apply_symm_apply w.1⟩)⟩
      left_inv := fun v => Subtype.ext (iso.symm_apply_apply v.1)
      right_inv := fun w => Subtype.ext (iso.apply_symm_apply w.1) }
  let iso' : deleteVerts G S ≃g deleteVerts H S' :=
    { toEquiv := e
      map_rel_iff' := fun {_ _} => iso.map_rel_iff }
  exact ⟨S', hcard.symm ▸ hSk, hbip.of_iso iso'⟩

lemma IsRobust.mono_f {V : Type*} {G : SimpleGraph V} {D f₁ f₂ : ℕ}
    (h : IsRobust G D f₂) (hle : f₁ ≤ f₂) : IsRobust G D f₁ :=
  fun F hF => h F (le_trans hF hle)

lemma IsRobust.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {D f : ℕ}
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

lemma IsRobust.of_deleteVerts {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D f : ℕ}
    (h : IsRobust G D f) (S : Finset V) (hS : S.card ≤ f) :
    IsRobust (deleteVerts G S) D (f - S.card) := by
  intro F hF u v
  let F' : Finset V := F.image Subtype.val
  let T : Finset V := S ∪ F'
  have hdisj : Disjoint S F' := by
    rw [Finset.disjoint_left]
    intro x hxS hxF'
    rcases Finset.mem_image.mp hxF' with ⟨y, _, rfl⟩
    exact y.2 hxS
  have hTcard : T.card = S.card + F.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective F Subtype.val_injective]
  let e : {x : {z : V // z ∉ S} // x ∉ F} ≃ {z : V // z ∉ T} :=
    { toFun := fun y => ⟨y.1.1, by
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact y.1.2 h1
        · rcases Finset.mem_image.mp h2 with ⟨z, hz, hzval⟩
          exact y.2 (Subtype.ext hzval ▸ hz)⟩
      invFun := fun y => ⟨⟨y.1, fun h1 => y.2 (Finset.mem_union_left _ h1)⟩, fun h2 =>
        y.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem Subtype.val h2))⟩
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl }
  let iso : deleteVerts (deleteVerts G S) F ≃g deleteVerts G T :=
    { toEquiv := e
      map_rel_iff' := fun {_ _} => Iff.rfl }
  obtain ⟨p, hp, hplen⟩ := h T (by omega) (iso u) (iso v)
  let q : (deleteVerts (deleteVerts G S) F).Walk u v :=
    (p.map iso.symm.toHom).copy (iso.symm_apply_apply u) (iso.symm_apply_apply v)
  refine ⟨q, isPath_copy_of_isPath (hp.map iso.symm.injective) _ _, ?_⟩
  dsimp only [q]
  rw [Walk.length_copy, Walk.length_map]
  exact hplen

/-- Extract a simple path of length at most `D` in `G` avoiding a forbidden set `F` of size
at most `f`. -/
lemma IsRobust.exists_path_avoiding {V : Type*} {G : SimpleGraph V} {D f : ℕ}
    (hrob : IsRobust G D f) {F : Finset V} (hF : F.card ≤ f)
    {u v : V} (hu : u ∉ F) (hv : v ∉ F) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length ≤ D ∧ ∀ z ∈ p.support, z ∉ F := by
  obtain ⟨p, hp, hplen⟩ := hrob F hF ⟨u, hu⟩ ⟨v, hv⟩
  let emb : deleteVerts G F ↪g G := Embedding.induce _
  have hemb_u : emb.toHom ⟨u, hu⟩ = u := rfl
  have hemb_v : emb.toHom ⟨v, hv⟩ = v := rfl
  let q : G.Walk u v := (p.map emb.toHom).copy hemb_u hemb_v
  refine ⟨q, isPath_copy_of_isPath (hp.map emb.injective) hemb_u hemb_v, ?_, fun z hz => ?_⟩
  · dsimp only [q]; rw [Walk.length_copy, Walk.length_map]; exact hplen
  · dsimp only [q] at hz
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨y, _, rfl⟩
    exact y.2

/-- Sequentially route `m` pairwise vertex-disjoint simple paths of length at most `D` between
`m` pairwise disjoint endpoint pairs, all avoiding `baseForbid`, inside a `(D, f)`-robust graph. -/
lemma exists_disjoint_paths_of_isRobust {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {D f : ℕ} (hrob : IsRobust G D f) :
    ∀ (m : ℕ) (baseForbid : Finset V) (a b : Fin m → V),
      (∀ i, a i ∉ baseForbid) →
      (∀ i, b i ∉ baseForbid) →
      Function.Injective a →
      Function.Injective b →
      (∀ i j, a i ≠ b j) →
      baseForbid.card + m * (D + 3) ≤ f →
      ∃ Q : ∀ i : Fin m, G.Walk (a i) (b i),
        (∀ i, (Q i).IsPath) ∧
        (∀ i, (Q i).length ≤ D) ∧
        (∀ i, ∀ z ∈ (Q i).support, z ∉ baseForbid) ∧
        Pairwise (fun i j => ∀ z, z ∈ (Q i).support → z ∉ (Q j).support)
  | 0, _, _, _, _, _, _, _, _, _ =>
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | m + 1, baseForbid, a, b, haF, hbF, ha_inj, hb_inj, hab, hbudget => by
    let lastIdx : Fin (m + 1) := Fin.last m
    let baseForbid' : Finset V := insert (a lastIdx) (insert (b lastIdx) baseForbid)
    have hcard' : baseForbid'.card ≤ baseForbid.card + 2 := by
      change (insert (a lastIdx) (insert (b lastIdx) baseForbid)).card ≤ baseForbid.card + 2
      have h1 := Finset.card_insert_le (a lastIdx) (insert (b lastIdx) baseForbid)
      have h2 := Finset.card_insert_le (b lastIdx) baseForbid
      omega
    have hbudget' : baseForbid'.card + m * (D + 3) ≤ f := by
      have : (m + 1) * (D + 3) = m * (D + 3) + (D + 3) := Nat.succ_mul m (D + 3)
      omega
    have haF' : ∀ i : Fin m, a i.castSucc ∉ baseForbid' := by
      intro i hmem
      simp only [baseForbid', Finset.mem_insert] at hmem
      rcases hmem with h1 | h2 | h3
      · exact Fin.castSucc_ne_last i (ha_inj h1)
      · exact hab i.castSucc lastIdx h2
      · exact haF i.castSucc h3
    have hbF' : ∀ i : Fin m, b i.castSucc ∉ baseForbid' := by
      intro i hmem
      simp only [baseForbid', Finset.mem_insert] at hmem
      rcases hmem with h1 | h2 | h3
      · exact hab lastIdx i.castSucc h1.symm
      · exact Fin.castSucc_ne_last i (hb_inj h2)
      · exact hbF i.castSucc h3
    obtain ⟨Qprev, hprev_path, hprev_len, hprev_avoid, hprev_disj⟩ :=
      exists_disjoint_paths_of_isRobust hrob m baseForbid'
        (fun i => a i.castSucc) (fun i => b i.castSucc) haF' hbF'
        (ha_inj.comp (Fin.castSucc_injective m))
        (hb_inj.comp (Fin.castSucc_injective m))
        (fun i j => hab i.castSucc j.castSucc) hbudget'
    let F_last : Finset V :=
      baseForbid ∪ Finset.univ.biUnion (fun i : Fin m => (Qprev i).support.toFinset)
    have hFlast_card : F_last.card ≤ f := by
      change (baseForbid ∪ Finset.univ.biUnion (fun i : Fin m => (Qprev i).support.toFinset)).card ≤ f
      have hbi : (Finset.univ.biUnion (fun i : Fin m => (Qprev i).support.toFinset)).card ≤
          m * (D + 1) := by
        calc (Finset.univ.biUnion (fun i : Fin m => (Qprev i).support.toFinset)).card
            ≤ ∑ i : Fin m, ((Qprev i).support.toFinset).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin m, (D + 1) := by
              refine Finset.sum_le_sum fun i _ => ?_
              calc ((Qprev i).support.toFinset).card
                  ≤ (Qprev i).support.length := List.toFinset_card_le _
                _ = (Qprev i).length + 1 := Walk.length_support _
                _ ≤ D + 1 := Nat.add_le_add_right (hprev_len i) 1
          _ = m * (D + 1) := by simp
      have hu := Finset.card_union_le baseForbid
        (Finset.univ.biUnion (fun i : Fin m => (Qprev i).support.toFinset))
      have hmul : m * (D + 1) ≤ (m + 1) * (D + 3) := by
        calc m * (D + 1) ≤ m * (D + 3) := Nat.mul_le_mul_left m (by omega)
          _ ≤ (m + 1) * (D + 3) := Nat.mul_le_mul_right (D + 3) (Nat.le_succ m)
      omega
    have ha_not_Flast : a lastIdx ∉ F_last := by
      simp only [F_last, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        List.mem_toFinset]
      rintro (h1 | ⟨i, hi⟩)
      · exact haF lastIdx h1
      · exact hprev_avoid i (a lastIdx) hi (Finset.mem_insert_self _ _)
    have hb_not_Flast : b lastIdx ∉ F_last := by
      simp only [F_last, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        List.mem_toFinset]
      rintro (h1 | ⟨i, hi⟩)
      · exact hbF lastIdx h1
      · exact hprev_avoid i (b lastIdx) hi
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨Qlast, hlast_path, hlast_len, hlast_avoid⟩ :=
      hrob.exists_path_avoiding hFlast_card ha_not_Flast hb_not_Flast
    let Q : ∀ i : Fin (m + 1), G.Walk (a i) (b i) :=
      Fin.lastCases (motive := fun i => G.Walk (a i) (b i)) Qlast Qprev
    refine ⟨Q, ?_, ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa only [Q, Fin.lastCases_last] using hlast_path
      | cast j => simpa only [Q, Fin.lastCases_castSucc] using hprev_path j
    · intro i
      induction i using Fin.lastCases with
      | last => simpa only [Q, Fin.lastCases_last] using hlast_len
      | cast j => simpa only [Q, Fin.lastCases_castSucc] using hprev_len j
    · intro i z hz
      induction i using Fin.lastCases with
      | last =>
        simp only [Q, Fin.lastCases_last] at hz
        exact fun hmem => hlast_avoid z hz (Finset.mem_union_left _ hmem)
      | cast j =>
        simp only [Q, Fin.lastCases_castSucc] at hz
        exact fun hmem => hprev_avoid j z hz
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem))
    · intro i j hij z hzi hzj
      induction i using Fin.lastCases with
      | last =>
        simp only [Q, Fin.lastCases_last] at hzi
        induction j using Fin.lastCases with
        | last => exact hij rfl
        | cast j' =>
          simp only [Q, Fin.lastCases_castSucc] at hzj
          have hmem : z ∈ F_last := Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, List.mem_toFinset.mpr hzj⟩)
          exact hlast_avoid z hzi hmem
      | cast i' =>
        simp only [Q, Fin.lastCases_castSucc] at hzi
        induction j using Fin.lastCases with
        | last =>
          simp only [Q, Fin.lastCases_last] at hzj
          have hmem : z ∈ F_last := Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _, List.mem_toFinset.mpr hzi⟩)
          exact hlast_avoid z hzj hmem
        | cast j' =>
          simp only [Q, Fin.lastCases_castSucc] at hzj
          have hne : i' ≠ j' := fun heq => hij (congrArg Fin.castSucc heq)
          exact hprev_disj hne z hzi hzj

/-- Shared odd-cycle attachment step: in a `(D, 100 * (D + 2)^2)`-robust graph `H` where
`H - {z_extra, p_a, p_b}` is nonbipartite, construct a simple path from `p_a` to `p_b` avoiding
`z_extra` of odd length between `3` and `4 * D`. -/
lemma exists_odd_path_avoiding_of_nonbipartite {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {D : ℕ}
    (hrob : IsRobust H D (100 * (D + 2) ^ 2))
    {z_extra p_a p_b : V} (hza : z_extra ≠ p_a) (hzb : z_extra ≠ p_b) (hab : p_a ≠ p_b)
    (hnb : ¬ IsBipartite (deleteVerts H {z_extra, p_a, p_b})) :
    1 ≤ D ∧ ∃ P : H.Walk p_a p_b,
      P.IsPath ∧ z_extra ∉ P.support ∧ P.length % 2 = 1 ∧ 3 ≤ P.length ∧ P.length ≤ 4 * D := by
  have h100 := expand_absorber_budget D
  let S3 : Finset V := {z_extra, p_a, p_b}
  have hS3card : S3.card ≤ 3 := by
    change ({z_extra, p_a, p_b} : Finset V).card ≤ 3
    have h1 := Finset.card_insert_le z_extra ({p_a, p_b} : Finset V)
    have h2 := Finset.card_insert_le p_a ({p_b} : Finset V)
    simp only [Finset.card_singleton] at h2
    omega
  have hs3 : S3.card ≤ 100 * (D + 2) ^ 2 := by omega
  have hrob3 : IsRobust (deleteVerts H S3) D 0 :=
    (hrob.of_deleteVerts S3 hs3).mono_f (Nat.zero_le _)
  obtain ⟨u₀, C₁, m, hC₁, hC₁len, hm1, hmD⟩ := exists_short_oddCycle_of_nonbipartite hrob3 hnb
  have hD1 : 1 ≤ D := le_trans hm1 hmD
  let emb : deleteVerts H S3 ↪g H := Embedding.induce _
  have hemb_u₀ : emb.toHom u₀ = u₀.1 := rfl
  let C : H.Walk u₀.1 u₀.1 := (C₁.map emb.toHom).copy hemb_u₀ hemb_u₀
  have hC : C.IsCycle := (Walk.isCycle_copy _ _).mpr (hC₁.map emb.injective)
  have hClen : C.length = 2 * m + 1 := by
    dsimp only [C]; rw [Walk.length_copy, Walk.length_map]; exact hC₁len
  have hC_avoid : ∀ z ∈ C.support, z ∉ S3 := by
    intro z hz
    dsimp only [C] at hz
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨y, _, rfl⟩
    exact y.2
  cases hCeq : C with
  | nil =>
    rw [hCeq] at hC
    exact (hC.ne_nil rfl).elim
  | @cons _ c₁ _ hadj_c q =>
    rw [hCeq] at hC hClen hC_avoid
    have hq_path : q.IsPath := ((Walk.cons_isCycle_iff q hadj_c).mp hC).1
    have hq_len : q.length = 2 * m := by
      simp only [Walk.length_cons] at hClen
      omega
    let c₀ : V := u₀.1
    have hc01 : c₀ ≠ c₁ := hadj_c.ne
    let VC : Finset V := q.support.toFinset
    have hmem_VC : ∀ z, z ∈ VC ↔ z ∈ (Walk.cons hadj_c q).support := by
      intro z
      simp only [VC, List.mem_toFinset, Walk.support_cons, List.mem_cons]
      constructor
      · intro hz; exact Or.inr hz
      · rintro (rfl | hz)
        · exact q.end_mem_support
        · exact hz
    have hVC_avoid : ∀ z ∈ VC, z ∉ S3 := fun z hz => hC_avoid z ((hmem_VC z).mp hz)
    have hVC_card : VC.card ≤ 2 * D + 1 := by
      calc VC.card ≤ q.support.length := List.toFinset_card_le _
        _ = q.length + 1 := Walk.length_support _
        _ = 2 * m + 1 := by rw [hq_len]
        _ ≤ 2 * D + 1 := by omega
    have hc0_VC : c₀ ∈ VC := List.mem_toFinset.mpr q.end_mem_support
    have hc1_VC : c₁ ∈ VC := List.mem_toFinset.mpr q.start_mem_support
    -- Route `Pa` from `p_a` to `c₀` avoiding `(VC.erase c₀) ∪ {z_extra, p_b}`
    let F₁ : Finset V := (VC.erase c₀) ∪ {z_extra, p_b}
    have hF₁card : F₁.card ≤ 100 * (D + 2) ^ 2 := by
      change ((VC.erase c₀) ∪ ({z_extra, p_b} : Finset V)).card ≤ 100 * (D + 2) ^ 2
      have h1 := Finset.card_union_le (VC.erase c₀) ({z_extra, p_b} : Finset V)
      have h2 := Finset.card_erase_le (s := VC) (a := c₀)
      have h3 : ({z_extra, p_b} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    have hpa_not_F₁ : p_a ∉ F₁ := by
      simp only [F₁, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      rintro (⟨_, hVC⟩ | h1 | h2)
      · exact hVC_avoid p_a hVC (by simp [S3])
      · exact hza h1.symm
      · exact hab h2
    have hc0_not_F₁ : c₀ ∉ F₁ := by
      simp only [F₁, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      rintro (⟨hne, _⟩ | h1 | h2)
      · exact hne rfl
      · exact hVC_avoid c₀ hc0_VC (by simp [S3, h1])
      · exact hVC_avoid c₀ hc0_VC (by simp [S3, h2])
    obtain ⟨Pa, hPa_path, hPa_len, hPa_avoid⟩ :=
      hrob.exists_path_avoiding hF₁card hpa_not_F₁ hc0_not_F₁
    have hPa_pos : 1 ≤ Pa.length :=
      one_le_length_of_ne Pa (fun heq => hVC_avoid p_a (heq ▸ hc0_VC) (by simp [S3]))
    -- Route `Pb` from `p_b` to `c₁` avoiding `(VC.erase c₁) ∪ {z_extra} ∪ Pa.support`
    let F₂ : Finset V := (VC.erase c₁) ∪ ({z_extra} ∪ Pa.support.toFinset)
    have hF₂card : F₂.card ≤ 100 * (D + 2) ^ 2 := by
      change ((VC.erase c₁) ∪ ({z_extra} ∪ Pa.support.toFinset)).card ≤ 100 * (D + 2) ^ 2
      have h1 := Finset.card_union_le (VC.erase c₁) ({z_extra} ∪ Pa.support.toFinset)
      have h2 := Finset.card_union_le ({z_extra} : Finset V) Pa.support.toFinset
      have h3 := Finset.card_erase_le (s := VC) (a := c₁)
      have h4 : Pa.support.toFinset.card ≤ D + 1 := by
        calc Pa.support.toFinset.card ≤ Pa.support.length := List.toFinset_card_le _
          _ = Pa.length + 1 := Walk.length_support _
          _ ≤ D + 1 := by omega
      simp only [Finset.card_singleton] at h2
      omega
    have hpb_not_F₂ : p_b ∉ F₂ := by
      simp only [F₂, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, List.mem_toFinset]
      rintro (⟨_, hVC⟩ | h1 | h2)
      · exact hVC_avoid p_b hVC (by simp [S3])
      · exact hzb h1.symm
      · exact hPa_avoid p_b h2 (by simp [F₁])
    have hc1_not_F₂ : c₁ ∉ F₂ := by
      simp only [F₂, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, List.mem_toFinset]
      rintro (⟨hne, _⟩ | h1 | h2)
      · exact hne rfl
      · exact hVC_avoid c₁ hc1_VC (by simp [S3, h1])
      · exact hPa_avoid c₁ h2 (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hc01.symm, hc1_VC⟩))
    obtain ⟨Pb, hPb_path, hPb_len, hPb_avoid⟩ :=
      hrob.exists_path_avoiding hF₂card hpb_not_F₂ hc1_not_F₂
    have hPb_pos : 1 ≤ Pb.length :=
      one_le_length_of_ne Pb (fun heq => hVC_avoid p_b (heq ▸ hc1_VC) (by simp [S3]))
    -- Pick the arc of `C` between `c₀` and `c₁` giving odd total length
    have harc : ∃ arc : H.Walk c₀ c₁, arc.IsPath ∧
        (∀ z ∈ arc.support, z ∈ VC) ∧
        1 ≤ arc.length ∧ arc.length ≤ 2 * D ∧
        (Pa.length + arc.length + Pb.length) % 2 = 1 := by
      by_cases hpar : (Pa.length + Pb.length) % 2 = 0
      · refine ⟨Walk.cons hadj_c Walk.nil,
          Walk.IsPath.cons Walk.IsPath.nil (by simp [hc01]), ?_, by simp, by simp; omega,
          by simp; omega⟩
        intro z hz
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl
        · exact hc0_VC
        · exact hc1_VC
      · refine ⟨q.reverse, hq_path.reverse, ?_, by rw [Walk.length_reverse, hq_len]; omega,
          by rw [Walk.length_reverse, hq_len]; omega,
          by rw [Walk.length_reverse, hq_len]; omega⟩
        intro z hz
        rw [Walk.support_reverse, List.mem_reverse] at hz
        exact List.mem_toFinset.mpr hz
    obtain ⟨arc, harc_path, harc_VC, harc_pos, harc_le, hodd⟩ := harc
    -- Concatenate `Pa`, `arc`, and `Pb.reverse`
    have hinter1 : ∀ z, z ∈ arc.support → z ∈ Pb.reverse.support → z = c₁ := by
      intro z hza' hzb'
      rw [Walk.support_reverse, List.mem_reverse] at hzb'
      by_contra hne
      have hmemF₂ : z ∈ F₂ :=
        Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, harc_VC z hza'⟩)
      exact hPb_avoid z hzb' hmemF₂
    let arcPb : H.Walk c₀ p_b := arc.append Pb.reverse
    have harcPb_path : arcPb.IsPath :=
      isPath_append_of_inter_eq harc_path hPb_path.reverse hinter1
    have hinter2 : ∀ z, z ∈ Pa.support → z ∈ arcPb.support → z = c₀ := by
      intro z hza' hz2
      rw [Walk.mem_support_append_iff] at hz2
      rcases hz2 with hzarc | hzPb
      · by_contra hne
        have hmemF₁ : z ∈ F₁ :=
          Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, harc_VC z hzarc⟩)
        exact hPa_avoid z hza' hmemF₁
      · rw [Walk.support_reverse, List.mem_reverse] at hzPb
        have hmemF₂ : z ∈ F₂ :=
          Finset.mem_union_right _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hza'))
        exact (hPb_avoid z hzPb hmemF₂).elim
    let P : H.Walk p_a p_b := Pa.append arcPb
    have hP_path : P.IsPath := isPath_append_of_inter_eq hPa_path harcPb_path hinter2
    have hz_not_P : z_extra ∉ P.support := by
      intro hzP
      rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hzP
      rcases hzP with h1 | h2 | h3
      · exact hPa_avoid z_extra h1 (by simp [F₁])
      · exact hVC_avoid z_extra (harc_VC z_extra h2) (by simp [S3])
      · rw [Walk.support_reverse, List.mem_reverse] at h3
        exact hPb_avoid z_extra h3 (by simp [F₂])
    have hPlen : P.length = Pa.length + arc.length + Pb.length := by
      simp only [P, arcPb, Walk.length_append, Walk.length_reverse]
      omega
    exact ⟨hD1, P, hP_path, hz_not_P, by omega, by omega, by omega⟩

/-- **Local Reflection-Switch Absorber (Neon Lemma 2):**
In a `(D, 100 * (D + 2)^2)`-robust graph `J'` (`D ≥ 1`), if `w` has two distinct neighbors
`x, y` and `J' - {w, x, y}` is nonbipartite, then `J'` contains an absorber `A` for `w` with
`2 ≤ |A| ≤ 100 * (D + 2)^2` and every `z ∈ A` at distance at most `D` from `w` in `J'`. -/
theorem local_reflection_absorber {V : Type*} [Fintype V] [DecidableEq V]
    {J' : SimpleGraph V} {D : ℕ} (_hD : 1 ≤ D)
    (hrob : IsRobust J' D (100 * (D + 2) ^ 2))
    {w x y : V} (hwx : J'.Adj w x) (hwy : J'.Adj w y) (hxy_ne : x ≠ y)
    (hnb : ¬ IsBipartite (deleteVerts J' {w, x, y})) :
    ∃ A : Finset V, 2 ≤ A.card ∧ A.card ≤ 100 * (D + 2) ^ 2 ∧
      Absorber J' w A ∧ ∀ z ∈ A, J'.dist w z ≤ D := by
  have h100 := expand_absorber_budget D
  by_cases hxy : J'.Adj x y
  · refine ⟨{x, y}, ?_, ?_, Absorber.of_triangle hwx hwy hxy,
      fun z _ => (hrob.reachable_and_dist_le w z).2⟩
    · rw [Finset.card_pair hxy_ne]
    · rw [Finset.card_pair hxy_ne]; omega
  · obtain ⟨_, P, hP_path, hw_not_P, hP_odd, hP_ge3, hP_le⟩ :=
      exists_odd_path_avoiding_of_nonbipartite hrob hwx.ne hwy.ne hxy_ne hnb
    let k : ℕ := (P.length + 1) / 2
    have hk2 : 2 ≤ k := by omega
    have hPlen : P.length = 2 * k - 1 := by omega
    have hk_le : k ≤ 2 * D := by omega
    let v : Fin (2 * k) → V := fun i => P.getVert i.val
    have hv_inj : Function.Injective v := by
      intro i j hij
      apply Fin.ext
      exact hP_path.getVert_injOn (by omega : i.val ≤ P.length) (by omega : j.val ≤ P.length) hij
    have hvw : ∀ i : Fin (2 * k), v i ≠ w := by
      intro i heq
      exact hw_not_P (heq ▸ P.getVert_mem_support i.val)
    have hv0 : v ⟨0, by omega⟩ = x := P.getVert_zero
    have hvlast : v ⟨2 * k - 1, by omega⟩ = y := by
      dsimp only [v]
      rw [← hPlen]
      exact P.getVert_length
    have hcyc : ∀ (i : ℕ) (hi : i + 1 < 2 * k),
        J'.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩) := by
      intro i hi
      exact P.adj_getVert_succ (i := i) (by omega)
    let baseForbid : Finset V := {w, v ⟨0, by omega⟩, v ⟨k, by omega⟩}
    have hbaseCard : baseForbid.card ≤ 3 := by
      change ({w, v ⟨0, by omega⟩, v ⟨k, by omega⟩} : Finset V).card ≤ 3
      have h1 := Finset.card_insert_le w ({v ⟨0, by omega⟩, v ⟨k, by omega⟩} : Finset V)
      have h2 := Finset.card_insert_le (v ⟨0, by omega⟩) ({v ⟨k, by omega⟩} : Finset V)
      simp only [Finset.card_singleton] at h2
      omega
    let a : Fin (k - 1) → V := fun j => v ⟨j.val + 1, by omega⟩
    let b : Fin (k - 1) → V := fun j => v ⟨2 * k - (j.val + 1), by omega⟩
    have haF : ∀ j, a j ∉ baseForbid := by
      intro j hmem
      simp only [baseForbid, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3
      · exact hvw _ h1
      · have := congrArg Fin.val (hv_inj h2); dsimp only at this; omega
      · have := congrArg Fin.val (hv_inj h3); dsimp only at this; omega
    have hbF : ∀ j, b j ∉ baseForbid := by
      intro j hmem
      simp only [baseForbid, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3
      · exact hvw _ h1
      · have := congrArg Fin.val (hv_inj h2); dsimp only at this; omega
      · have := congrArg Fin.val (hv_inj h3); dsimp only at this; omega
    have ha_inj : Function.Injective a := by
      intro i j hij
      have hval := congrArg Fin.val (hv_inj hij)
      dsimp only at hval
      exact Fin.ext (by omega)
    have hb_inj : Function.Injective b := by
      intro i j hij
      have hval := congrArg Fin.val (hv_inj hij)
      dsimp only at hval
      exact Fin.ext (by omega)
    have hab : ∀ i j, a i ≠ b j := by
      intro i j heq
      have hval := congrArg Fin.val (hv_inj heq)
      dsimp only at hval
      omega
    have hbudget : baseForbid.card + (k - 1) * (D + 3) ≤ 100 * (D + 2) ^ 2 := by
      have hm : (k - 1) * (D + 3) ≤ (2 * D) * (D + 3) := Nat.mul_le_mul_right _ (by omega)
      have hexp : (2 * D) * (D + 3) = 2 * (D * D) + 6 * D := by
        simp only [Nat.mul_add, Nat.mul_assoc]; omega
      omega
    obtain ⟨Q, hQ_path, hQ_len, hQ_avoid, hQ_disj⟩ :=
      exists_disjoint_paths_of_isRobust hrob (k - 1) baseForbid a b
        haF hbF ha_inj hb_inj hab hbudget
    have hQw : ∀ j, w ∉ (Q j).support := fun j hz =>
      hQ_avoid j w hz (by simp [baseForbid])
    have hQv0 : ∀ j, v ⟨0, by omega⟩ ∉ (Q j).support := fun j hz =>
      hQ_avoid j _ hz (by simp [baseForbid])
    have hQvk : ∀ j, v ⟨k, by omega⟩ ∉ (Q j).support := fun j hz =>
      hQ_avoid j _ hz (by simp [baseForbid])
    have habs := absorber_of_oddCycle_and_chords hk2 v hv_inj hvw
      (hv0.symm ▸ hwx) (hvlast.symm ▸ hwy) hcyc Q hQ_path hQ_disj hQw hQv0 hQvk
    let A : Finset V :=
      (Finset.univ.image v) ∪ Finset.univ.biUnion (fun j : Fin (k - 1) => (Q j).support.toFinset)
    have hAcard : A.card ≤ 100 * (D + 2) ^ 2 := by
      change ((Finset.univ.image v) ∪
        Finset.univ.biUnion (fun j : Fin (k - 1) => (Q j).support.toFinset)).card ≤
          100 * (D + 2) ^ 2
      have h1 := Finset.card_union_le (Finset.univ.image v)
        (Finset.univ.biUnion (fun j : Fin (k - 1) => (Q j).support.toFinset))
      have h2 : (Finset.univ.image v).card ≤ 2 * k := by
        calc (Finset.univ.image v).card ≤ (Finset.univ : Finset (Fin (2 * k))).card :=
              Finset.card_image_le
          _ = 2 * k := by simp
      have h3 : (Finset.univ.biUnion (fun j : Fin (k - 1) => (Q j).support.toFinset)).card ≤
          (k - 1) * (D + 1) := by
        calc (Finset.univ.biUnion (fun j : Fin (k - 1) => (Q j).support.toFinset)).card
            ≤ ∑ j : Fin (k - 1), ((Q j).support.toFinset).card := Finset.card_biUnion_le
          _ ≤ ∑ _j : Fin (k - 1), (D + 1) := by
              refine Finset.sum_le_sum fun j _ => ?_
              calc ((Q j).support.toFinset).card ≤ (Q j).support.length := List.toFinset_card_le _
                _ = (Q j).length + 1 := Walk.length_support _
                _ ≤ D + 1 := by have := hQ_len j; omega
          _ = (k - 1) * (D + 1) := by simp
      have h4 : (k - 1) * (D + 1) ≤ (2 * D) * (D + 1) := Nat.mul_le_mul_right _ (by omega)
      have hexp : (2 * D) * (D + 1) = 2 * (D * D) + 2 * D := by
        simp only [Nat.mul_add, Nat.mul_assoc]; omega
      omega
    exact ⟨A, habs.two_le_card, hAcard, habs, fun z _ => (hrob.reachable_and_dist_le w z).2⟩

end LocalAbsorber

/-! ## 5. Ported Reflection-Switch Absorber -/

section PortedAbsorber

/-- **Ported Reflection-Switch Absorber (Astra Claim 2 Routing Core):**
Given an ambient graph `G`, a `(D, 100 * (D + 2)^2)`-robust induced piece `J = G[U]`, a root `w`
and distinct neighbors `x, y` of `w` all outside `U`, and three distinct ports `a₀, b₀, b₁ ∈ U`
with `G.Adj x a₀`, `G.Adj y b₀`, `G.Adj y b₁` such that `J - {a₀, b₀, b₁}` is nonbipartite,
there exists an absorber `S ⊆ {x, y} ∪ U` for `w` in `G` with `2 ≤ |S| ≤ 100 * (D + 2)^2`. -/
theorem ported_reflection_absorber {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {U : Finset V} {D : ℕ}
    {w x y : V} (hwU : w ∉ U) (hxU : x ∉ U) (hyU : y ∉ U)
    (hwx : G.Adj w x) (hwy : G.Adj w y) (hxy_ne : x ≠ y)
    {a₀ b₀ b₁ : {v : V // v ∈ U}}
    (hab0 : a₀ ≠ b₀) (hab1 : a₀ ≠ b₁) (hb01 : b₀ ≠ b₁)
    (hxa₀ : G.Adj x a₀.1) (hyb₀ : G.Adj y b₀.1) (hyb₁ : G.Adj y b₁.1)
    (hrob : IsRobust (G.induce (U : Set V)) D (100 * (D + 2) ^ 2))
    (hnb : ¬ IsBipartite (deleteVerts (G.induce (U : Set V)) {a₀, b₀, b₁})) :
    ∃ S : Finset V, S ⊆ insert x (insert y U) ∧ 2 ≤ S.card ∧
      S.card ≤ 100 * (D + 2) ^ 2 ∧ Absorber G w S := by
  have h100 := expand_absorber_budget D
  let J : SimpleGraph {v : V // v ∈ U} := G.induce (U : Set V)
  have hset_eq : ({b₁, a₀, b₀} : Finset {v : V // v ∈ U}) = {a₀, b₀, b₁} := by
    ext z; simp [or_comm, or_left_comm]
  have hnb' : ¬ IsBipartite (deleteVerts J {b₁, a₀, b₀}) := by
    rw [hset_eq]; exact hnb
  obtain ⟨_, Pmid, hPmid_path, hb1_not_Pmid, hPmid_odd, hPmid_ge3, hPmid_le⟩ :=
    exists_odd_path_avoiding_of_nonbipartite hrob hab1.symm hb01.symm hab0 hnb'
  let k : ℕ := (Pmid.length + 3) / 2
  have hk3 : 3 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hPmid_len : Pmid.length = 2 * k - 3 := by omega
  have hk_le : k ≤ 2 * D + 1 := by omega
  have hlast_ne0 : 2 * k - 1 ≠ 0 := by omega
  -- Odd cycle vertices `v 0 = x`, `v 1..v (2k-2) = Pmid`, `v (2k-1) = y`
  let v : Fin (2 * k) → V := fun i =>
    if i.val = 0 then x
    else if i.val = 2 * k - 1 then y
    else (Pmid.getVert (i.val - 1)).1
  have hv_mem_U : ∀ (i : Fin (2 * k)), i.val ≠ 0 → i.val ≠ 2 * k - 1 → v i ∈ U := by
    intro i h0 hl
    simp only [v, h0, hl, ↓reduceIte]
    exact (Pmid.getVert (i.val - 1)).2
  have hv_eq_y : ∀ (i : Fin (2 * k)), i.val = 2 * k - 1 → v i = y := by
    intro i hl
    simp only [v, hl, hlast_ne0, ↓reduceIte]
  have hv_inj : Function.Injective v := by
    intro i j hij
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (by omega)
    · by_cases hjl : j.val = 2 * k - 1
      · have hvi : v i = x := by simp [v, hi0]
        have hvj : v j = y := hv_eq_y j hjl
        exact (hxy_ne (hvi.symm.trans (hij.trans hvj))).elim
      · have hmem : x ∈ U := by
          have : v i = x := by simp [v, hi0]
          rw [← this, hij]
          exact hv_mem_U j hj0 hjl
        exact (hxU hmem).elim
    · by_cases hil : i.val = 2 * k - 1
      · have hvi : v i = y := hv_eq_y i hil
        have hvj : v j = x := by simp [v, hj0]
        exact (hxy_ne (hvj.symm.trans (hij.symm.trans hvi))).elim
      · have hmem : x ∈ U := by
          have : v j = x := by simp [v, hj0]
          rw [← this, ← hij]
          exact hv_mem_U i hi0 hil
        exact (hxU hmem).elim
    · by_cases hil : i.val = 2 * k - 1 <;> by_cases hjl : j.val = 2 * k - 1
      · exact Fin.ext (by omega)
      · have hmem : y ∈ U := by
          rw [← hv_eq_y i hil, hij]
          exact hv_mem_U j hj0 hjl
        exact (hyU hmem).elim
      · have hmem : y ∈ U := by
          rw [← hv_eq_y j hjl, ← hij]
          exact hv_mem_U i hi0 hil
        exact (hyU hmem).elim
      · simp only [v, hi0, hj0, hil, hjl, ↓reduceIte] at hij
        have hsub : Pmid.getVert (i.val - 1) = Pmid.getVert (j.val - 1) := Subtype.ext hij
        have heq := hPmid_path.getVert_injOn (by omega : i.val - 1 ≤ Pmid.length)
          (by omega : j.val - 1 ≤ Pmid.length) hsub
        exact Fin.ext (by omega)
  have hvw : ∀ i : Fin (2 * k), v i ≠ w := by
    intro i heq
    by_cases hi0 : i.val = 0
    · simp only [v, hi0, ↓reduceIte] at heq; exact hwx.ne heq.symm
    · by_cases hil : i.val = 2 * k - 1
      · exact hwy.ne (heq.symm.trans (hv_eq_y i hil))
      · exact hwU (heq ▸ hv_mem_U i hi0 hil)
  have hv0 : v ⟨0, by omega⟩ = x := by simp [v]
  have hvlast : v ⟨2 * k - 1, by omega⟩ = y := hv_eq_y ⟨2 * k - 1, by omega⟩ rfl
  have hv1 : v ⟨1, by omega⟩ = a₀.1 := by
    have h1 : (1 : ℕ) ≠ 2 * k - 1 := by omega
    simp [v, h1]
  have hvpen : v ⟨2 * k - 2, by omega⟩ = b₀.1 := by
    have h1 : 2 * k - 2 ≠ 0 := by omega
    have h2 : 2 * k - 2 ≠ 2 * k - 1 := by omega
    simp only [v, h1, h2, ↓reduceIte]
    have hidx : 2 * k - 2 - 1 = Pmid.length := by omega
    rw [hidx, Pmid.getVert_length]
  have hcyc : ∀ (i : ℕ) (hi : i + 1 < 2 * k), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      rw [hv0, hv1]
      exact hxa₀
    · by_cases hil : i + 1 = 2 * k - 1
      · have hi_eq : (⟨i, by omega⟩ : Fin (2 * k)) = ⟨2 * k - 2, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        have hi1_eq : (⟨i + 1, hi⟩ : Fin (2 * k)) = ⟨2 * k - 1, by omega⟩ := Fin.ext hil
        rw [hi_eq, hi1_eq, hvpen, hvlast]
        exact hyb₀.symm
      · have hi_ne : i ≠ 2 * k - 1 := by omega
        have hi1_ne0 : i + 1 ≠ 0 := by omega
        simp only [v, hi0, hi_ne, hi1_ne0, hil, ↓reduceIte]
        have hstep : i + 1 - 1 = (i - 1) + 1 := by omega
        rw [hstep]
        exact Pmid.adj_getVert_succ (by rw [hPmid_len]; omega)
  -- Route all `k - 1` chord segments inside `J`:
  -- index `0`: `a₀` to `b₁`; index `j ≥ 1`: `Pmid.getVert j` to `Pmid.getVert (2k - 2 - j)`
  let baseForbid : Finset {z : V // z ∈ U} := {Pmid.getVert (k - 1)}
  let aJ : Fin (k - 1) → {z : V // z ∈ U} := fun j => Pmid.getVert j.val
  let bJ : Fin (k - 1) → {z : V // z ∈ U} := fun j =>
    if j.val = 0 then b₁ else Pmid.getVert (2 * k - 2 - j.val)
  have haJ_F : ∀ j, aJ j ∉ baseForbid := by
    intro j hmem
    simp only [baseForbid, Finset.mem_singleton, aJ] at hmem
    have := hPmid_path.getVert_injOn (by omega : j.val ≤ Pmid.length)
      (by omega : k - 1 ≤ Pmid.length) hmem
    omega
  have hbJ_F : ∀ j, bJ j ∉ baseForbid := by
    intro j hmem
    simp only [baseForbid, Finset.mem_singleton, bJ] at hmem
    split_ifs at hmem with hj0
    · exact hb1_not_Pmid (hmem ▸ Pmid.getVert_mem_support (k - 1))
    · have := hPmid_path.getVert_injOn (by omega : 2 * k - 2 - j.val ≤ Pmid.length)
        (by omega : k - 1 ≤ Pmid.length) hmem
      omega
  have haJ_inj : Function.Injective aJ := by
    intro i j hij
    exact Fin.ext (hPmid_path.getVert_injOn (by omega : i.val ≤ Pmid.length)
      (by omega : j.val ≤ Pmid.length) hij)
  have hbJ_inj : Function.Injective bJ := by
    intro i j hij
    dsimp only [bJ] at hij
    split_ifs at hij with hi0 hj0
    · exact Fin.ext (by omega)
    · exact (hb1_not_Pmid (hij ▸ Pmid.getVert_mem_support _)).elim
    · exact (hb1_not_Pmid (hij.symm ▸ Pmid.getVert_mem_support _)).elim
    · have := hPmid_path.getVert_injOn (by omega : 2 * k - 2 - i.val ≤ Pmid.length)
        (by omega : 2 * k - 2 - j.val ≤ Pmid.length) hij
      exact Fin.ext (by omega)
  have habJ : ∀ i j, aJ i ≠ bJ j := by
    intro i j heq
    dsimp only [aJ, bJ] at heq
    split_ifs at heq with hj0
    · exact hb1_not_Pmid (heq ▸ Pmid.getVert_mem_support _)
    · have := hPmid_path.getVert_injOn (by omega : i.val ≤ Pmid.length)
        (by omega : 2 * k - 2 - j.val ≤ Pmid.length) heq
      omega
  have hbudget : baseForbid.card + (k - 1) * (D + 3) ≤ 100 * (D + 2) ^ 2 := by
    have hbc : baseForbid.card = 1 := Finset.card_singleton _
    have hm : (k - 1) * (D + 3) ≤ (2 * D) * (D + 3) := Nat.mul_le_mul_right _ (by omega)
    have hexp : (2 * D) * (D + 3) = 2 * (D * D) + 6 * D := by
      simp only [Nat.mul_add, Nat.mul_assoc]; omega
    omega
  obtain ⟨QJ, hQJ_path, hQJ_len, hQJ_avoid, hQJ_disj⟩ :=
    exists_disjoint_paths_of_isRobust hrob (k - 1) baseForbid aJ bJ
      haJ_F hbJ_F haJ_inj hbJ_inj habJ hbudget
  -- Lift the `J`-paths to `G`, appending the port edge `b₁ — y` to chord `0`
  let emb : J ↪g G := Embedding.induce (U : Set V)
  have haJ_val : ∀ j : Fin (k - 1), emb.toHom (aJ j) = v ⟨j.val + 1, by omega⟩ := by
    intro j
    change (aJ j).1 = v ⟨j.val + 1, by omega⟩
    have h1 : j.val + 1 ≠ 0 := by omega
    have h2 : j.val + 1 ≠ 2 * k - 1 := by omega
    simp only [v, aJ, h1, h2, ↓reduceIte, Nat.add_sub_cancel]
  have hbJ_val_pos : ∀ (j : Fin (k - 1)), j.val ≠ 0 →
      emb.toHom (bJ j) = v ⟨2 * k - (j.val + 1), by omega⟩ := by
    intro j hj0
    change (bJ j).1 = v ⟨2 * k - (j.val + 1), by omega⟩
    have h1 : 2 * k - (j.val + 1) ≠ 0 := by omega
    have h2 : 2 * k - (j.val + 1) ≠ 2 * k - 1 := by omega
    simp only [v, bJ, hj0, h1, h2, ↓reduceIte]
    have hidx : 2 * k - (j.val + 1) - 1 = 2 * k - 2 - j.val := by omega
    rw [hidx]
  have hbJ_val_zero : ∀ (j : Fin (k - 1)), j.val = 0 → emb.toHom (bJ j) = b₁.1 := by
    intro j hj0
    change (bJ j).1 = b₁.1
    simp [bJ, hj0]
  have hv_last_j0 : ∀ (j : Fin (k - 1)), j.val = 0 → v ⟨2 * k - (j.val + 1), by omega⟩ = y := by
    intro j hj0
    have hEq : (⟨2 * k - (j.val + 1), by omega⟩ : Fin (2 * k)) = ⟨2 * k - 1, by omega⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [hEq, hvlast]
  let Q : ∀ j : Fin (k - 1), G.Walk (v ⟨j.val + 1, by omega⟩) (v ⟨2 * k - (j.val + 1), by omega⟩) :=
    fun j =>
      if h : j.val = 0 then
        (((QJ j).map emb.toHom).concat (by rw [hbJ_val_zero j h]; exact hyb₁.symm)).copy
          (haJ_val j) (hv_last_j0 j h).symm
      else
        ((QJ j).map emb.toHom).copy (haJ_val j) (hbJ_val_pos j h)
  have hQ_supp : ∀ (j : Fin (k - 1)) (z : V),
      z ∈ (Q j).support ↔
        (∃ u ∈ (QJ j).support, u.1 = z) ∨ (j.val = 0 ∧ z = y) := by
    intro j z
    dsimp only [Q]
    split_ifs with hj0
    · rw [Walk.support_copy, Walk.support_concat, List.mem_append, List.mem_singleton,
        Walk.support_map, List.mem_map]
      simp only [hj0, true_and]
      rfl
    · rw [Walk.support_copy, Walk.support_map, List.mem_map]
      simp only [hj0, false_and, or_false]
      rfl
  have hQ_path : ∀ j, (Q j).IsPath := by
    intro j
    dsimp only [Q]
    split_ifs with hj0
    · apply isPath_copy_of_isPath
      refine Walk.IsPath.concat ((hQJ_path j).map emb.injective) ?_ _
      rw [Walk.support_map, List.mem_map]
      rintro ⟨u, _, huy⟩
      exact hyU (huy ▸ u.2)
    · exact isPath_copy_of_isPath ((hQJ_path j).map emb.injective) _ _
  have hQ_disj : Pairwise (fun i j => ∀ z, z ∈ (Q i).support → z ∉ (Q j).support) := by
    intro i j hij z hzi hzj
    rw [hQ_supp] at hzi hzj
    rcases hzi with ⟨ui, hui, rfl⟩ | ⟨hi0, rfl⟩
    · rcases hzj with ⟨uj, huj, huEq⟩ | ⟨_, huy⟩
      · have hsub : uj = ui := Subtype.ext huEq
        exact hQJ_disj hij ui hui (hsub ▸ huj)
      · exact hyU (huy ▸ ui.2)
    · rcases hzj with ⟨uj, _, huy⟩ | ⟨hj0, _⟩
      · exact hyU (huy ▸ uj.2)
      · exact hij (Fin.ext (by omega))
  have hQw : ∀ j, w ∉ (Q j).support := by
    intro j hz
    rw [hQ_supp] at hz
    rcases hz with ⟨u, _, huw⟩ | ⟨_, hwy'⟩
    · exact hwU (huw ▸ u.2)
    · exact hwy.ne hwy'
  have hQv0 : ∀ j, v ⟨0, by omega⟩ ∉ (Q j).support := by
    intro j hz
    rw [hv0, hQ_supp] at hz
    rcases hz with ⟨u, _, hux⟩ | ⟨_, hxy'⟩
    · exact hxU (hux ▸ u.2)
    · exact hxy_ne hxy'
  have hvk_eq : v ⟨k, by omega⟩ = (Pmid.getVert (k - 1)).1 := by
    have h1 : k ≠ 0 := by omega
    have h2 : k ≠ 2 * k - 1 := by omega
    simp [v, h1, h2]
  have hQvk : ∀ j, v ⟨k, by omega⟩ ∉ (Q j).support := by
    intro j hz
    rw [hvk_eq, hQ_supp] at hz
    rcases hz with ⟨u, hu, huEq⟩ | ⟨_, hyk⟩
    · have hsub : u = Pmid.getVert (k - 1) := Subtype.ext huEq
      exact hQJ_avoid j u hu (by simp [baseForbid, hsub])
    · exact hyU (hyk ▸ (Pmid.getVert (k - 1)).2)
  have habs := absorber_of_oddCycle_and_chords hk2 v hv_inj hvw
    (hv0.symm ▸ hwx) (hvlast.symm ▸ hwy) hcyc Q hQ_path hQ_disj hQw hQv0 hQvk
  let S : Finset V :=
    (Finset.univ.image v) ∪ Finset.univ.biUnion (fun j : Fin (k - 1) => (Q j).support.toFinset)
  have hSsub : S ⊆ insert x (insert y U) := by
    intro z hz
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_biUnion, List.mem_toFinset] at hz
    simp only [Finset.mem_insert]
    rcases hz with ⟨i, rfl⟩ | ⟨j, hj⟩
    · by_cases hi0 : i.val = 0
      · left; simp [v, hi0]
      · by_cases hil : i.val = 2 * k - 1
        · right; left; exact hv_eq_y i hil
        · right; right; exact hv_mem_U i hi0 hil
    · rcases (hQ_supp j z).mp hj with ⟨u, _, rfl⟩ | ⟨_, rfl⟩
      · right; right; exact u.2
      · right; left; rfl
  have hScard : S.card ≤ 100 * (D + 2) ^ 2 := by
    change ((Finset.univ.image v) ∪
      Finset.univ.biUnion (fun j : Fin (k - 1) => (Q j).support.toFinset)).card ≤
        100 * (D + 2) ^ 2
    have h1 := Finset.card_union_le (Finset.univ.image v)
      (Finset.univ.biUnion (fun j : Fin (k - 1) => (Q j).support.toFinset))
    have h2 : (Finset.univ.image v).card ≤ 2 * k := by
      calc (Finset.univ.image v).card ≤ (Finset.univ : Finset (Fin (2 * k))).card :=
            Finset.card_image_le
        _ = 2 * k := by simp
    have hQlen : ∀ j : Fin (k - 1), (Q j).length ≤ D + 1 := by
      intro j
      dsimp only [Q]
      split_ifs
      · rw [Walk.length_copy, Walk.length_concat, Walk.length_map]
        have := hQJ_len j; omega
      · rw [Walk.length_copy, Walk.length_map]
        have := hQJ_len j; omega
    have h3 : (Finset.univ.biUnion (fun j : Fin (k - 1) => (Q j).support.toFinset)).card ≤
        (k - 1) * (D + 2) := by
      calc (Finset.univ.biUnion (fun j : Fin (k - 1) => (Q j).support.toFinset)).card
          ≤ ∑ j : Fin (k - 1), ((Q j).support.toFinset).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin (k - 1), (D + 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            calc ((Q j).support.toFinset).card ≤ (Q j).support.length := List.toFinset_card_le _
              _ = (Q j).length + 1 := Walk.length_support _
              _ ≤ D + 2 := by have := hQlen j; omega
        _ = (k - 1) * (D + 2) := by simp
    have h4 : (k - 1) * (D + 2) ≤ (2 * D) * (D + 2) := Nat.mul_le_mul_right _ (by omega)
    have hexp : (2 * D) * (D + 2) = 2 * (D * D) + 4 * D := by
      simp only [Nat.mul_add, Nat.mul_assoc]; omega
    omega
  exact ⟨S, hSsub, habs.two_le_card, hScard, habs⟩

end PortedAbsorber

/-! ## 6. Finite Pigeonhole Rooted Selection and Deterministic Rooted Absorber -/

section RootedSelection

/-- The vertex set in `V` of a connected component `C` of `deleteVerts K Z`. -/
noncomputable def compVerts {V : Type*} [Fintype V] (K : SimpleGraph V) (Z : Finset V)
    (C : (deleteVerts K Z).ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter
    (fun v => ∃ hv : v ∉ Z, (deleteVerts K Z).connectedComponentMk ⟨v, hv⟩ = C)

/-- Induced subgraph of `K` on the vertex set of component `C` of `deleteVerts K Z`. -/
abbrev compGraph {V : Type*} [Fintype V] (K : SimpleGraph V) (Z : Finset V)
    (C : (deleteVerts K Z).ConnectedComponent) :
    SimpleGraph {v : V // v ∈ compVerts K Z C} :=
  K.induce (compVerts K Z C : Set V)

lemma mem_compVerts {V : Type*} [Fintype V] {K : SimpleGraph V} {Z : Finset V}
    {C : (deleteVerts K Z).ConnectedComponent} {v : V} :
    v ∈ compVerts K Z C ↔ ∃ hv : v ∉ Z, (deleteVerts K Z).connectedComponentMk ⟨v, hv⟩ = C := by
  classical
  simp [compVerts]

lemma compVerts_disjoint {V : Type*} [Fintype V] (K : SimpleGraph V) (Z : Finset V)
    {C₁ C₂ : (deleteVerts K Z).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (compVerts K Z C₁) (compVerts K Z C₂) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  rcases mem_compVerts.mp h1 with ⟨hv1, hC1⟩
  rcases mem_compVerts.mp h2 with ⟨hv2, hC2⟩
  exact hne (hC1.symm.trans hC2)

lemma not_adj_of_mem_compVerts_ne {V : Type*} [Fintype V] {K : SimpleGraph V} {Z : Finset V}
    {C₁ C₂ : (deleteVerts K Z).ConnectedComponent} (hne : C₁ ≠ C₂)
    {u v : V} (hu : u ∈ compVerts K Z C₁) (hv : v ∈ compVerts K Z C₂) :
    ¬ K.Adj u v := by
  intro hadj
  rcases mem_compVerts.mp hu with ⟨huZ, hC1⟩
  rcases mem_compVerts.mp hv with ⟨hvZ, hC2⟩
  have hadj' : (deleteVerts K Z).Adj ⟨u, huZ⟩ ⟨v, hvZ⟩ := hadj
  have hreach : (deleteVerts K Z).Reachable ⟨u, huZ⟩ ⟨v, hvZ⟩ := hadj'.reachable
  have heq : (deleteVerts K Z).connectedComponentMk ⟨u, huZ⟩ =
      (deleteVerts K Z).connectedComponentMk ⟨v, hvZ⟩ := ConnectedComponent.sound hreach
  exact hne (hC1.symm.trans (heq.trans hC2))

/-- Any family of `k`-near-bipartite components of `K - Z` has total order at most
`k * |S_comps| + 2 * indepNum K`. -/
lemma card_nearBipartite_comps_le {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) (Z : Finset V) (k : ℕ)
    (S_comps : Finset (deleteVerts K Z).ConnectedComponent)
    (hnear : ∀ C ∈ S_comps, IsNearBipartite (compGraph K Z C) k) :
    (S_comps.biUnion (compVerts K Z)).card ≤ k * S_comps.card + 2 * indepNum K := by
  classical
  have hchoose : ∀ C : (deleteVerts K Z).ConnectedComponent,
      C ∈ S_comps →
        ∃ I : Finset V, I ⊆ compVerts K Z C ∧ IsIndepSet K I ∧
          (compVerts K Z C).card ≤ k + 2 * I.card := by
    intro C hC
    rcases hnear C hC with ⟨D_C, hDk, hbip⟩
    obtain ⟨I₀, hI₀indep, hI₀half⟩ := hbip.exists_indepSet_half
    let f : {u : {v : V // v ∈ compVerts K Z C} // u ∉ D_C} ↪ V :=
      ⟨fun x => x.1.1, fun x y hxy => Subtype.ext (Subtype.ext hxy)⟩
    let I : Finset V := I₀.map f
    refine ⟨I, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.1.2
    · rw [isIndepSet_iff]
      intro u hu v hv hadj
      rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
      rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
      exact (isIndepSet_iff.mp hI₀indep) u' hu' v' hv' hadj
    · have hcard_I : I.card = I₀.card := Finset.card_map _
      have hD_le : D_C.card ≤ (compVerts K Z C).card := by
        simpa [Fintype.card_coe] using Finset.card_le_univ D_C
      have hsub : Fintype.card {u : {v : V // v ∈ compVerts K Z C} // u ∉ D_C} + D_C.card =
          (compVerts K Z C).card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
          Nat.sub_add_cancel hD_le]
      omega
  let I_of : (deleteVerts K Z).ConnectedComponent → Finset V := fun C =>
    if hC : C ∈ S_comps then (hchoose C hC).choose else ∅
  have hI_sub : ∀ C ∈ S_comps, I_of C ⊆ compVerts K Z C := by
    intro C hC
    simp only [I_of, hC, ↓reduceDIte]
    exact (hchoose C hC).choose_spec.1
  have hI_indep : ∀ C ∈ S_comps, IsIndepSet K (I_of C) := by
    intro C hC
    simp only [I_of, hC, ↓reduceDIte]
    exact (hchoose C hC).choose_spec.2.1
  have hI_card : ∀ C ∈ S_comps, (compVerts K Z C).card ≤ k + 2 * (I_of C).card := by
    intro C hC
    simp only [I_of, hC, ↓reduceDIte]
    exact (hchoose C hC).choose_spec.2.2
  let I_tot : Finset V := S_comps.biUnion I_of
  have hItot_indep : IsIndepSet K I_tot := by
    rw [isIndepSet_iff]
    intro u hu v hv
    rcases Finset.mem_biUnion.mp hu with ⟨C₁, hC₁, hu₁⟩
    rcases Finset.mem_biUnion.mp hv with ⟨C₂, hC₂, hv₂⟩
    by_cases hEq : C₁ = C₂
    · subst hEq
      exact (isIndepSet_iff.mp (hI_indep C₁ hC₁)) u hu₁ v hv₂
    · exact not_adj_of_mem_compVerts_ne hEq (hI_sub C₁ hC₁ hu₁) (hI_sub C₂ hC₂ hv₂)
  have hItot_le : I_tot.card ≤ indepNum K := card_le_indepNum hItot_indep
  have hI_disj : Set.PairwiseDisjoint (S_comps : Set _) I_of := by
    intro C₁ hC₁ C₂ hC₂ hne
    exact (compVerts_disjoint K Z hne).mono (hI_sub C₁ hC₁) (hI_sub C₂ hC₂)
  have hItot_card : I_tot.card = ∑ C ∈ S_comps, (I_of C).card :=
    Finset.card_biUnion hI_disj
  have hV_disj : Set.PairwiseDisjoint (S_comps : Set _) (compVerts K Z) := by
    intro C₁ _ C₂ _ hne
    exact compVerts_disjoint K Z hne
  calc (S_comps.biUnion (compVerts K Z)).card
      = ∑ C ∈ S_comps, (compVerts K Z C).card := Finset.card_biUnion hV_disj
    _ ≤ ∑ C ∈ S_comps, (k + 2 * (I_of C).card) := Finset.sum_le_sum hI_card
    _ = ∑ _C ∈ S_comps, k + 2 * ∑ C ∈ S_comps, (I_of C).card := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = k * S_comps.card + 2 * I_tot.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, hItot_card]
    _ ≤ k * S_comps.card + 2 * indepNum K := by omega

/-- **Finite Pigeonhole Rooted Selection (Astra §4 exact counting interface):**
Given `h` pairwise disjoint mark sets `B x` of size `b'` (`x ∈ X`) and a separator `Z` of `K`
leaving `M = numComponents (deleteVerts K Z)` components, if
`h * b' > Z.card + 3 * M + 2 * indepNum K + (h + b') * M`,
then some component `C` of `K - Z` is NOT `3`-near-bipartite and contains pairwise distinct
`a₀ ∈ B x` and `b₀, b₁ ∈ B y` for distinct `x, y ∈ X`. -/
theorem exists_ported_piece_of_counting {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) (Z X : Finset V) (B : V → Finset V) (h b' : ℕ)
    (hXcard : X.card = h)
    (hBcard : ∀ x ∈ X, (B x).card = b')
    (hBdisj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (B x) (B y))
    (hbudget : Z.card + 3 * numComponents (deleteVerts K Z) + 2 * indepNum K +
      (h + b') * numComponents (deleteVerts K Z) < h * b') :
    ∃ (C : (deleteVerts K Z).ConnectedComponent) (x y : V)
      (a₀ b₀ b₁ : {v : V // v ∈ compVerts K Z C}),
      ¬ IsNearBipartite (compGraph K Z C) 3 ∧
      x ∈ X ∧ y ∈ X ∧ x ≠ y ∧
      a₀ ≠ b₀ ∧ a₀ ≠ b₁ ∧ b₀ ≠ b₁ ∧
      a₀.1 ∈ B x ∧ b₀.1 ∈ B y ∧ b₁.1 ∈ B y := by
  classical
  let _ : Fintype (deleteVerts K Z).ConnectedComponent := Fintype.ofFinite _
  have hM : numComponents (deleteVerts K Z) = Fintype.card (deleteVerts K Z).ConnectedComponent :=
    numComponents_eq_fintype_card (deleteVerts K Z)
  let B_all : Finset V := X.biUnion B
  have hBall_card : B_all.card = h * b' := by
    rw [Finset.card_biUnion (fun x hx y hy hne => hBdisj x hx y hy hne)]
    calc ∑ x ∈ X, (B x).card = ∑ _x ∈ X, b' := Finset.sum_congr rfl hBcard
      _ = h * b' := by simp [hXcard]
  let BadComps : Finset (deleteVerts K Z).ConnectedComponent :=
    Finset.univ.filter (fun C => IsNearBipartite (compGraph K Z C) 3)
  let GoodComps : Finset (deleteVerts K Z).ConnectedComponent :=
    Finset.univ.filter (fun C => ¬ IsNearBipartite (compGraph K Z C) 3)
  by_contra hno
  -- Show every `C ∈ GoodComps` carries at most `h + b'` marks from `B_all`
  have hgood_bound : ∀ C ∈ GoodComps, (B_all ∩ compVerts K Z C).card ≤ h + b' := by
    intro C hC
    have hnotnear : ¬ IsNearBipartite (compGraph K Z C) 3 := (Finset.mem_filter.mp hC).2
    have hsplit : B_all ∩ compVerts K Z C = X.biUnion (fun x => B x ∩ compVerts K Z C) := by
      ext v
      simp only [B_all, Finset.mem_inter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨a, ha, hvB⟩, hvC⟩
        exact ⟨a, ha, hvB, hvC⟩
      · rintro ⟨a, ha, hvB, hvC⟩
        exact ⟨⟨a, ha, hvB⟩, hvC⟩
    have hdisjC : Set.PairwiseDisjoint (X : Set V) (fun x => B x ∩ compVerts K Z C) := by
      intro x hx y hy hne
      exact (hBdisj x hx y hy hne).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [hsplit, Finset.card_biUnion hdisjC]
    by_cases hrep : ∃ y ∈ X, 2 ≤ (B y ∩ compVerts K Z C).card
    · rcases hrep with ⟨y, hyX, hy2⟩
      have hzero : ∀ x ∈ X, x ≠ y → (B x ∩ compVerts K Z C).card = 0 := by
        intro x hxX hxy
        by_contra hpos
        have hx1 : 0 < (B x ∩ compVerts K Z C).card := Nat.pos_of_ne_zero hpos
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hx1
        obtain ⟨v₀, hv₀, v₁, hv₁, hv01⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (B y ∩ compVerts K Z C).card)
        have hu₀B : u₀ ∈ B x := (Finset.mem_inter.mp hu₀).1
        have hu₀C : u₀ ∈ compVerts K Z C := (Finset.mem_inter.mp hu₀).2
        have hv₀B : v₀ ∈ B y := (Finset.mem_inter.mp hv₀).1
        have hv₀C : v₀ ∈ compVerts K Z C := (Finset.mem_inter.mp hv₀).2
        have hv₁B : v₁ ∈ B y := (Finset.mem_inter.mp hv₁).1
        have hv₁C : v₁ ∈ compVerts K Z C := (Finset.mem_inter.mp hv₁).2
        have hne0 : (⟨u₀, hu₀C⟩ : {v : V // v ∈ compVerts K Z C}) ≠ ⟨v₀, hv₀C⟩ := by
          intro heq
          have hu_eq : u₀ = v₀ := congrArg Subtype.val heq
          exact Finset.disjoint_left.mp (hBdisj x hxX y hyX hxy) hu₀B (hu_eq ▸ hv₀B)
        have hne1 : (⟨u₀, hu₀C⟩ : {v : V // v ∈ compVerts K Z C}) ≠ ⟨v₁, hv₁C⟩ := by
          intro heq
          have hu_eq : u₀ = v₁ := congrArg Subtype.val heq
          exact Finset.disjoint_left.mp (hBdisj x hxX y hyX hxy) hu₀B (hu_eq ▸ hv₁B)
        have hne01 : (⟨v₀, hv₀C⟩ : {v : V // v ∈ compVerts K Z C}) ≠ ⟨v₁, hv₁C⟩ :=
          fun heq => hv01 (congrArg Subtype.val heq)
        exact hno ⟨C, x, y, ⟨u₀, hu₀C⟩, ⟨v₀, hv₀C⟩, ⟨v₁, hv₁C⟩,
          hnotnear, hxX, hyX, hxy, hne0, hne1, hne01, hu₀B, hv₀B, hv₁B⟩
      calc ∑ x ∈ X, (B x ∩ compVerts K Z C).card
          = (B y ∩ compVerts K Z C).card := by
            rw [Finset.sum_eq_single y]
            · intro x hxX hne; exact hzero x hxX hne
            · intro hyNot; exact (hyNot hyX).elim
        _ ≤ (B y).card := Finset.card_le_card Finset.inter_subset_left
        _ = b' := hBcard y hyX
        _ ≤ h + b' := Nat.le_add_left b' h
    · push Not at hrep
      calc ∑ x ∈ X, (B x ∩ compVerts K Z C).card
          ≤ ∑ _x ∈ X, 1 := Finset.sum_le_sum fun x hxX => Nat.lt_succ_iff.mp (hrep x hxX)
        _ = h := by simp [hXcard]
        _ ≤ h + b' := Nat.le_add_right h b'
  -- Cover `B_all` by `Z`, `BadComps`, and `GoodComps` marks
  let V_bad : Finset V := BadComps.biUnion (compVerts K Z)
  let V_good_marks : Finset V := GoodComps.biUnion (fun C => B_all ∩ compVerts K Z C)
  have hcover : B_all ⊆ Z ∪ (V_bad ∪ V_good_marks) := by
    intro v hv
    by_cases hvZ : v ∈ Z
    · exact Finset.mem_union_left _ hvZ
    · refine Finset.mem_union_right _ ?_
      let C : (deleteVerts K Z).ConnectedComponent := (deleteVerts K Z).connectedComponentMk ⟨v, hvZ⟩
      have hvC : v ∈ compVerts K Z C := mem_compVerts.mpr ⟨hvZ, rfl⟩
      by_cases hnear : IsNearBipartite (compGraph K Z C) 3
      · exact Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnear⟩, hvC⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr
            ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnear⟩, Finset.mem_inter.mpr ⟨hv, hvC⟩⟩)
  have hBad_card : V_bad.card ≤ 3 * numComponents (deleteVerts K Z) + 2 * indepNum K := by
    change (BadComps.biUnion (compVerts K Z)).card ≤
      3 * numComponents (deleteVerts K Z) + 2 * indepNum K
    have hle := card_nearBipartite_comps_le K Z 3 BadComps (fun C hC => (Finset.mem_filter.mp hC).2)
    have hBc : BadComps.card ≤ numComponents (deleteVerts K Z) := by
      rw [hM]; exact Finset.card_le_univ BadComps
    omega
  have hGood_card : V_good_marks.card ≤ (h + b') * numComponents (deleteVerts K Z) := by
    have hGc : GoodComps.card ≤ numComponents (deleteVerts K Z) := by
      rw [hM]; exact Finset.card_le_univ GoodComps
    calc V_good_marks.card
        ≤ ∑ C ∈ GoodComps, (B_all ∩ compVerts K Z C).card := Finset.card_biUnion_le
      _ ≤ ∑ _C ∈ GoodComps, (h + b') := Finset.sum_le_sum hgood_bound
      _ = (h + b') * GoodComps.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ (h + b') * numComponents (deleteVerts K Z) := Nat.mul_le_mul_left _ hGc
  have htot : B_all.card ≤ Z.card + V_bad.card + V_good_marks.card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le Z (V_bad ∪ V_good_marks)
    have h3 := Finset.card_union_le V_bad V_good_marks
    omega
  omega

/-- **Hall Cloning Lemma in `T`-Tough Graphs:**
In a `T`-tough finite graph `K`, every independent set `X` of size at least `2` admits pairwise
disjoint neighbor subsets `B x ⊆ N_K(x)` of size `b'` for any natural number `b' ≤ T`. -/
theorem exists_disjoint_neighborSets_of_isTough {V : Type*} [Fintype V] [DecidableEq V]
    {K : SimpleGraph V} {T : ℝ} (hT : IsTough K T)
    {X : Finset V} (hXindep : IsIndepSet K X) (hX2 : 2 ≤ X.card)
    {b' : ℕ} (hb' : (b' : ℝ) ≤ T) :
    ∃ B : V → Finset V,
      (∀ x ∈ X, (B x).card = b') ∧
      (∀ x ∈ X, ∀ v ∈ B x, K.Adj x v) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (B x) (B y)) := by
  classical
  have hKnon : K ≠ ⊤ := by
    intro htop
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
    have hadj : K.Adj u v := by rw [htop]; exact huv
    exact (isIndepSet_iff.mp hXindep) u hu v hv hadj
  let t : ({x : V // x ∈ X} × Fin b') → Finset V := fun p => K.neighborFinset p.1.1
  have hHall : ∀ A : Finset ({x : V // x ∈ X} × Fin b'), A.card ≤ (A.biUnion t).card := by
    intro A
    let I : Finset V := A.image (fun p => p.1.1)
    have hA_le : A.card ≤ I.card * b' := by
      let φ : ({x : V // x ∈ X} × Fin b') → V × Fin b' := fun p => (p.1.1, p.2)
      have hφ_inj : Function.Injective φ := by
        intro p₁ p₂ h
        have h1 : p₁.1.1 = p₂.1.1 := congrArg (Prod.fst : V × Fin b' → V) h
        have h2 : p₁.2 = p₂.2 := congrArg (Prod.snd : V × Fin b' → Fin b') h
        exact Prod.ext (Subtype.ext h1) h2
      have hsub : A.image φ ⊆ I ×ˢ (Finset.univ : Finset (Fin b')) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
      calc A.card = (A.image φ).card := (Finset.card_image_of_injective A hφ_inj).symm
        _ ≤ (I ×ˢ (Finset.univ : Finset (Fin b'))).card := Finset.card_le_card hsub
        _ = I.card * b' := by simp
    rcases I.eq_empty_or_nonempty with hIempty | hIne
    · rw [hIempty, Finset.card_empty, zero_mul] at hA_le
      omega
    · have hIsub : I ⊆ X := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
        exact p.1.2
      have hIindep : IsIndepSet K I := by
        rw [isIndepSet_iff]
        intro u hu v hv
        exact (isIndepSet_iff.mp hXindep) u (hIsub hu) v (hIsub hv)
      have hNge : T * (I.card : ℝ) ≤ ((extNeighbors K I).card : ℝ) :=
        hT.indep_extNeighbors_ge hKnon hIindep hIne
      have hbI : b' * I.card ≤ (extNeighbors K I).card := by
        have hI0 : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
        have hR : (b' : ℝ) * (I.card : ℝ) ≤ ((extNeighbors K I).card : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right hb' hI0) hNge
        exact_mod_cast hR
      have hNsub : extNeighbors K I ⊆ A.biUnion t := by
        intro v hv
        rcases (mem_extNeighbors.mp hv).2 with ⟨x, hxI, hxv⟩
        rcases Finset.mem_image.mp hxI with ⟨p, hpA, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨p, hpA, (K.mem_neighborFinset p.1.1 v).mpr hxv⟩
      have hNle : (extNeighbors K I).card ≤ (A.biUnion t).card := Finset.card_le_card hNsub
      have hcomm : I.card * b' = b' * I.card := Nat.mul_comm _ _
      omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  let B : V → Finset V := fun x =>
    if hx : x ∈ X then Finset.univ.image (fun j : Fin b' => f (⟨x, hx⟩, j)) else ∅
  refine ⟨B, ?_, ?_, ?_⟩
  · intro x hx
    simp only [B, hx, ↓reduceDIte]
    have hinj_x : Function.Injective (fun j : Fin b' => f (⟨x, hx⟩, j)) := by
      intro j₁ j₂ h
      exact congrArg Prod.snd (hf_inj h)
    rw [Finset.card_image_of_injective _ hinj_x]
    simp
  · intro x hx v hv
    simp only [B, hx, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨j, rfl⟩
    exact (K.mem_neighborFinset x _).mp (hf_mem (⟨x, hx⟩, j))
  · intro x hx y hy hxy
    rw [Finset.disjoint_left]
    intro v hvx hvy
    simp only [B, hx, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hvx
    simp only [B, hy, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at hvy
    rcases hvx with ⟨j₁, rfl⟩
    rcases hvy with ⟨j₂, hEq⟩
    have hp := hf_inj hEq
    exact hxy (congrArg (fun p => p.1.1) hp).symm

/-- **Complete Deterministic Rooted Absorber Theorem (Astra Claim 2):**
Let `w` be a root in `G` such that `K := G - w` is `T`-tough, `b' ≤ T`, and `w` has a set `X` of
`h ≥ 2` neighbors in `K` avoiding `W`. If either `X` contains an edge (giving a 2-vertex absorber)
or `K` admits a separator `Z ⊇ X ∪ (W \ {w})` whose components are `(D, 100 * (D + 2)^2)`-robust
and satisfy the finite counting inequality
`h * b' > Z.card + 3 * M + 2 * indepNum K + (h + b') * M`,
then `G` contains an absorber `S` for `w` disjoint from `W` with `2 ≤ |S| ≤ 100 * (D + 2)^2`. -/
theorem rooted_absorber_of_finite_budget {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {w : V} {W : Finset V} {T : ℝ} {D h b' : ℕ}
    (hT : IsTough (deleteVerts G {w}) T)
    (hb' : (b' : ℝ) ≤ T)
    {X : Finset {v : V // v ∉ ({w} : Finset V)}}
    (hXcard : X.card = h)
    (hX2 : 2 ≤ h)
    (hXadj : ∀ x ∈ X, G.Adj w x.1)
    (hXW : ∀ x ∈ X, x.1 ∉ W)
    (hdecomp : IsIndepSet (deleteVerts G {w}) X →
      ∃ Z : Finset {v : V // v ∉ ({w} : Finset V)},
        (∀ x ∈ X, x ∈ Z) ∧
        (∀ v : {v : V // v ∉ ({w} : Finset V)}, v.1 ∈ W → v ∈ Z) ∧
        (∀ C : (deleteVerts (deleteVerts G {w}) Z).ConnectedComponent,
          IsRobust (compGraph (deleteVerts G {w}) Z C) D (100 * (D + 2) ^ 2)) ∧
        Z.card + 3 * numComponents (deleteVerts (deleteVerts G {w}) Z) +
          2 * indepNum (deleteVerts G {w}) +
          (h + b') * numComponents (deleteVerts (deleteVerts G {w}) Z) < h * b') :
    ∃ S : Finset V, Disjoint S W ∧ 2 ≤ S.card ∧ S.card ≤ 100 * (D + 2) ^ 2 ∧ Absorber G w S := by
  have h100 := expand_absorber_budget D
  let K := deleteVerts G {w}
  by_cases hXindep : IsIndepSet K X
  · obtain ⟨Z, hXZ, hWZ, hrob_all, hbudget⟩ := hdecomp hXindep
    obtain ⟨B, hBcard, hBadj, hBdisj⟩ :=
      exists_disjoint_neighborSets_of_isTough hT hXindep (by omega : 2 ≤ X.card) hb'
    obtain ⟨C, x, y, a₀, b₀, b₁, hnotnear, hxX, hyX, hxy_ne, hab0, hab1, hb01,
      ha₀B, hb₀B, hb₁B⟩ :=
      exists_ported_piece_of_counting K Z X B h b' hXcard hBcard hBdisj hbudget
    -- Lift component `C` from `K = deleteVerts G {w}` to `U : Finset V`
    let embW : {v : V // v ∉ ({w} : Finset V)} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let U : Finset V := (compVerts K Z C).map embW
    let eU : {u : {v : V // v ∉ ({w} : Finset V)} // u ∈ compVerts K Z C} ≃ {v : V // v ∈ U} :=
      { toFun := fun u => ⟨u.1.1, Finset.mem_map_of_mem embW u.2⟩
        invFun := fun v =>
          let h := Finset.mem_map.mp v.2
          ⟨h.choose, h.choose_spec.1⟩
        left_inv := fun u => by
          apply Subtype.ext
          have h := (Finset.mem_map.mp (Finset.mem_map_of_mem embW u.2)).choose_spec.2
          exact Subtype.ext h
        right_inv := fun v => by
          apply Subtype.ext
          exact (Finset.mem_map.mp v.2).choose_spec.2 }
    let isoU : compGraph K Z C ≃g G.induce (U : Set V) :=
      { toEquiv := eU
        map_rel_iff' := fun {_ _} => Iff.rfl }
    have hrobU : IsRobust (G.induce (U : Set V)) D (100 * (D + 2) ^ 2) :=
      (hrob_all C).of_iso isoU
    have hnotnearU : ¬ IsNearBipartite (G.induce (U : Set V)) 3 :=
      fun h => hnotnear (h.of_iso isoU.symm)
    have hnbU : ¬ IsBipartite (deleteVerts (G.induce (U : Set V)) {isoU a₀, isoU b₀, isoU b₁}) := by
      intro hbip
      apply hnotnearU
      refine ⟨{isoU a₀, isoU b₀, isoU b₁}, ?_, hbip⟩
      have h1 := Finset.card_insert_le (isoU a₀) ({isoU b₀, isoU b₁} : Finset _)
      have h2 := Finset.card_insert_le (isoU b₀) ({isoU b₁} : Finset _)
      simp only [Finset.card_singleton] at h2
      omega
    have hwU : w ∉ U := by
      intro hw
      rcases Finset.mem_map.mp hw with ⟨u, _, huw⟩
      exact u.2 (Finset.mem_singleton.mpr huw)
    have hxU : x.1 ∉ U := by
      intro hx
      rcases Finset.mem_map.mp hx with ⟨u, huC, hux⟩
      have huEq : u = x := Subtype.ext hux
      rcases mem_compVerts.mp huC with ⟨huZ, _⟩
      exact huZ (huEq ▸ hXZ x hxX)
    have hyU : y.1 ∉ U := by
      intro hy
      rcases Finset.mem_map.mp hy with ⟨u, huC, huy⟩
      have huEq : u = y := Subtype.ext huy
      rcases mem_compVerts.mp huC with ⟨huZ, _⟩
      exact huZ (huEq ▸ hXZ y hyX)
    have hxy_val : x.1 ≠ y.1 := fun h => hxy_ne (Subtype.ext h)
    obtain ⟨S, hSsub, hS2, hSle, hSabs⟩ :=
      ported_reflection_absorber hwU hxU hyU (hXadj x hxX) (hXadj y hyX) hxy_val
        (isoU.injective.ne hab0) (isoU.injective.ne hab1) (isoU.injective.ne hb01)
        (hBadj x hxX a₀.1 ha₀B) (hBadj y hyX b₀.1 hb₀B) (hBadj y hyX b₁.1 hb₁B)
        hrobU hnbU
    have hdisjW : Disjoint S W := by
      rw [Finset.disjoint_left]
      intro v hvS hvW
      have hv := hSsub hvS
      simp only [Finset.mem_insert] at hv
      rcases hv with rfl | rfl | hvU
      · exact hXW x hxX hvW
      · exact hXW y hyX hvW
      · rcases Finset.mem_map.mp hvU with ⟨u, huC, rfl⟩
        rcases mem_compVerts.mp huC with ⟨huZ, _⟩
        exact huZ (hWZ u hvW)
    exact ⟨S, hdisjW, hS2, hSle, hSabs⟩
  · -- `X` contains an edge: immediate 2-vertex triangle absorber
    rw [isIndepSet_iff] at hXindep
    push Not at hXindep
    rcases hXindep with ⟨x, hxX, y, hyX, hxy_adj⟩
    have hxy_val : x.1 ≠ y.1 := fun h => hxy_adj.ne (Subtype.ext h)
    have hSdisj : Disjoint ({x.1, y.1} : Finset V) W := by
      rw [Finset.disjoint_left]
      intro v hv hvW
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hXW x hxX hvW
      · exact hXW y hyX hvW
    refine ⟨{x.1, y.1}, hSdisj, ?_, ?_,
      Absorber.of_triangle (hXadj x hxX) (hXadj y hyX) hxy_adj⟩
    · rw [Finset.card_pair hxy_val]
    · rw [Finset.card_pair hxy_val]; omega

end RootedSelection

end SubSqrtToughness
