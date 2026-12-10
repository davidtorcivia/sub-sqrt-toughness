import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import SubSqrtToughness.Defs
import SubSqrtToughness.CoreDecomp

/-!
# Local Reflection-Switch Absorbers, Lifted-Union Core Bound, and Static Bad-Vertex Bound

Formalizes Sections 2.2, 2.3, and Lemma 3.1 of the paper for `SubSqrtToughness`:

1. **Algebraic `ℤ / (2k)` reflection switch and path expansion (Lemma 2.6 Claim 3):**
   `switchSeq`, `reflectionSwitch_base_path`, `reflectionSwitch_paths`, `glueDisjointPaths`,
   `absorber_of_oddCycle_and_chords`.
2. **Short odd cycles, robust routing, and induced-subgraph helpers:**
   `exists_short_oddCycle_of_nonbipartite`, `IsRobust.exists_path_avoiding`,
   `exists_disjoint_paths_of_isRobust`, `Absorber.induce_mono`, `Absorber.of_induce`.
3. **Lemma 2.6 (`exists_local_absorber_external`):**
   External-root local reflection-switch absorber with `s0(D₀) = 2 D₀² + 4 D₀ + 2`.
4. **Section 2.3 eq. (1) scale checks:**
   `twelve_lt_sStarPrime`, `sStarPrime_lt_sDoubleStar`, `s0_Dlift_lt_sDoubleStar`.
5. **Theorem 2.7 (`exists_lifted_core_absorber`):**
   Independent bad-set core bound via Lemma 2.4, Lemma 2.5, lifted-union `IsRobust L (Dlift n) F`,
   and Lemma 2.6.
6. **Lemma 3.1 (`card_le_six_mul_alpha_of_no_small_absorber`):**
   Static bad-vertex bound `|S| ≤ 6 f₀ α(G[S])`.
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

/-- **Combinatorial `ℤ / (2k)` Reflection Switch (Lemma 2.6 Claim 3):**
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
      (P : ∀ i : Fin m, G.Walk (src i) (dst i)),
      (∀ i, (P i).IsPath) →
      Pairwise (fun i j => ∀ x, x ∈ (P i).support → x ∉ (P j).support) →
      (∀ (i : ℕ) (hi : i + 1 < m),
        G.Adj (dst ⟨i, by omega⟩) (src ⟨i + 1, hi⟩)) →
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

/-! ## 3. Short Odd Cycles, Bipartiteness, Robust Routing, and Induced-Subgraph Helpers -/

section RoutingAndHelpers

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

lemma IsBipartite.of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (h : IsBipartite H) : IsBipartite G := by
  rcases h with ⟨c, hc⟩
  exact ⟨fun v => c (f v), fun u v hadj => hc (f u) (f v) (f.map_rel hadj)⟩

lemma IsBipartite.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) (h : IsBipartite G) : IsBipartite H :=
  h.of_hom iso.symm.toHom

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

/-- Any graph on at most `2` vertices is bipartite. -/
lemma isBipartite_of_card_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 2) : IsBipartite G := by
  classical
  by_cases h0 : Fintype.card V = 0
  · refine ⟨fun _ => true, fun u _ _ => ?_⟩
    have := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  · obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    refine ⟨fun v => decide (v = v₀), fun u v hadj heq => ?_⟩
    have huv : u ≠ v := hadj.ne
    by_cases hu : u = v₀
    · have hv : v = v₀ := by simpa [hu] using heq.symm
      exact huv (hu.trans hv.symm)
    · have hv : v ≠ v₀ := by
        intro hv0
        have : decide (u = v₀) = true := by simpa [hv0] using heq
        exact hu (of_decide_eq_true this)
      have h3 : ({v₀, u, v} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm hu, Ne.symm hv]),
          Finset.card_pair huv]
      have hle : ({v₀, u, v} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      omega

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

private lemma exists_disjoint_paths_of_isRobust_aux {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {D f : ℕ} (hrob : IsRobust G D f) (hD : 1 ≤ D) :
    ∀ (m : ℕ) (baseForbid : Finset V) (a b : Fin m → V),
      (∀ i, a i ∉ baseForbid) →
      (∀ i, b i ∉ baseForbid) →
      Function.Injective a →
      Function.Injective b →
      (∀ i j, a i ≠ b j) →
      baseForbid.card + (m - 1) * (D + 1) ≤ f →
      ∃ Q : ∀ i : Fin m, G.Walk (a i) (b i),
        (∀ i, (Q i).IsPath) ∧
        (∀ i, (Q i).length ≤ D) ∧
        (∀ i, ∀ z ∈ (Q i).support, z ∉ baseForbid) ∧
        Pairwise (fun i j => ∀ z, z ∈ (Q i).support → z ∉ (Q j).support)
  | 0, _, _, _, _, _, _, _, _, _ =>
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | 1, baseForbid, a, b, haF, hbF, _, _, _, hbudget => by
    obtain ⟨p, hp, hplen, hpavoid⟩ :=
      hrob.exists_path_avoiding (by simpa using hbudget) (haF ⟨0, by omega⟩) (hbF ⟨0, by omega⟩)
    refine ⟨fun i => p.copy (by congr 1; exact Fin.ext (by omega))
        (by congr 1; exact Fin.ext (by omega)), ?_, ?_, ?_, ?_⟩
    · intro i; exact isPath_copy_of_isPath hp _ _
    · intro i; rw [Walk.length_copy]; exact hplen
    · intro i z hz; rw [Walk.support_copy] at hz; exact hpavoid z hz
    · intro i j hij; exact (hij (Fin.ext (by omega))).elim
  | m + 2, baseForbid, a, b, haF, hbF, ha_inj, hb_inj, hab, hbudget => by
    let lastIdx : Fin (m + 2) := Fin.last (m + 1)
    let baseForbid' : Finset V := insert (a lastIdx) (insert (b lastIdx) baseForbid)
    have hcard' : baseForbid'.card ≤ baseForbid.card + 2 := by
      change (insert (a lastIdx) (insert (b lastIdx) baseForbid)).card ≤ baseForbid.card + 2
      have h1 := Finset.card_insert_le (a lastIdx) (insert (b lastIdx) baseForbid)
      have h2 := Finset.card_insert_le (b lastIdx) baseForbid
      omega
    have hbudget' : baseForbid'.card + (m + 1 - 1) * (D + 1) ≤ f := by
      have hmul : (m + 1) * (D + 1) = m * (D + 1) + (D + 1) := Nat.succ_mul m (D + 1)
      have hsub1 : m + 2 - 1 = m + 1 := by omega
      have hsub2 : m + 1 - 1 = m := by omega
      rw [hsub1] at hbudget
      rw [hsub2]
      omega
    have haF' : ∀ i : Fin (m + 1), a i.castSucc ∉ baseForbid' := by
      intro i hmem
      simp only [baseForbid', Finset.mem_insert] at hmem
      rcases hmem with h1 | h2 | h3
      · exact Fin.castSucc_ne_last i (ha_inj h1)
      · exact hab i.castSucc lastIdx h2
      · exact haF i.castSucc h3
    have hbF' : ∀ i : Fin (m + 1), b i.castSucc ∉ baseForbid' := by
      intro i hmem
      simp only [baseForbid', Finset.mem_insert] at hmem
      rcases hmem with h1 | h2 | h3
      · exact hab lastIdx i.castSucc h1.symm
      · exact Fin.castSucc_ne_last i (hb_inj h2)
      · exact hbF i.castSucc h3
    obtain ⟨Qprev, hprev_path, hprev_len, hprev_avoid, hprev_disj⟩ :=
      exists_disjoint_paths_of_isRobust_aux hrob hD (m + 1) baseForbid'
        (fun i => a i.castSucc) (fun i => b i.castSucc) haF' hbF'
        (ha_inj.comp (Fin.castSucc_injective (m + 1)))
        (hb_inj.comp (Fin.castSucc_injective (m + 1)))
        (fun i j => hab i.castSucc j.castSucc) hbudget'
    let F_last : Finset V :=
      baseForbid ∪ Finset.univ.biUnion (fun i : Fin (m + 1) => (Qprev i).support.toFinset)
    have hFlast_card : F_last.card ≤ f := by
      change (baseForbid ∪
        Finset.univ.biUnion (fun i : Fin (m + 1) => (Qprev i).support.toFinset)).card ≤ f
      have hbi : (Finset.univ.biUnion (fun i : Fin (m + 1) => (Qprev i).support.toFinset)).card ≤
          (m + 1) * (D + 1) := by
        calc (Finset.univ.biUnion (fun i : Fin (m + 1) => (Qprev i).support.toFinset)).card
            ≤ ∑ i : Fin (m + 1), ((Qprev i).support.toFinset).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin (m + 1), (D + 1) := by
              refine Finset.sum_le_sum fun i _ => ?_
              calc ((Qprev i).support.toFinset).card
                  ≤ (Qprev i).support.length := List.toFinset_card_le _
                _ = (Qprev i).length + 1 := Walk.length_support _
                _ ≤ D + 1 := Nat.add_le_add_right (hprev_len i) 1
          _ = (m + 1) * (D + 1) := by simp
      have hu := Finset.card_union_le baseForbid
        (Finset.univ.biUnion (fun i : Fin (m + 1) => (Qprev i).support.toFinset))
      have hsub1 : m + 2 - 1 = m + 1 := by omega
      rw [hsub1] at hbudget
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
    let Q : ∀ i : Fin (m + 2), G.Walk (a i) (b i) :=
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

/-- Sequentially route `m` pairwise vertex-disjoint simple paths of length at most `D` between
`m` pairwise disjoint endpoint pairs, all avoiding `baseForbid`, inside a `(D, f)`-robust graph
whenever `|baseForbid| + (m - 1) * (D + 1) ≤ f`. -/
lemma exists_disjoint_paths_of_isRobust {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {D f : ℕ} (hrob : IsRobust G D f)
    (m : ℕ) (baseForbid : Finset V) (a b : Fin m → V)
    (haF : ∀ i, a i ∉ baseForbid)
    (hbF : ∀ i, b i ∉ baseForbid)
    (ha_inj : Function.Injective a)
    (hb_inj : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j)
    (hbudget : baseForbid.card + (m - 1) * (D + 1) ≤ f) :
    ∃ Q : ∀ i : Fin m, G.Walk (a i) (b i),
      (∀ i, (Q i).IsPath) ∧
      (∀ i, (Q i).length ≤ D) ∧
      (∀ i, ∀ z ∈ (Q i).support, z ∉ baseForbid) ∧
      Pairwise (fun i j => ∀ z, z ∈ (Q i).support → z ∉ (Q j).support) := by
  cases m with
  | zero =>
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m' =>
    by_cases hD0 : D = 0
    · subst hD0
      obtain ⟨p, _, hplen, _⟩ :=
        hrob.exists_path_avoiding (by omega : baseForbid.card ≤ f)
          (haF ⟨0, by omega⟩) (hbF ⟨0, by omega⟩)
      have hpos := one_le_length_of_ne p (hab ⟨0, by omega⟩ ⟨0, by omega⟩)
      omega
    · exact exists_disjoint_paths_of_isRobust_aux hrob (by omega) (m' + 1) baseForbid a b
        haF hbF ha_inj hb_inj hab hbudget

private lemma card_finsetSubtype_le {V : Type*} (A : Finset V) (p : V → Prop) [DecidablePred p] :
    (A.subtype p).card ≤ A.card := by
  rw [Finset.card_subtype]
  exact Finset.card_filter_le A p

private lemma card_coe_finset_set {V : Type*} (S : Finset V) [Fintype ↥(S : Set V)] :
    Fintype.card ↥(S : Set V) = S.card := by
  classical
  have h1 : Fintype.card ↥(S : Set V) = Fintype.card {v : V // v ∈ S} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_coe)
  rw [h1, Fintype.card_coe]

/-- Monotonicity of induced-subgraph absorbers under inclusion `W₁ ⊆ W₂`. -/
lemma Absorber.induce_mono {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {W₁ W₂ : Finset V} (hsub : W₁ ⊆ W₂) {w : V} {A : Finset V}
    (hw : w ∈ W₁) (hA : A ⊆ W₁)
    (h : Absorber (G.induce (W₁ : Set V)) ⟨w, hw⟩ (A.subtype (· ∈ W₁))) :
    Absorber (G.induce (W₂ : Set V)) ⟨w, hsub hw⟩ (A.subtype (· ∈ W₂)) := by
  let emb : G.induce (W₁ : Set V) ↪g G.induce (W₂ : Set V) :=
    { toFun := fun x => ⟨x.1, hsub x.2⟩
      inj' := fun _ _ hEq => Subtype.ext (Subtype.mk.inj hEq)
      map_rel_iff' := Iff.rfl }
  have hmap := h.map_embedding emb
  have hset : (A.subtype (· ∈ W₁)).map emb.toEmbedding = A.subtype (· ∈ W₂) := by
    ext ⟨x, hx₂⟩
    simp only [Finset.mem_map, Finset.mem_subtype, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨⟨y, hy₁⟩, hyA, hEq⟩
      have hyx : y = x := Subtype.mk.inj hEq
      exact hyx ▸ hyA
    · intro hxA
      exact ⟨⟨x, hA hxA⟩, hxA, rfl⟩
  rw [hset] at hmap
  exact hmap

/-- Lifting an absorber from an induced subgraph `G[W]` to the ambient graph `G`. -/
lemma Absorber.of_induce {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {W : Finset V} {w : V} {A : Finset V}
    (hw : w ∈ W) (hA : A ⊆ W)
    (h : Absorber (G.induce (W : Set V)) ⟨w, hw⟩ (A.subtype (· ∈ W))) :
    Absorber G w A := by
  let emb : G.induce (W : Set V) ↪g G := Embedding.induce (W : Set V)
  have hmap := h.map_embedding emb
  have hset : (A.subtype (· ∈ W)).map emb.toEmbedding = A := by
    ext x
    simp only [Finset.mem_map, Finset.mem_subtype, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨⟨y, _⟩, hyA, rfl⟩
      exact hyA
    · intro hxA
      exact ⟨⟨x, hA hxA⟩, hxA, rfl⟩
  rw [hset] at hmap
  exact hmap

/-- Deleting `F ∩ U` from `G[U]` is isomorphic to `G[U \ F]`. -/
def induceSdiffIso {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U F : Finset V) :
    deleteVerts (G.induce (U : Set V)) (F.subtype (· ∈ U)) ≃g
      G.induce ((U \ F : Finset V) : Set V) where
  toEquiv :=
    { toFun := fun x =>
        ⟨x.1.1, Finset.mem_sdiff.mpr ⟨x.1.2, fun hxF =>
          x.2 ((Finset.mem_subtype (p := (· ∈ U))).mpr hxF)⟩⟩
      invFun := fun y =>
        have hy : y.1 ∈ U ∧ y.1 ∉ F := Finset.mem_sdiff.mp y.2
        ⟨⟨y.1, hy.1⟩, fun hmem => hy.2 ((Finset.mem_subtype (p := (· ∈ U))).mp hmem)⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  map_rel_iff' := Iff.rfl

/-- Canonical isomorphism between `K.induce (S : Set {v // v ∈ U})` (where `K = H[U]`) and
`H.induce ((S.map Subtype.val) : Set V)`. -/
noncomputable def induceCompMapIso {V : Type*} (H : SimpleGraph V) (U : Finset V)
    (S : Finset {v : V // v ∈ U}) :
    (H.induce (U : Set V)).induce (S : Set {v : V // v ∈ U}) ≃g
      H.induce ((S.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) where
  toEquiv :=
    { toFun := fun x =>
        ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_map_of_mem ⟨Subtype.val, Subtype.val_injective⟩
          (Finset.mem_coe.mp x.2))⟩
      invFun := fun y =>
        have h := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
        ⟨h.choose, Finset.mem_coe.mpr h.choose_spec.1⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        exact (Finset.mem_map.mp (Finset.mem_map_of_mem ⟨Subtype.val, Subtype.val_injective⟩
          (Finset.mem_coe.mp x.2))).choose_spec.2
      right_inv := fun y => by
        apply Subtype.ext
        exact (Finset.mem_map.mp (Finset.mem_coe.mp y.2)).choose_spec.2 }
  map_rel_iff' := Iff.rfl

end RoutingAndHelpers

/-! ## 4. Lemma 2.6: External-Root Local Reflection-Switch Absorber -/

section LocalAbsorberExternal

/-- Odd-path extraction inside a `(D₀, s0 D₀)`-robust graph `J'` whose deletion of `{x, y}` is
nonbipartite (Lemma 2.6 Claim 1). -/
private lemma exists_odd_path_of_nonbipartite_s0 {V : Type*} [Fintype V] [DecidableEq V]
    {J' : SimpleGraph V} {D₀ : ℕ} (hD₀ : 1 ≤ D₀)
    (hrob : IsRobust J' D₀ (s0 D₀))
    {x y : V} (hxy : x ≠ y)
    (hnb : ¬ IsBipartite (deleteVerts J' {x, y})) :
    ∃ P : J'.Walk x y,
      P.IsPath ∧ P.length % 2 = 1 ∧ 3 ≤ P.length ∧ P.length ≤ 4 * D₀ := by
  have hs0_def : s0 D₀ = 2 * D₀ ^ 2 + 4 * D₀ + 2 := rfl
  have hDsq : D₀ ≤ D₀ ^ 2 := by
    rw [sq]
    exact Nat.le_mul_self D₀
  let S₂ : Finset V := {x, y}
  have hS₂card : S₂.card ≤ 2 := Finset.card_le_two
  have hrob2 : IsRobust (deleteVerts J' S₂) D₀ 0 :=
    (hrob.mono_f (by omega : 0 + 2 ≤ s0 D₀)).of_deleteVerts hS₂card
  obtain ⟨u₀, C₁, m, hC₁, hC₁len, hm1, hmD⟩ := exists_short_oddCycle_of_nonbipartite hrob2 hnb
  let emb : deleteVerts J' S₂ ↪g J' := Embedding.induce _
  have hemb_u₀ : emb.toHom u₀ = u₀.1 := rfl
  let C : J'.Walk u₀.1 u₀.1 := (C₁.map emb.toHom).copy hemb_u₀ hemb_u₀
  have hC : C.IsCycle := (Walk.isCycle_copy _ _).mpr (hC₁.map emb.injective)
  have hClen : C.length = 2 * m + 1 := by
    dsimp only [C]; rw [Walk.length_copy, Walk.length_map]; exact hC₁len
  have hC_avoid : ∀ z ∈ C.support, z ∉ S₂ := by
    intro z hz
    dsimp only [C] at hz
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨v, _, rfl⟩
    exact v.2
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
    have hVC_avoid : ∀ z ∈ VC, z ∉ S₂ := fun z hz => hC_avoid z ((hmem_VC z).mp hz)
    have hVC_card : VC.card ≤ 2 * D₀ + 1 := by
      calc VC.card ≤ q.support.length := List.toFinset_card_le _
        _ = q.length + 1 := Walk.length_support _
        _ = 2 * m + 1 := by rw [hq_len]
        _ ≤ 2 * D₀ + 1 := by omega
    have hc0_VC : c₀ ∈ VC := List.mem_toFinset.mpr q.end_mem_support
    have hc1_VC : c₁ ∈ VC := List.mem_toFinset.mpr q.start_mem_support
    let F₁ : Finset V := (VC.erase c₀) ∪ {y}
    have hF₁card : F₁.card ≤ s0 D₀ := by
      change ((VC.erase c₀) ∪ ({y} : Finset V)).card ≤ s0 D₀
      have h1 := Finset.card_union_le (VC.erase c₀) ({y} : Finset V)
      have h2 := Finset.card_erase_le (s := VC) (a := c₀)
      simp only [Finset.card_singleton] at h1
      omega
    have hx_not_F₁ : x ∉ F₁ := by
      simp only [F₁, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      rintro (⟨_, hVC⟩ | h1)
      · exact hVC_avoid x hVC (by simp [S₂])
      · exact hxy h1
    have hc0_not_F₁ : c₀ ∉ F₁ := by
      simp only [F₁, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      rintro (⟨hne, _⟩ | h1)
      · exact hne rfl
      · exact hVC_avoid c₀ hc0_VC (by simp [S₂, h1])
    obtain ⟨Pa, hPa_path, hPa_len, hPa_avoid⟩ :=
      hrob.exists_path_avoiding hF₁card hx_not_F₁ hc0_not_F₁
    have hPa_pos : 1 ≤ Pa.length :=
      one_le_length_of_ne Pa (fun heq => hVC_avoid x (heq ▸ hc0_VC) (by simp [S₂]))
    let F₂ : Finset V := (VC.erase c₁) ∪ Pa.support.toFinset
    have hF₂card : F₂.card ≤ s0 D₀ := by
      change ((VC.erase c₁) ∪ Pa.support.toFinset).card ≤ s0 D₀
      have h1 := Finset.card_union_le (VC.erase c₁) Pa.support.toFinset
      have h2 := Finset.card_erase_le (s := VC) (a := c₁)
      have h3 : Pa.support.toFinset.card ≤ D₀ + 1 := by
        calc Pa.support.toFinset.card ≤ Pa.support.length := List.toFinset_card_le _
          _ = Pa.length + 1 := Walk.length_support _
          _ ≤ D₀ + 1 := by omega
      omega
    have hy_not_F₂ : y ∉ F₂ := by
      simp only [F₂, Finset.mem_union, Finset.mem_erase, List.mem_toFinset]
      rintro (⟨_, hVC⟩ | h2)
      · exact hVC_avoid y hVC (by simp [S₂])
      · exact hPa_avoid y h2 (by simp [F₁])
    have hc1_not_F₂ : c₁ ∉ F₂ := by
      simp only [F₂, Finset.mem_union, Finset.mem_erase, List.mem_toFinset]
      rintro (⟨hne, _⟩ | h2)
      · exact hne rfl
      · exact hPa_avoid c₁ h2 (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hc01.symm, hc1_VC⟩))
    obtain ⟨Pb, hPb_path, hPb_len, hPb_avoid⟩ :=
      hrob.exists_path_avoiding hF₂card hy_not_F₂ hc1_not_F₂
    have hPb_pos : 1 ≤ Pb.length :=
      one_le_length_of_ne Pb (fun heq => hVC_avoid y (heq ▸ hc1_VC) (by simp [S₂]))
    have harc : ∃ arc : J'.Walk c₀ c₁, arc.IsPath ∧
        (∀ z ∈ arc.support, z ∈ VC) ∧
        1 ≤ arc.length ∧ arc.length ≤ 2 * D₀ ∧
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
    have hinter1 : ∀ z, z ∈ arc.support → z ∈ Pb.reverse.support → z = c₁ := by
      intro z hza' hzb'
      rw [Walk.support_reverse, List.mem_reverse] at hzb'
      by_contra hne
      have hmemF₂ : z ∈ F₂ :=
        Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, harc_VC z hza'⟩)
      exact hPb_avoid z hzb' hmemF₂
    let arcPb : J'.Walk c₀ y := arc.append Pb.reverse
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
          Finset.mem_union_right _ (List.mem_toFinset.mpr hza')
        exact (hPb_avoid z hzPb hmemF₂).elim
    let P : J'.Walk x y := Pa.append arcPb
    have hP_path : P.IsPath := isPath_append_of_inter_eq hPa_path harcPb_path hinter2
    have hPlen : P.length = Pa.length + arc.length + Pb.length := by
      simp only [P, arcPb, Walk.length_append, Walk.length_reverse]
      omega
    exact ⟨P, hP_path, by omega, by omega, by omega⟩

/-- **Lemma 2.6 (External-root local reflection-switch absorber):**
Given `1 ≤ D₀`, an ambient graph `H'`, a `(D₀, s0 D₀)`-robust induced piece `J' = H'[U]`, and an
external root `w ∉ U` with distinct neighbors `x, y ∈ U` such that `J' - {x, y}` is nonbipartite,
`H'[insert w U]` contains a simple absorber for `w` on support `A ⊆ U` with `2 ≤ |A| ≤ s0 D₀`. -/
theorem exists_local_absorber_external {V : Type*} [Fintype V] [DecidableEq V]
    {D₀ : ℕ} (hD₀ : 1 ≤ D₀)
    (H' : SimpleGraph V) (U : Finset V) (w x y : V)
    (hwU : w ∉ U) (hxU : x ∈ U) (hyU : y ∈ U) (hxy : x ≠ y)
    (hwx : H'.Adj w x) (hwy : H'.Adj w y)
    (hrob : IsRobust (H'.induce (U : Set V)) D₀ (s0 D₀))
    (hnb : ¬ IsBipartite (deleteVerts (H'.induce (U : Set V)) {⟨x, hxU⟩, ⟨y, hyU⟩})) :
    ∃ A : Finset V, A ⊆ U ∧ 2 ≤ A.card ∧ A.card ≤ s0 D₀ ∧
      Absorber (H'.induce ((insert w U : Finset V) : Set V)) ⟨w, Finset.mem_insert_self w U⟩
        (A.subtype (· ∈ insert w U)) := by
  let Hw := H'.induce ((insert w U : Finset V) : Set V)
  let w' : {v : V // v ∈ insert w U} := ⟨w, Finset.mem_insert_self w U⟩
  let x' : {v : V // v ∈ insert w U} := ⟨x, Finset.mem_insert_of_mem hxU⟩
  let y' : {v : V // v ∈ insert w U} := ⟨y, Finset.mem_insert_of_mem hyU⟩
  by_cases hxy_adj : H'.Adj x y
  · refine ⟨{x, y}, ?_, ?_, ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · rw [Finset.card_pair hxy]
    · rw [Finset.card_pair hxy]; unfold s0; omega
    · have hsub_eq : ({x, y} : Finset V).subtype (· ∈ insert w U) = {x', y'} := by
        ext ⟨z, hz⟩
        simp only [Finset.mem_subtype, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          x', y']
      rw [hsub_eq]
      exact Absorber.of_triangle (G := Hw) hwx hwy hxy_adj
  · let J' := H'.induce (U : Set V)
    have hxyU : (⟨x, hxU⟩ : {v : V // v ∈ U}) ≠ ⟨y, hyU⟩ := fun h => hxy (congrArg Subtype.val h)
    obtain ⟨P, hP_path, hP_odd, hP_ge3, hP_le⟩ :=
      exists_odd_path_of_nonbipartite_s0 hD₀ hrob hxyU hnb
    let k : ℕ := (P.length + 1) / 2
    have hk2 : 2 ≤ k := by omega
    have hPlen : P.length = 2 * k - 1 := by omega
    have hk_le : k ≤ 2 * D₀ := by omega
    let vU : Fin (2 * k) → {v : V // v ∈ U} := fun i => P.getVert i.val
    have hvU_inj : Function.Injective vU := by
      intro i j hij
      apply Fin.ext
      exact hP_path.getVert_injOn (by omega : i.val ≤ P.length)
        (by omega : j.val ≤ P.length) hij
    have hvU0 : vU ⟨0, by omega⟩ = ⟨x, hxU⟩ := P.getVert_zero
    have hvUlast : vU ⟨2 * k - 1, by omega⟩ = ⟨y, hyU⟩ := by
      dsimp only [vU]
      rw [← hPlen]
      exact P.getVert_length
    have hcycU : ∀ (i : ℕ) (hi : i + 1 < 2 * k),
        J'.Adj (vU ⟨i, by omega⟩) (vU ⟨i + 1, hi⟩) := by
      intro i hi
      exact P.adj_getVert_succ (i := i) (by omega)
    let baseForbid : Finset {v : V // v ∈ U} := {vU ⟨0, by omega⟩, vU ⟨k, by omega⟩}
    have hbaseCard : baseForbid.card ≤ 2 := Finset.card_le_two
    let a : Fin (k - 1) → {v : V // v ∈ U} := fun j => vU ⟨j.val + 1, by omega⟩
    let b : Fin (k - 1) → {v : V // v ∈ U} := fun j => vU ⟨2 * k - (j.val + 1), by omega⟩
    have haF : ∀ j, a j ∉ baseForbid := by
      intro j hmem
      simp only [baseForbid, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · have := congrArg Fin.val (hvU_inj h1); dsimp only at this; omega
      · have := congrArg Fin.val (hvU_inj h2); dsimp only at this; omega
    have hbF : ∀ j, b j ∉ baseForbid := by
      intro j hmem
      simp only [baseForbid, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · have := congrArg Fin.val (hvU_inj h1); dsimp only at this; omega
      · have := congrArg Fin.val (hvU_inj h2); dsimp only at this; omega
    have ha_inj : Function.Injective a := by
      intro i j hij
      have hval := congrArg Fin.val (hvU_inj hij)
      dsimp only at hval
      exact Fin.ext (by omega)
    have hb_inj : Function.Injective b := by
      intro i j hij
      have hval := congrArg Fin.val (hvU_inj hij)
      dsimp only at hval
      exact Fin.ext (by omega)
    have hab : ∀ i j, a i ≠ b j := by
      intro i j heq
      have hval := congrArg Fin.val (hvU_inj heq)
      dsimp only at hval
      omega
    have hbudget : baseForbid.card + (k - 1 - 1) * (D₀ + 1) ≤ s0 D₀ := by
      have hm : (k - 1 - 1) * (D₀ + 1) ≤ (2 * D₀) * (D₀ + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hexp : (2 * D₀) * (D₀ + 1) = 2 * D₀ ^ 2 + 2 * D₀ := by ring
      unfold s0
      omega
    obtain ⟨QU, hQU_path, hQU_len, hQU_avoid, hQU_disj⟩ :=
      exists_disjoint_paths_of_isRobust hrob (k - 1) baseForbid a b
        haF hbF ha_inj hb_inj hab hbudget
    -- Lift `vU` and `QU` into `Hw = H'[insert w U]`
    let emb : J' ↪g Hw :=
      { toFun := fun u => ⟨u.1, Finset.mem_insert_of_mem u.2⟩
        inj' := fun _ _ hEq => Subtype.ext (Subtype.mk.inj hEq)
        map_rel_iff' := Iff.rfl }
    let v : Fin (2 * k) → {z : V // z ∈ insert w U} := fun i => emb (vU i)
    let Q : ∀ j : Fin (k - 1), Hw.Walk (v ⟨j.val + 1, by omega⟩) (v ⟨2 * k - (j.val + 1), by omega⟩) :=
      fun j => (QU j).map emb.toHom
    have hv_inj : Function.Injective v := emb.injective.comp hvU_inj
    have hvw : ∀ i : Fin (2 * k), v i ≠ w' := by
      intro i hEq
      have : (vU i).1 = w := congrArg Subtype.val hEq
      exact hwU (this ▸ (vU i).2)
    have hw0 : Hw.Adj w' (v ⟨0, by omega⟩) := by
      change H'.Adj w (vU ⟨0, by omega⟩).1
      rw [hvU0]; exact hwx
    have hwlast : Hw.Adj w' (v ⟨2 * k - 1, by omega⟩) := by
      change H'.Adj w (vU ⟨2 * k - 1, by omega⟩).1
      rw [hvUlast]; exact hwy
    have hcyc : ∀ (i : ℕ) (hi : i + 1 < 2 * k), Hw.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩) :=
      fun i hi => emb.map_rel_iff.mpr (hcycU i hi)
    have hQ_path : ∀ j, (Q j).IsPath := fun j => (hQU_path j).map emb.injective
    have hQ_disj : Pairwise (fun i j => ∀ z, z ∈ (Q i).support → z ∉ (Q j).support) := by
      intro i j hij z hzi hzj
      rw [Walk.support_map, List.mem_map] at hzi hzj
      rcases hzi with ⟨ui, hui, rfl⟩
      rcases hzj with ⟨uj, huj, huEq⟩
      exact hQU_disj hij ui hui (emb.injective huEq ▸ huj)
    have hQw : ∀ j, w' ∉ (Q j).support := by
      intro j hz
      rw [Walk.support_map, List.mem_map] at hz
      rcases hz with ⟨u, _, huw⟩
      have : u.1 = w := congrArg Subtype.val huw
      exact hwU (this ▸ u.2)
    have hQv0 : ∀ j, v ⟨0, by omega⟩ ∉ (Q j).support := by
      intro j hz
      rw [Walk.support_map, List.mem_map] at hz
      rcases hz with ⟨u, hu, huEq⟩
      exact hQU_avoid j u hu (by simp [baseForbid, emb.injective huEq])
    have hQvk : ∀ j, v ⟨k, by omega⟩ ∉ (Q j).support := by
      intro j hz
      rw [Walk.support_map, List.mem_map] at hz
      rcases hz with ⟨u, hu, huEq⟩
      exact hQU_avoid j u hu (by simp [baseForbid, emb.injective huEq])
    have habs := absorber_of_oddCycle_and_chords hk2 v hv_inj hvw hw0 hwlast hcyc
      Q hQ_path hQ_disj hQw hQv0 hQvk
    let AU : Finset {z : V // z ∈ U} :=
      (Finset.univ.image vU) ∪ Finset.univ.biUnion (fun j : Fin (k - 1) => (QU j).support.toFinset)
    let A : Finset V := AU.image Subtype.val
    have hAsub : A ⊆ U := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨u, _, rfl⟩
      exact u.2
    have hAsub_eq :
        (Finset.univ.image v) ∪
          Finset.univ.biUnion (fun j : Fin (k - 1) => (Q j).support.toFinset) =
        A.subtype (· ∈ insert w U) := by
      ext ⟨z, hz⟩
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_biUnion, List.mem_toFinset, Finset.mem_subtype, A, AU, Q, v,
        Walk.support_map, List.mem_map]
      constructor
      · rintro (⟨i, hEq⟩ | ⟨j, u, hu, hEq⟩)
        · exact ⟨vU i, Or.inl ⟨i, rfl⟩, congrArg Subtype.val hEq⟩
        · exact ⟨u, Or.inr ⟨j, hu⟩, congrArg Subtype.val hEq⟩
      · rintro ⟨u, ⟨i, rfl⟩ | ⟨j, hu⟩, rfl⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨j, u, hu, rfl⟩
    have habs' : Absorber Hw w' (A.subtype (· ∈ insert w U)) := by
      rwa [← hAsub_eq]
    have hAcard_ge2 : 2 ≤ A.card := by
      have h2 := habs'.two_le_card
      have hsub_le : (A.subtype (· ∈ insert w U)).card ≤ A.card := card_finsetSubtype_le _ _
      omega
    have hAU_eq :
        AU = (Finset.univ.image vU) ∪
          Finset.univ.biUnion (fun j : Fin (k - 1) => ((QU j).support.toFinset.erase (a j)).erase (b j)) := by
      ext u
      simp only [AU, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_erase, List.mem_toFinset]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨j, hj⟩)
        · exact Or.inl ⟨i, rfl⟩
        · by_cases h1 : u = a j
          · exact Or.inl ⟨⟨j.val + 1, by omega⟩, h1.symm⟩
          · by_cases h2 : u = b j
            · exact Or.inl ⟨⟨2 * k - (j.val + 1), by omega⟩, h2.symm⟩
            · exact Or.inr ⟨j, h2, h1, hj⟩
      · rintro (⟨i, rfl⟩ | ⟨j, _, _, hj⟩)
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨j, hj⟩
    have hAcard_le : A.card ≤ s0 D₀ := by
      have hA_eq : A.card = AU.card := Finset.card_image_of_injective AU Subtype.val_injective
      rw [hA_eq, hAU_eq]
      have h1 := Finset.card_union_le (Finset.univ.image vU)
        (Finset.univ.biUnion (fun j : Fin (k - 1) => ((QU j).support.toFinset.erase (a j)).erase (b j)))
      have h2 : (Finset.univ.image vU).card ≤ 2 * k := by
        calc (Finset.univ.image vU).card ≤ (Finset.univ : Finset (Fin (2 * k))).card :=
              Finset.card_image_le
          _ = 2 * k := by simp
      have h3 : (Finset.univ.biUnion (fun j : Fin (k - 1) =>
          ((QU j).support.toFinset.erase (a j)).erase (b j))).card ≤ (k - 1) * (D₀ - 1) := by
        calc (Finset.univ.biUnion (fun j : Fin (k - 1) =>
              ((QU j).support.toFinset.erase (a j)).erase (b j))).card
            ≤ ∑ j : Fin (k - 1), (((QU j).support.toFinset.erase (a j)).erase (b j)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _j : Fin (k - 1), (D₀ - 1) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have ha_mem : a j ∈ (QU j).support.toFinset :=
                List.mem_toFinset.mpr (QU j).start_mem_support
              have hb_mem : b j ∈ (QU j).support.toFinset.erase (a j) :=
                Finset.mem_erase.mpr ⟨(hab j j).symm, List.mem_toFinset.mpr (QU j).end_mem_support⟩
              have hcard_er :
                  (((QU j).support.toFinset.erase (a j)).erase (b j)).card =
                    (QU j).support.toFinset.card - 2 := by
                rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem]
                omega
              have hsupp_le : (QU j).support.toFinset.card ≤ D₀ + 1 := by
                calc (QU j).support.toFinset.card ≤ (QU j).support.length := List.toFinset_card_le _
                  _ = (QU j).length + 1 := Walk.length_support _
                  _ ≤ D₀ + 1 := Nat.add_le_add_right (hQU_len j) 1
              omega
          _ = (k - 1) * (D₀ - 1) := by simp
      have h4 : (k - 1) * (D₀ - 1) ≤ (2 * D₀) * D₀ :=
        Nat.mul_le_mul (by omega) (by omega)
      have hexp : (2 * D₀) * D₀ = 2 * D₀ ^ 2 := by ring
      unfold s0
      omega
    exact ⟨A, hAsub, hAcard_ge2, hAcard_le, habs'⟩

/-- Ambient-graph corollary of Lemma 2.6: the local absorber also lifts directly to `H'`. -/
theorem exists_local_absorber_external_ambient {V : Type*} [Fintype V] [DecidableEq V]
    {D₀ : ℕ} (hD₀ : 1 ≤ D₀)
    (H' : SimpleGraph V) (U : Finset V) (w x y : V)
    (hwU : w ∉ U) (hxU : x ∈ U) (hyU : y ∈ U) (hxy : x ≠ y)
    (hwx : H'.Adj w x) (hwy : H'.Adj w y)
    (hrob : IsRobust (H'.induce (U : Set V)) D₀ (s0 D₀))
    (hnb : ¬ IsBipartite (deleteVerts (H'.induce (U : Set V)) {⟨x, hxU⟩, ⟨y, hyU⟩})) :
    ∃ A : Finset V, A ⊆ U ∧ 2 ≤ A.card ∧ A.card ≤ s0 D₀ ∧ Absorber H' w A := by
  obtain ⟨A, hAsub, hA2, hAle, habs⟩ :=
    exists_local_absorber_external hD₀ H' U w x y hwU hxU hyU hxy hwx hwy hrob hnb
  exact ⟨A, hAsub, hA2, hAle,
    habs.of_induce (Finset.mem_insert_self w U) (hAsub.trans (Finset.subset_insert w U))⟩

end LocalAbsorberExternal

/-! ## 5. Section 2.3 Eq. (1) Scale Checks -/

section ScaleChecks

/-- For `n ≥ 5`, `12 < s_*'`. -/
theorem twelve_lt_sStarPrime {n : ℕ} (hn : 5 ≤ n) : 12 < sStarPrime n := by
  have hD : 1532 ≤ Dprime n := Dprime_ge_of_five_le hn
  unfold sStarPrime s0
  nlinarith

/-- For `n ≥ 5`, `s_*' < s_{**}`. -/
theorem sStarPrime_lt_sDoubleStar {n : ℕ} (hn : 5 ≤ n) : sStarPrime n < sDoubleStar n := by
  have hDp : 1532 ≤ Dprime n := Dprime_ge_of_five_le hn
  have hDa : 77 ≤ Daux n := Daux_ge_of_five_le hn
  unfold sStarPrime s0 sDoubleStar
  have hDa2 : 77 ^ 2 ≤ Daux n ^ 2 := Nat.pow_le_pow_left hDa 2
  have hDp_sq : 1532 ≤ Dprime n ^ 2 := by nlinarith
  nlinarith

/-- Section 2.3 eq. (1): for `n ≥ 5`, `s₀(D_lift) < s_{**}`. -/
theorem s0_Dlift_lt_sDoubleStar {n : ℕ} (hn : 5 ≤ n) : s0 (Dlift n) < sDoubleStar n := by
  have hDp : 1532 ≤ Dprime n := Dprime_ge_of_five_le hn
  have hDa : 77 ≤ Daux n := Daux_ge_of_five_le hn
  set a : ℕ := Daux n
  set b : ℕ := Dprime n
  set d : ℕ := Dlift n
  have hd_def : d = (a / 2 + 1) * (b + 2) := rfl
  have h2d : 2 * d ≤ (a + 2) * (b + 2) := by
    rw [hd_def, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right (b + 2) (by omega)
  have h8a : 8 * (a + 2) ≤ 9 * a := by omega
  have h8b : 8 * (b + 2) ≤ 9 * b := by omega
  have h128d : 128 * d ≤ 81 * (a * b) := by
    calc 128 * d = 64 * (2 * d) := by ring
      _ ≤ 64 * ((a + 2) * (b + 2)) := Nat.mul_le_mul_left 64 h2d
      _ = (8 * (a + 2)) * (8 * (b + 2)) := by ring
      _ ≤ (9 * a) * (9 * b) := Nat.mul_le_mul h8a h8b
      _ = 81 * (a * b) := by ring
  have hsq : (128 * d) ^ 2 ≤ (81 * (a * b)) ^ 2 := Nat.pow_le_pow_left h128d 2
  have hab_ge : 117964 ≤ a * b := by nlinarith
  have hlin : 16384 * (4 * d + 2) ≤ 2 * (a * b) ^ 2 := by
    have h1 : 16384 * (4 * d) = 512 * (128 * d) := by ring
    have h2 : 512 * (128 * d) ≤ 512 * (81 * (a * b)) := Nat.mul_le_mul_left 512 h128d
    have h3 : 512 * 81 * (a * b) + 32768 ≤ 2 * (a * b) ^ 2 := by nlinarith
    omega
  have hmul_s0 : 16384 * s0 d < 16384 * sDoubleStar n := by
    have hsq' : 16384 * d ^ 2 ≤ 6561 * (a * b) ^ 2 := by
      have hL : (128 * d) ^ 2 = 16384 * d ^ 2 := by ring
      have hR : (81 * (a * b)) ^ 2 = 6561 * (a * b) ^ 2 := by ring
      omega
    have hss : sDoubleStar n = (a * b) ^ 2 := by unfold sDoubleStar; ring
    have hs0' : 16384 * s0 d = 2 * (16384 * d ^ 2) + 16384 * (4 * d + 2) := by
      unfold s0; ring
    have hab_sq_pos : 0 < (a * b) ^ 2 := by nlinarith
    rw [hss, hs0']
    omega
  exact Nat.lt_of_mul_lt_mul_left hmul_s0

end ScaleChecks

/-! ## 6. Near-Bipartite Component Order Bound -/

section NearBipartiteSum

/-- Any family of `k`-near-bipartite components of `deleteVerts K Z` has total order at most
`k * |S_comps| + 2 * indepNum K`. -/
lemma card_nearBipartite_comps_le {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) (Z : Finset V) (k : ℕ)
    (S_comps : Finset (deleteVerts K Z).ConnectedComponent)
    (hnear : ∀ C ∈ S_comps, IsNearBipartite (K.induce (compVerts K Z C : Set V)) k) :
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
      ⟨fun x => x.1.1, fun _ _ hxy => Subtype.ext (Subtype.ext hxy)⟩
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
        calc D_C.card ≤ Fintype.card ↥(compVerts K Z C : Set V) := Finset.card_le_univ D_C
          _ = (compVerts K Z C).card := card_coe_finset_set _
      have hsub : Fintype.card {u : ↥(compVerts K Z C : Set V) // u ∉ D_C} + D_C.card =
          (compVerts K Z C).card := by
        rw [Fintype.card_subtype_compl, card_coe_finset_set, Fintype.card_coe,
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
    · exact compVerts_no_edges K Z hEq (hI_sub C₁ hC₁ hu₁) (hI_sub C₂ hC₂ hv₂)
  have hItot_le : I_tot.card ≤ indepNum K := card_le_indepNum hItot_indep
  have hI_disj : Set.PairwiseDisjoint (S_comps : Set _) I_of := by
    intro C₁ hC₁ C₂ hC₂ hne
    exact (compVerts_pairwise_disjoint K Z hne).mono (hI_sub C₁ hC₁) (hI_sub C₂ hC₂)
  have hItot_card : I_tot.card = ∑ C ∈ S_comps, (I_of C).card :=
    Finset.card_biUnion hI_disj
  have hV_disj : Set.PairwiseDisjoint (S_comps : Set _) (compVerts K Z) := by
    intro C₁ _ C₂ _ hne
    exact compVerts_pairwise_disjoint K Z hne
  calc (S_comps.biUnion (compVerts K Z)).card
      = ∑ C ∈ S_comps, (compVerts K Z C).card := Finset.card_biUnion hV_disj
    _ ≤ ∑ C ∈ S_comps, (k + 2 * (I_of C).card) := Finset.sum_le_sum hI_card
    _ = ∑ _C ∈ S_comps, k + 2 * ∑ C ∈ S_comps, (I_of C).card := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = k * S_comps.card + 2 * I_tot.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, hItot_card]
    _ ≤ k * S_comps.card + 2 * indepNum K := by omega

end NearBipartiteSum

/-! ## 7. Theorem 2.7: Independent Bad-Set Core Bound -/

section LiftedCoreBound

/-- Bipartite auxiliary graph on `I ⊕ J_nb` built from a chosen root assignment `owner` on `N_nb`. -/
private def auxBipartiteGraph {V Comp : Type*} [DecidableEq V]
    (I : Finset V) (J_nb : Finset Comp) (N_nb : Finset V)
    (compV : Comp → Finset V) (owner : V → V) :
    SimpleGraph ({w : V // w ∈ I} ⊕ {C : Comp // C ∈ J_nb}) where
  Adj x y :=
    match x, y with
    | Sum.inl w, Sum.inr C => ∃ v ∈ N_nb, v ∈ compV C.1 ∧ owner v = w.1
    | Sum.inr C, Sum.inl w => ∃ v ∈ N_nb, v ∈ compV C.1 ∧ owner v = w.1
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

/-- Lifting a walk in a bipartite `deleteVerts J_aux R_S` between two component vertices into a
walk in `deleteVerts L S_L` (Claim 1 of Theorem 2.7). -/
private lemma lift_bipartite_aux_walk
    {V Comp : Type*} [Fintype V] [DecidableEq V] [DecidableEq Comp]
    {H : SimpleGraph V} {I : Finset V} {J_nb : Finset Comp} {N_nb : Finset V}
    {compV : Comp → Finset V} {owner : V → V}
    {U_aux : Finset ({w : V // w ∈ I} ⊕ {C : Comp // C ∈ J_nb})}
    {Istar : Finset V} {Jstar : Finset Comp} {V_L : Finset V}
    {D' F : ℕ}
    (hIstar_mem : ∀ {w : {v : V // v ∈ I}}, Sum.inl w ∈ U_aux → w.1 ∈ Istar)
    (hJstar_mem : ∀ {C : {c : Comp // c ∈ J_nb}}, Sum.inr C ∈ U_aux → C.1 ∈ Jstar)
    (hVL_I : Istar ⊆ V_L)
    (hVL_J : ∀ C ∈ Jstar, compV C ⊆ V_L)
    (howner_adj : ∀ v ∈ N_nb, H.Adj (owner v) v)
    (hcomp_rob : ∀ C : Comp, IsRobust (H.induce (compV C : Set V)) D' F)
    {S_L : Finset {v : V // v ∈ V_L}} (hS_card : S_L.card ≤ F)
    {R_S : Finset {x : {w : V // w ∈ I} ⊕ {C : Comp // C ∈ J_nb} // x ∈ U_aux}}
    (hR_root : ∀ (w : {v : V // v ∈ I}) (hw : Sum.inl w ∈ U_aux),
      (⟨Sum.inl w, hw⟩ : {x // x ∈ U_aux}) ∉ R_S →
      ∀ (hmem : w.1 ∈ V_L), (⟨w.1, hmem⟩ : {v : V // v ∈ V_L}) ∉ S_L)
    (hR_portal : ∀ (w : {v : V // v ∈ I}) (hw : Sum.inl w ∈ U_aux) (C : {c : Comp // c ∈ J_nb}),
      (⟨Sum.inl w, hw⟩ : {x // x ∈ U_aux}) ∉ R_S →
      ∀ v ∈ N_nb, v ∈ compV C.1 → owner v = w.1 →
      ∀ (hmem : v ∈ V_L), (⟨v, hmem⟩ : {v : V // v ∈ V_L}) ∉ S_L) :
    ∀ {x y : {z : {x : {w : V // w ∈ I} ⊕ {C : Comp // C ∈ J_nb} // x ∈ U_aux} // z ∉ R_S}}
      (W : (deleteVerts ((auxBipartiteGraph I J_nb N_nb compV owner).induce (U_aux : Set _)) R_S).Walk x y)
      (C_s C_t : {c : Comp // c ∈ J_nb}),
      x.1.1 = Sum.inr C_s → y.1.1 = Sum.inr C_t →
      ∀ (u_s u_t : {z : {v : V // v ∈ V_L} // z ∉ S_L}),
        u_s.1.1 ∈ compV C_s.1 → u_t.1.1 ∈ compV C_t.1 →
        W.length % 2 = 0 ∧
        ∃ q : (deleteVerts (H.induce (V_L : Set V)) S_L).Walk u_s u_t,
          q.length ≤ (W.length / 2 + 1) * D' + W.length := by
  let G_aux := auxBipartiteGraph I J_nb N_nb compV owner
  let J_aux := G_aux.induce (U_aux : Set _)
  let H_aux := deleteVerts J_aux R_S
  let L := H.induce (V_L : Set V)
  let L_del := deleteVerts L S_L
  -- Helper: connect two vertices inside `compV C` avoiding `S_L` in `≤ D'` steps
  have hconn_comp : ∀ (C : {c : Comp // c ∈ J_nb}) (_hCU : Sum.inr C ∈ U_aux)
      (a b : {z : {v : V // v ∈ V_L} // z ∉ S_L}),
      a.1.1 ∈ compV C.1 → b.1.1 ∈ compV C.1 →
      ∃ q : L_del.Walk a b, q.length ≤ D' := by
    intro C hCU a b haC hbC
    let S_C : Finset {v : V // v ∈ compV C.1} := (S_L.image Subtype.val).subtype (· ∈ compV C.1)
    have hSC_card : S_C.card ≤ F := by
      calc S_C.card ≤ (S_L.image Subtype.val).card := card_finsetSubtype_le _ _
        _ ≤ S_L.card := Finset.card_image_le
        _ ≤ F := hS_card
    have ha_not : (⟨a.1.1, haC⟩ : {v : V // v ∈ compV C.1}) ∉ S_C := by
      intro hmem
      rcases Finset.mem_image.mp (Finset.mem_subtype.mp hmem) with ⟨z, hzS, hzEq⟩
      exact a.2 (Subtype.ext hzEq ▸ hzS)
    have hb_not : (⟨b.1.1, hbC⟩ : {v : V // v ∈ compV C.1}) ∉ S_C := by
      intro hmem
      rcases Finset.mem_image.mp (Finset.mem_subtype.mp hmem) with ⟨z, hzS, hzEq⟩
      exact b.2 (Subtype.ext hzEq ▸ hzS)
    obtain ⟨p, _, hplen⟩ := hcomp_rob C.1 S_C hSC_card ⟨⟨a.1.1, haC⟩, ha_not⟩ ⟨⟨b.1.1, hbC⟩, hb_not⟩
    have hsub_C : compV C.1 ⊆ V_L := hVL_J C.1 (hJstar_mem hCU)
    let f : deleteVerts (H.induce (compV C.1 : Set V)) S_C →g L_del :=
      { toFun := fun z => ⟨⟨z.1.1, hsub_C z.1.2⟩, fun hzS =>
          z.2 (Finset.mem_subtype.mpr (Finset.mem_image.mpr ⟨⟨z.1.1, hsub_C z.1.2⟩, hzS, rfl⟩))⟩
        map_rel' := fun hadj => hadj }
    have hfa : f ⟨⟨a.1.1, haC⟩, ha_not⟩ = a := Subtype.ext (Subtype.ext rfl)
    have hfb : f ⟨⟨b.1.1, hbC⟩, hb_not⟩ = b := Subtype.ext (Subtype.ext rfl)
    refine ⟨(p.map f).copy hfa hfb, ?_⟩
    rw [Walk.length_copy, Walk.length_map]
    exact hplen
  -- Main proof by strong induction on `W.length`
  intro x y W
  generalize hlen : W.length = n
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    intro C_s C_t hxs hyt u_s u_t hus hut
    cases W with
    | nil =>
      subst hlen
      have hCeq : C_s = C_t := Sum.inr.inj (hxs.symm.trans hyt)
      subst hCeq
      have hCU : Sum.inr C_s ∈ U_aux := hxs ▸ x.1.2
      obtain ⟨q, hqlen⟩ := hconn_comp C_s hCU u_s u_t hus hut
      refine ⟨by simp, q, ?_⟩
      simp only [Walk.length_nil, Nat.zero_div, zero_add, one_mul, add_zero]
      exact hqlen
    | @cons _ mid _ hadj₁ W' =>
      cases hmid : mid.1.1 with
      | inr C_mid =>
        exfalso
        have hbad : G_aux.Adj x.1.1 mid.1.1 := hadj₁
        rw [hxs, hmid] at hbad
        exact hbad
      | inl w =>
        cases W' with
        | nil =>
          exfalso
          have hEq : (Sum.inl w : {v : V // v ∈ I} ⊕ {c : Comp // c ∈ J_nb}) = Sum.inr C_t :=
            hmid.symm.trans hyt
          cases hEq
        | @cons _ nxt _ hadj₂ W'' =>
          cases hnxt : nxt.1.1 with
          | inl w' =>
            exfalso
            have hbad : G_aux.Adj mid.1.1 nxt.1.1 := hadj₂
            rw [hmid, hnxt] at hbad
            exact hbad
          | inr C_nxt =>
            have hlen_lt : W''.length < n := by
              simp only [Walk.length_cons] at hlen
              omega
            have hadj₁' : ∃ v ∈ N_nb, v ∈ compV C_s.1 ∧ owner v = w.1 := by
              have hbad : G_aux.Adj x.1.1 mid.1.1 := hadj₁
              rw [hxs, hmid] at hbad
              exact hbad
            have hadj₂' : ∃ v ∈ N_nb, v ∈ compV C_nxt.1 ∧ owner v = w.1 := by
              have hbad : G_aux.Adj mid.1.1 nxt.1.1 := hadj₂
              rw [hmid, hnxt] at hbad
              exact hbad
            rcases hadj₁' with ⟨p₁, hp₁N, hp₁C, hp₁own⟩
            rcases hadj₂' with ⟨p₂, hp₂N, hp₂C, hp₂own⟩
            have hCsU : Sum.inr C_s ∈ U_aux := hxs ▸ x.1.2
            have hwU : Sum.inl w ∈ U_aux := hmid ▸ mid.1.2
            have hCnxtU : Sum.inr C_nxt ∈ U_aux := hnxt ▸ nxt.1.2
            have hw_not_RS : (⟨Sum.inl w, hwU⟩ : {z // z ∈ U_aux}) ∉ R_S := by
              have hsub : (⟨Sum.inl w, hwU⟩ : {z // z ∈ U_aux}) = mid.1 := Subtype.ext hmid.symm
              rw [hsub]
              exact mid.2
            have hw_VL : w.1 ∈ V_L := hVL_I (hIstar_mem hwU)
            have hp₁_VL : p₁ ∈ V_L := hVL_J C_s.1 (hJstar_mem hCsU) hp₁C
            have hp₂_VL : p₂ ∈ V_L := hVL_J C_nxt.1 (hJstar_mem hCnxtU) hp₂C
            let v_w : {z : {v : V // v ∈ V_L} // z ∉ S_L} :=
              ⟨⟨w.1, hw_VL⟩, hR_root w hwU hw_not_RS hw_VL⟩
            let v_p₁ : {z : {v : V // v ∈ V_L} // z ∉ S_L} :=
              ⟨⟨p₁, hp₁_VL⟩, hR_portal w hwU C_s hw_not_RS p₁ hp₁N hp₁C hp₁own hp₁_VL⟩
            let v_p₂ : {z : {v : V // v ∈ V_L} // z ∉ S_L} :=
              ⟨⟨p₂, hp₂_VL⟩, hR_portal w hwU C_nxt hw_not_RS p₂ hp₂N hp₂C hp₂own hp₂_VL⟩
            obtain ⟨q_in, hq_in_len⟩ := hconn_comp C_s hCsU u_s v_p₁ hus hp₁C
            obtain ⟨hW''_even, q_rest, hq_rest_len⟩ :=
              ih W''.length hlen_lt W'' rfl C_nxt C_t hnxt hyt v_p₂ u_t hp₂C hut
            have h_edge1 : L_del.Adj v_p₁ v_w := by
              change H.Adj p₁ w.1
              exact (hp₁own ▸ howner_adj p₁ hp₁N).symm
            have h_edge2 : L_del.Adj v_w v_p₂ := by
              change H.Adj w.1 p₂
              exact hp₂own ▸ howner_adj p₂ hp₂N
            let q : L_del.Walk u_s u_t := q_in.append (Walk.cons h_edge1 (Walk.cons h_edge2 q_rest))
            subst hlen
            refine ⟨?_, q, ?_⟩
            · simp only [Walk.length_cons]
              omega
            · have hqlen : q.length = q_in.length + 2 + q_rest.length := by
                simp only [q, Walk.length_append, Walk.length_cons]
                omega
              have hdiv : (Walk.cons hadj₁ (Walk.cons hadj₂ W'')).length / 2 = W''.length / 2 + 1 := by
                simp only [Walk.length_cons]
                omega
              have hWlen : (Walk.cons hadj₁ (Walk.cons hadj₂ W'')).length = W''.length + 2 := by
                simp only [Walk.length_cons]
              rw [hqlen, hdiv, hWlen]
              have hmul : (W''.length / 2 + 1 + 1) * D' = (W''.length / 2 + 1) * D' + D' :=
                Nat.succ_mul _ _
              omega

/-- **Theorem 2.7 (Independent bad-set core bound):**
For `n ≥ 5`, `f₀ ≥ 1`, a graph `H` on at most `n` vertices, an independent set `I`, and a disjoint
subset `U` satisfying `|N_H(I) ∩ U| > 50 (f₀ + 1) F (|I| + α(H)) + 4 F α(H)` where
`F := f₀ + s_{**} + 1`, there exists a nonempty `I* ⊆ I` such that for every `w ∈ I*` and every
`F_w ⊆ V(H) \ {w}` of size `≤ f₀`, `H[(U ∪ I*) \ F_w]` contains a simple absorber for `w` on a
support `A ⊆ (U ∪ I*) \ (F_w ∪ {w})` with `2 ≤ |A| ≤ s_{**}`. -/
theorem exists_lifted_core_absorber {V : Type*} [Fintype V] [DecidableEq V]
    (n f₀ : ℕ) (H : SimpleGraph V) (I U : Finset V)
    (hn : 5 ≤ n) (hf₀ : 1 ≤ f₀) (hcard : Fintype.card V ≤ n)
    -- `_hI` (independence of `I`) is retained for verbatim Theorem 2.7 parity.
    (_hI : IsIndepSet H I) (hdisj : Disjoint U I)
    (hN' : 50 * (f₀ + 1) * (f₀ + sDoubleStar n + 1) * (I.card + indepNum H) +
      4 * (f₀ + sDoubleStar n + 1) * indepNum H < (extNeighbors H I ∩ U).card) :
    ∃ Istar : Finset V, Istar ⊆ I ∧ Istar.Nonempty ∧
      ∀ w ∈ Istar, ∀ Fw : Finset V, w ∉ Fw → Fw.card ≤ f₀ →
        ∃ A : Finset V, A ⊆ (U ∪ Istar) \ insert w Fw ∧ 2 ≤ A.card ∧ A.card ≤ sDoubleStar n ∧
          ∀ (hw : w ∈ (U ∪ Istar) \ Fw),
            Absorber (H.induce (((U ∪ Istar) \ Fw : Finset V) : Set V)) ⟨w, hw⟩
              (A.subtype (· ∈ (U ∪ Istar) \ Fw)) := by
  classical
  have h12_lt : 12 < sStarPrime n := twelve_lt_sStarPrime hn
  have hss_lt : sStarPrime n < sDoubleStar n := sStarPrime_lt_sDoubleStar hn
  have hlift_lt : s0 (Dlift n) < sDoubleStar n := s0_Dlift_lt_sDoubleStar hn
  have hDp_ge : 1532 ≤ Dprime n := Dprime_ge_of_five_le hn
  set F : ℕ := f₀ + sDoubleStar n + 1
  set N' : Finset V := extNeighbors H I ∩ U
  have hN'_sub_U : N' ⊆ U := Finset.inter_subset_right
  have hN'_pos : 0 < N'.card := Nat.lt_of_le_of_lt (Nat.zero_le _) hN'
  have hN'_ne : N'.Nonempty := Finset.card_pos.mp hN'_pos
  have hU_pos : 1 ≤ U.card := by
    have := Finset.card_le_card hN'_sub_U
    omega
  -- Step 1: Weighted robust-diameter decomposition of `K = H[U]`
  let K := H.induce (U : Set V)
  let N'_U : Finset {v : V // v ∈ U} := N'.subtype (· ∈ U)
  have hN'_U_card : N'_U.card = N'.card := by
    refine Finset.card_bij (fun x _ => x.1) (fun _ hx => Finset.mem_subtype.mp hx)
      (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hN'_sub_U hv⟩, Finset.mem_subtype.mpr hv, rfl⟩)
  have hN'_U_ne : N'_U.Nonempty := Finset.card_pos.mp (by omega)
  have hcardK_pos : 1 ≤ Fintype.card {v : V // v ∈ U} := by rw [Fintype.card_coe]; exact hU_pos
  have hcardK_le : Fintype.card {v : V // v ∈ U} ≤ n := by
    rw [Fintype.card_coe]; exact le_trans (Finset.card_le_univ U) hcard
  obtain ⟨Z_U, _, hZ_rob, _, hZ_bound⟩ :=
    exists_weighted_robust_decomp n F K N'_U hn hcardK_pos hcardK_le hN'_U_ne (by omega : 1 ≤ F)
  let Comp := (deleteVerts K Z_U).ConnectedComponent
  let _ : Fintype Comp := Fintype.ofFinite _
  let embU : {v : V // v ∈ U} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let compV : Comp → Finset V := fun C => (compVerts K Z_U C).map embU
  let Z_V : Finset V := Z_U.map embU
  have hcompV_sub : ∀ C : Comp, compV C ⊆ U := by
    intro C v hv
    rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩
    exact u.2
  have hcompV_card : ∀ C : Comp, (compV C).card = (compVerts K Z_U C).card :=
    fun C => Finset.card_map _
  have hcompV_ne : ∀ C : Comp, (compV C).Nonempty := by
    intro C
    obtain ⟨u, hu⟩ := compVerts_nonempty K Z_U C
    exact ⟨u.1, Finset.mem_map_of_mem embU hu⟩
  have hcompV_disj : ∀ {C₁ C₂ : Comp}, C₁ ≠ C₂ → Disjoint (compV C₁) (compV C₂) := by
    intro C₁ C₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_map.mp hv₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_map.mp hv₂ with ⟨u₂, hu₂, hEq⟩
    have hsub : u₂ = u₁ := Subtype.ext hEq
    exact Finset.disjoint_left.mp (compVerts_pairwise_disjoint K Z_U hne) hu₁ (hsub ▸ hu₂)
  have hcompV_iso : ∀ C : Comp,
      K.induce (compVerts K Z_U C : Set {v : V // v ∈ U}) ≃g H.induce (compV C : Set V) :=
    fun C => induceCompMapIso H U (compVerts K Z_U C)
  have hcompV_rob : ∀ C : Comp, IsRobust (H.induce (compV C : Set V)) (Dprime n) F := by
    intro C
    exact ((hZ_rob C).of_iso (compVertsIso K Z_U C)).of_iso (hcompV_iso C)
  set M : ℕ := numComponents (deleteVerts K Z_U)
  have hM_card : M = Fintype.card Comp := numComponents_eq_fintype_card _
  have hM_le_alpha : M ≤ indepNum H :=
    le_trans (numComponents_deleteVerts_le_indepNum K Z_U) (indepNum_induce_le H (U : Set V))
  have hZ_inter_card : (Z_V ∩ N').card = (Z_U ∩ N'_U).card := by
    refine Finset.card_bij (fun v hv => ⟨v, hN'_sub_U (Finset.mem_inter.mp hv).2⟩) ?_ ?_ ?_
    · intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvZ, hvN⟩
      rcases Finset.mem_map.mp hvZ with ⟨u, huZ, rfl⟩
      exact Finset.mem_inter.mpr ⟨huZ, Finset.mem_subtype.mpr hvN⟩
    · intro _ _ _ _ hEq
      exact congrArg Subtype.val hEq
    · intro u hu
      rcases Finset.mem_inter.mp hu with ⟨huZ, huN⟩
      exact ⟨u.1, Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem embU huZ, Finset.mem_subtype.mp huN⟩,
        Subtype.ext rfl⟩
  have hZ_nat : 15 * (Z_V ∩ N').card ≤ 30 * F * M + N'.card := by
    have hR : ((Z_V ∩ N').card : ℝ) ≤ 2 * (F : ℝ) * (M : ℝ) + (1 / 15 : ℝ) * (N'.card : ℝ) := by
      rw [hZ_inter_card]
      have h1 := hZ_bound
      rw [hN'_U_card] at h1
      have hF_nn : (0 : ℝ) ≤ (F : ℝ) := Nat.cast_nonneg F
      linarith
    have h15 : (15 : ℝ) * ((Z_V ∩ N').card : ℝ) ≤ 30 * (F : ℝ) * (M : ℝ) + (N'.card : ℝ) := by
      linarith
    exact_mod_cast h15
  -- Step 2: Near-bipartite vs non-near-bipartite components
  let J_bip : Finset Comp :=
    Finset.univ.filter (fun C => IsNearBipartite (H.induce (compV C : Set V)) (f₀ + 3))
  let J_nb : Finset Comp :=
    Finset.univ.filter (fun C => ¬ IsNearBipartite (H.induce (compV C : Set V)) (f₀ + 3))
  have hJbip_card : (J_bip.biUnion compV).card ≤ (f₀ + 5) * indepNum H := by
    have hbi_eq : (J_bip.biUnion compV).card = (J_bip.biUnion (compVerts K Z_U)).card := by
      rw [Finset.card_biUnion (fun C₁ _ C₂ _ hne => hcompV_disj hne),
        Finset.card_biUnion (fun C₁ _ C₂ _ hne => compVerts_pairwise_disjoint K Z_U hne)]
      exact Finset.sum_congr rfl fun C _ => hcompV_card C
    rw [hbi_eq]
    have hnear : ∀ C ∈ J_bip, IsNearBipartite (K.induce (compVerts K Z_U C : Set _)) (f₀ + 3) := by
      intro C hC
      exact ((Finset.mem_filter.mp hC).2).of_iso (hcompV_iso C).symm
    have hle := card_nearBipartite_comps_le K Z_U (f₀ + 3) J_bip hnear
    have hJb_le : J_bip.card ≤ M := by rw [hM_card]; exact Finset.card_le_univ J_bip
    have hK_le : indepNum K ≤ indepNum H := indepNum_induce_le H (U : Set V)
    have hmul : (f₀ + 3) * J_bip.card ≤ (f₀ + 3) * indepNum H :=
      Nat.mul_le_mul_left _ (le_trans hJb_le hM_le_alpha)
    have hlin : (f₀ + 3) * indepNum H + 2 * indepNum H = (f₀ + 5) * indepNum H := by ring
    omega
  let N_nb : Finset V := N' ∩ J_nb.biUnion compV
  have hN'_cover : N' ⊆ (Z_V ∩ N') ∪ ((J_bip.biUnion compV) ∪ N_nb) := by
    intro v hvN
    have hvU : v ∈ U := hN'_sub_U hvN
    by_cases hvZ : (⟨v, hvU⟩ : {x : V // x ∈ U}) ∈ Z_U
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem embU hvZ, hvN⟩)
    · refine Finset.mem_union_right _ ?_
      let C : Comp := (deleteVerts K Z_U).connectedComponentMk ⟨⟨v, hvU⟩, hvZ⟩
      have hvC : v ∈ compV C := Finset.mem_map_of_mem embU (mem_compVerts.mpr ⟨hvZ, rfl⟩)
      by_cases hnear : IsNearBipartite (H.induce (compV C : Set V)) (f₀ + 3)
      · exact Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnear⟩, hvC⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hvN,
            Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnear⟩, hvC⟩⟩)
  have hNnb_gt : 20 * F * (f₀ + 1) * (I.card + indepNum H) < N_nb.card := by
    have hcov_card : N'.card ≤ (Z_V ∩ N').card + (J_bip.biUnion compV).card + N_nb.card := by
      have h1 := Finset.card_le_card hN'_cover
      have h2 := Finset.card_union_le (Z_V ∩ N') ((J_bip.biUnion compV) ∪ N_nb)
      have h3 := Finset.card_union_le (J_bip.biUnion compV) N_nb
      omega
    have hf5_le_F : f₀ + 5 ≤ F := by omega
    have hJbip_F : (J_bip.biUnion compV).card ≤ F * indepNum H :=
      le_trans hJbip_card (Nat.mul_le_mul_right _ hf5_le_F)
    have hFM_le : F * M ≤ F * indepNum H := Nat.mul_le_mul_left F hM_le_alpha
    have h14 : 14 * N'.card ≤ 45 * F * indepNum H + 15 * N_nb.card := by
      have h30 : 30 * F * M ≤ 30 * F * indepNum H := by
        calc 30 * F * M = 30 * (F * M) := by ring
          _ ≤ 30 * (F * indepNum H) := Nat.mul_le_mul_left 30 hFM_le
          _ = 30 * F * indepNum H := by ring
      have h45 : 30 * F * indepNum H + 15 * (F * indepNum H) = 45 * F * indepNum H := by ring
      omega
    have h15_lt : 15 * (20 * F * (f₀ + 1) * (I.card + indepNum H)) < 15 * N_nb.card := by
      have hL : 15 * (20 * F * (f₀ + 1) * (I.card + indepNum H)) =
          300 * ((f₀ + 1) * F * (I.card + indepNum H)) := by ring
      have hR : 14 * (50 * (f₀ + 1) * F * (I.card + indepNum H) + 4 * F * indepNum H) =
          700 * ((f₀ + 1) * F * (I.card + indepNum H)) + 56 * (F * indepNum H) := by ring
      have h45 : 45 * F * indepNum H = 45 * (F * indepNum H) := by ring
      have h14' : 14 * (50 * (f₀ + 1) * F * (I.card + indepNum H) + 4 * F * indepNum H) <
          14 * N'.card := Nat.mul_lt_mul_of_pos_left hN' (by omega)
      omega
    exact Nat.lt_of_mul_lt_mul_left h15_lt
  -- Step 3: Case split on whether some `w₀ ∈ I` has `≥ f₀ + 2` neighbors in a single `C ∈ J_nb`
  by_cases hCase1 : ∃ w₀ ∈ I, ∃ C ∈ J_nb, f₀ + 2 ≤ ((compV C).filter (H.Adj w₀)).card
  · -- Case 1: single root `Istar = {w₀}`
    rcases hCase1 with ⟨w₀, hw₀I, C, hCnb, hdeg⟩
    refine ⟨{w₀}, Finset.singleton_subset_iff.mpr hw₀I, Finset.singleton_nonempty w₀, ?_⟩
    intro w hw Fw hwFw hFw_card
    have hw_eq : w = w₀ := Finset.mem_singleton.mp hw
    subst w
    let U' : Finset V := compV C \ Fw
    have hw₀_not_C : w₀ ∉ compV C := fun h => Finset.disjoint_left.mp hdisj (hcompV_sub C h) hw₀I
    have hw₀_not_U' : w₀ ∉ U' := fun h => hw₀_not_C (Finset.mem_sdiff.mp h).1
    have hU'_rob : IsRobust (H.induce (U' : Set V)) (Dprime n) (s0 (Dprime n)) := by
      have hFwC : (Fw.subtype (· ∈ compV C)).card ≤ f₀ :=
        le_trans (card_finsetSubtype_le _ _) hFw_card
      have hFge : s0 (Dprime n) + f₀ ≤ F := by
        change sStarPrime n + f₀ ≤ f₀ + sDoubleStar n + 1
        omega
      exact (((hcompV_rob C).mono_f hFge).of_deleteVerts hFwC).of_iso (induceSdiffIso H (compV C) Fw)
    have hnbrs_card : 2 ≤ (U'.filter (H.Adj w₀)).card := by
      have hsub : (compV C).filter (H.Adj w₀) \ Fw ⊆ U'.filter (H.Adj w₀) := by
        intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvf, hvFw⟩
        rcases Finset.mem_filter.mp hvf with ⟨hvC, hadj⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvC, hvFw⟩, hadj⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.le_card_sdiff Fw ((compV C).filter (H.Adj w₀))
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (U'.filter (H.Adj w₀)).card)
    have hxU' : x ∈ U' := (Finset.mem_filter.mp hx).1
    have hwx : H.Adj w₀ x := (Finset.mem_filter.mp hx).2
    have hyU' : y ∈ U' := (Finset.mem_filter.mp hy).1
    have hwy : H.Adj w₀ y := (Finset.mem_filter.mp hy).2
    have hnb_U' : ¬ IsBipartite (deleteVerts (H.induce (U' : Set V)) {⟨x, hxU'⟩, ⟨y, hyU'⟩}) := by
      intro hbip
      apply (Finset.mem_filter.mp hCnb).2
      let D_del : Finset {v : V // v ∈ compV C} := (insert x (insert y Fw)).subtype (· ∈ compV C)
      have hD_card : D_del.card ≤ f₀ + 3 := by
        have h1 : D_del.card ≤ (insert x (insert y Fw)).card := card_finsetSubtype_le _ _
        have h2 := Finset.card_insert_le x (insert y Fw)
        have h3 := Finset.card_insert_le y Fw
        omega
      let f : deleteVerts (H.induce (compV C : Set V)) D_del →g
          deleteVerts (H.induce (U' : Set V)) {⟨x, hxU'⟩, ⟨y, hyU'⟩} :=
        { toFun := fun z =>
            have hz_not_del : z.1.1 ∉ insert x (insert y Fw) := fun hmem =>
              z.2 (Finset.mem_subtype.mpr hmem)
            have hz_U' : z.1.1 ∈ U' :=
              Finset.mem_sdiff.mpr ⟨z.1.2, fun hFw =>
                hz_not_del (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hFw))⟩
            ⟨⟨z.1.1, hz_U'⟩, by
              simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq]
              rintro (hEq | hEq)
              · exact hz_not_del (hEq ▸ Finset.mem_insert_self _ _)
              · exact hz_not_del (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
          map_rel' := fun hadj => hadj }
      exact ⟨D_del, hD_card, hbip.of_hom f⟩
    obtain ⟨A, hAsub, hA2, hAle, habs⟩ :=
      exists_local_absorber_external (by omega : 1 ≤ Dprime n) H U' w₀ x y
        hw₀_not_U' hxU' hyU' hxy hwx hwy hU'_rob hnb_U'
    have hA_target : A ⊆ (U ∪ {w₀}) \ insert w₀ Fw := by
      intro z hzA
      have hzU' := hAsub hzA
      rcases Finset.mem_sdiff.mp hzU' with ⟨hzC, hzFw⟩
      have hzw : z ≠ w₀ := fun h => hw₀_not_C (h ▸ hzC)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hcompV_sub C hzC),
        by simp [hzw, hzFw]⟩
    have hins_sub : insert w₀ U' ⊆ (U ∪ {w₀}) \ Fw := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzU'
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _), hwFw⟩
      · rcases Finset.mem_sdiff.mp hzU' with ⟨hzC, hzFw⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hcompV_sub C hzC), hzFw⟩
    refine ⟨A, hA_target, hA2, le_trans hAle (le_of_lt hss_lt), fun hw_mem => ?_⟩
    exact habs.induce_mono hins_sub (Finset.mem_insert_self w₀ U')
      (hAsub.trans (Finset.subset_insert w₀ U'))
  · -- Case 2: every `w ∈ I` has `≤ f₀ + 1` neighbors in every `C ∈ J_nb`
    push Not at hCase1
    -- For each `v ∈ N_nb`, fix one neighbor `owner v ∈ I`
    have hex_owner : ∀ v : V, v ∈ N_nb → ∃ w ∈ I, H.Adj w v := by
      intro v hv
      exact (mem_extNeighbors.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1).2
    let owner : V → V := fun v =>
      if hv : v ∈ N_nb then (hex_owner v hv).choose else v
    have howner_mem : ∀ v ∈ N_nb, owner v ∈ I := by
      intro v hv; simp only [owner, hv, ↓reduceDIte]; exact (hex_owner v hv).choose_spec.1
    have howner_adj : ∀ v ∈ N_nb, H.Adj (owner v) v := by
      intro v hv; simp only [owner, hv, ↓reduceDIte]; exact (hex_owner v hv).choose_spec.2
    -- Build the bipartite auxiliary graph `G_aux` on `I ⊕ J_nb`
    let Vaux := {w : V // w ∈ I} ⊕ {C : Comp // C ∈ J_nb}
    let G_aux : SimpleGraph Vaux := auxBipartiteGraph I J_nb N_nb compV owner
    have hVaux_card_eq : Fintype.card Vaux = I.card + J_nb.card := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have hJnb_le_U : J_nb.card ≤ U.card := by
      calc J_nb.card = ∑ _C ∈ J_nb, 1 := by simp
        _ ≤ ∑ C ∈ J_nb, (compV C).card :=
            Finset.sum_le_sum fun C _ => Finset.card_pos.mpr (hcompV_ne C)
        _ = (J_nb.biUnion compV).card :=
            (Finset.card_biUnion (fun C₁ _ C₂ _ hne => hcompV_disj hne)).symm
        _ ≤ U.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun C _ => hcompV_sub C)
    have hVaux_le_n : Fintype.card Vaux ≤ n := by
      rw [hVaux_card_eq]
      have hIU : I.card + U.card = (I ∪ U).card :=
        (Finset.card_union_of_disjoint hdisj.symm).symm
      have hIU_le : (I ∪ U).card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    have hVaux_le_alpha : Fintype.card Vaux ≤ I.card + indepNum H := by
      rw [hVaux_card_eq]
      have hJnb_le_M : J_nb.card ≤ M := by rw [hM_card]; exact Finset.card_le_univ J_nb
      omega
    -- Count edges of `G_aux` via pairs `(w, C)`
    let E_pairs : Finset ({w : V // w ∈ I} × {C : Comp // C ∈ J_nb}) :=
      Finset.univ.filter (fun p => G_aux.Adj (Sum.inl p.1) (Sum.inr p.2))
    have hEpairs_card : E_pairs.card = G_aux.edgeFinset.card := by
      refine Finset.card_bij (fun p _ => s(Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
      · intro p hp
        exact G_aux.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
      · intro p₁ _ p₂ _ hEq
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
        · cases h1
      · intro e he
        induction e using Sym2.ind with
        | _ x y =>
          have hadj : G_aux.Adj x y := G_aux.mem_edgeFinset.mp he
          cases x with
          | inl w =>
            cases y with
            | inl w' => exact hadj.elim
            | inr C =>
              exact ⟨(w, C), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
          | inr C =>
            cases y with
            | inl w =>
              refine ⟨(w, C), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
              exact Sym2.eq_swap
            | inr C' => exact hadj.elim
    have hNnb_le_edges : N_nb.card ≤ (f₀ + 1) * G_aux.edgeFinset.card := by
      rw [← hEpairs_card]
      have hcov_Nnb :
          N_nb ⊆ E_pairs.biUnion (fun p => (compV p.2.1).filter (H.Adj p.1.1)) := by
        intro v hv
        rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hv).2 with ⟨C, hCnb, hvC⟩
        let w : {x : V // x ∈ I} := ⟨owner v, howner_mem v hv⟩
        have hadj_aux : G_aux.Adj (Sum.inl w) (Sum.inr ⟨C, hCnb⟩) := ⟨v, hv, hvC, rfl⟩
        exact Finset.mem_biUnion.mpr
          ⟨(w, ⟨C, hCnb⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_aux⟩,
            Finset.mem_filter.mpr ⟨hvC, howner_adj v hv⟩⟩
      calc N_nb.card
          ≤ (E_pairs.biUnion (fun p => (compV p.2.1).filter (H.Adj p.1.1))).card :=
            Finset.card_le_card hcov_Nnb
        _ ≤ ∑ p ∈ E_pairs, ((compV p.2.1).filter (H.Adj p.1.1)).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ E_pairs, (f₀ + 1) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hlt := hCase1 p.1.1 p.1.2 p.2.1 p.2.2
            omega
        _ = (f₀ + 1) * E_pairs.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hedges : 20 * F * Fintype.card Vaux < G_aux.edgeFinset.card := by
      have h1 : (f₀ + 1) * (20 * F * Fintype.card Vaux) < (f₀ + 1) * G_aux.edgeFinset.card := by
        have hle : (f₀ + 1) * (20 * F * Fintype.card Vaux) ≤
            20 * F * (f₀ + 1) * (I.card + indepNum H) := by
          have hmul : (f₀ + 1) * (20 * F * Fintype.card Vaux) =
              20 * F * (f₀ + 1) * Fintype.card Vaux := by ring
          rw [hmul]
          exact Nat.mul_le_mul_left _ hVaux_le_alpha
        omega
      exact Nat.lt_of_mul_lt_mul_left h1
    -- Step 4: Apply Lemma 2.5 to `G_aux`
    obtain ⟨U_aux, hUaux_card, hUaux_deg, hUaux_rob⟩ :=
      exists_dense_robust_core_edgeFinset n F G_aux hn (by omega : 1 ≤ F) hVaux_le_n hedges
    let J_aux := G_aux.induce (U_aux : Set Vaux)
    let Istar : Finset V :=
      Finset.univ.filter (fun w : V => ∃ hw : w ∈ I, (Sum.inl ⟨w, hw⟩ : Vaux) ∈ U_aux)
    let Jstar : Finset Comp :=
      Finset.univ.filter (fun C : Comp => ∃ hC : C ∈ J_nb, (Sum.inr ⟨C, hC⟩ : Vaux) ∈ U_aux)
    have hIstar_sub : Istar ⊆ I := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨hwI, _⟩
      exact hwI
    have hJstar_sub : Jstar ⊆ J_nb := by
      intro C hC
      rcases (Finset.mem_filter.mp hC).2 with ⟨hCnb, _⟩
      exact hCnb
    have hIstar_mem : ∀ {w : {v : V // v ∈ I}}, (Sum.inl w : Vaux) ∈ U_aux → w.1 ∈ Istar :=
      fun {w} hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hw⟩
    have hJstar_mem : ∀ {C : {c : Comp // c ∈ J_nb}}, (Sum.inr C : Vaux) ∈ U_aux → C.1 ∈ Jstar :=
      fun {C} hC => Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.2, hC⟩
    have hIJstar_ne : Istar.Nonempty ∧ Jstar.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < U_aux.card)
      have hdeg0 : 0 < (J_aux.neighborFinset ⟨x₀, hx₀⟩).card :=
        Nat.lt_of_le_of_lt (Nat.zero_le F) (hUaux_deg ⟨x₀, hx₀⟩)
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hdeg0
      have hadj0 : G_aux.Adj x₀ y₀.1 := (J_aux.mem_neighborFinset _ _).mp hy₀
      cases hx : x₀ with
      | inl w =>
        cases hy : y₀.1 with
        | inl w' => rw [hx, hy] at hadj0; exact hadj0.elim
        | inr C => exact ⟨⟨w.1, hIstar_mem (hx ▸ hx₀)⟩, ⟨C.1, hJstar_mem (hy ▸ y₀.2)⟩⟩
      | inr C =>
        cases hy : y₀.1 with
        | inl w => exact ⟨⟨w.1, hIstar_mem (hy ▸ y₀.2)⟩, ⟨C.1, hJstar_mem (hx ▸ hx₀)⟩⟩
        | inr C' => rw [hx, hy] at hadj0; exact hadj0.elim
    -- Portal helper for each root `w` in `J_aux`: distinct neighbors give distinct portals in `V_L`
    let V_L : Finset V := Istar ∪ Jstar.biUnion compV
    have hVL_sub : V_L ⊆ U ∪ Istar := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvI | hvJ
      · exact Finset.mem_union_right _ hvI
      · rcases Finset.mem_biUnion.mp hvJ with ⟨C, _, hvC⟩
        exact Finset.mem_union_left _ (hcompV_sub C hvC)
    have hVL_I : Istar ⊆ V_L := Finset.subset_union_left
    have hVL_J : ∀ C ∈ Jstar, compV C ⊆ V_L := by
      intro C hC v hv
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hC, hv⟩)
    -- Portal set of a root `w` in `J_aux`
    have hroot_portals : ∀ (w : {v : V // v ∈ I}) (hw : (Sum.inl w : Vaux) ∈ U_aux),
        ∃ P_w : Finset V,
          F < P_w.card ∧
          (∀ v ∈ P_w, v ∈ Jstar.biUnion compV ∧ H.Adj w.1 v ∧
            ∃ (C : {c : Comp // c ∈ J_nb}), (Sum.inr C : Vaux) ∈ U_aux ∧ v ∈ compV C.1) := by
      intro w hw
      let nbrs : Finset {x : Vaux // x ∈ U_aux} := J_aux.neighborFinset ⟨Sum.inl w, hw⟩
      have hnbrs_card : F < nbrs.card := hUaux_deg ⟨Sum.inl w, hw⟩
      have hnbr_ex : ∀ y ∈ nbrs,
          ∃ (C : {c : Comp // c ∈ J_nb}), y.1 = Sum.inr C ∧
            ∃ v ∈ N_nb, v ∈ compV C.1 ∧ owner v = w.1 := by
        intro y hy
        have hadj : G_aux.Adj (Sum.inl w) y.1 := (J_aux.mem_neighborFinset _ _).mp hy
        cases hy1 : y.1 with
        | inl w' => rw [hy1] at hadj; exact hadj.elim
        | inr C => rw [hy1] at hadj; exact ⟨C, rfl, hadj⟩
      let pickPortal : {x : Vaux // x ∈ U_aux} → V := fun y =>
        if hy : y ∈ nbrs then (hnbr_ex y hy).choose_spec.2.choose else w.1
      have hpick_spec : ∀ y (hy : y ∈ nbrs),
          let C := (hnbr_ex y hy).choose
          y.1 = Sum.inr C ∧ pickPortal y ∈ N_nb ∧ pickPortal y ∈ compV C.1 ∧
            owner (pickPortal y) = w.1 := by
        intro y hy
        simp only [pickPortal, hy, ↓reduceDIte]
        exact ⟨(hnbr_ex y hy).choose_spec.1, (hnbr_ex y hy).choose_spec.2.choose_spec⟩
      have hpick_inj : Set.InjOn pickPortal (nbrs : Set {x : Vaux // x ∈ U_aux}) := by
        intro y₁ hy₁ y₂ hy₂ hEq
        have hs₁ := hpick_spec y₁ hy₁
        have hs₂ := hpick_spec y₂ hy₂
        have hCeq : (hnbr_ex y₁ hy₁).choose.1 = (hnbr_ex y₂ hy₂).choose.1 := by
          by_contra hne
          exact Finset.disjoint_left.mp (hcompV_disj hne) hs₁.2.2.1 (hEq ▸ hs₂.2.2.1)
        apply Subtype.ext
        rw [hs₁.1, hs₂.1]
        congr 1
        exact Subtype.ext hCeq
      refine ⟨nbrs.image pickPortal, ?_, ?_⟩
      · rw [Finset.card_image_of_injOn hpick_inj]; exact hnbrs_card
      · intro v hv
        rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
        have hs := hpick_spec y hy
        set C := (hnbr_ex y hy).choose
        have hCU : (Sum.inr C : Vaux) ∈ U_aux := hs.1 ▸ y.2
        have hCstar : C.1 ∈ Jstar := hJstar_mem hCU
        refine ⟨Finset.mem_biUnion.mpr ⟨C.1, hCstar, hs.2.2.1⟩, ?_, C, hCU, hs.2.2.1⟩
        exact hs.2.2.2 ▸ howner_adj (pickPortal y) hs.2.1
    -- Claim 1: Lifted union `L = H[V_L]` satisfies `IsRobust L (Dlift n) F`
    let L := H.induce (V_L : Set V)
    have hL_rob : IsRobust L (Dlift n) F := by
      intro S_L hS_card a b
      let S : Finset V := S_L.image Subtype.val
      have hS_le : S.card ≤ F := le_trans Finset.card_image_le hS_card
      -- Construct `R_S ⊆ U_aux` of size `≤ |S| ≤ F` containing only `Sum.inl` roots
      let badRoot : V → Option {x : Vaux // x ∈ U_aux} := fun z =>
        if h1 : ∃ hw : z ∈ I, (Sum.inl ⟨z, hw⟩ : Vaux) ∈ U_aux then
          some ⟨Sum.inl ⟨z, h1.choose⟩, h1.choose_spec⟩
        else if h2 : ∃ hw : owner z ∈ I, (Sum.inl ⟨owner z, hw⟩ : Vaux) ∈ U_aux then
          some ⟨Sum.inl ⟨owner z, h2.choose⟩, h2.choose_spec⟩
        else none
      let R_S : Finset {x : Vaux // x ∈ U_aux} := S.biUnion (fun z => (badRoot z).toFinset)
      have hRS_card : R_S.card ≤ F := by
        calc R_S.card ≤ ∑ z ∈ S, ((badRoot z).toFinset).card := Finset.card_biUnion_le
          _ ≤ ∑ _z ∈ S, 1 := Finset.sum_le_sum fun z _ => by cases badRoot z <;> simp
          _ = S.card := by simp
          _ ≤ F := hS_le
      have hRS_no_inr : ∀ (C : {c : Comp // c ∈ J_nb}) (hCU : (Sum.inr C : Vaux) ∈ U_aux),
          (⟨Sum.inr C, hCU⟩ : {x : Vaux // x ∈ U_aux}) ∉ R_S := by
        intro C hCU hmem
        rcases Finset.mem_biUnion.mp hmem with ⟨z, _, hz⟩
        dsimp only [badRoot] at hz
        split_ifs at hz <;> simp at hz
      have hR_root : ∀ (w : {v : V // v ∈ I}) (hw : (Sum.inl w : Vaux) ∈ U_aux),
          (⟨Sum.inl w, hw⟩ : {x : Vaux // x ∈ U_aux}) ∉ R_S →
          ∀ (hmem : w.1 ∈ V_L), (⟨w.1, hmem⟩ : {v : V // v ∈ V_L}) ∉ S_L := by
        intro w hw hwNot hmem hwSL
        apply hwNot
        refine Finset.mem_biUnion.mpr ⟨w.1, Finset.mem_image.mpr ⟨⟨w.1, hmem⟩, hwSL, rfl⟩, ?_⟩
        have h1 : ∃ hwI : w.1 ∈ I, (Sum.inl ⟨w.1, hwI⟩ : Vaux) ∈ U_aux := ⟨w.2, hw⟩
        simp only [badRoot, h1, ↓reduceDIte, Option.mem_toFinset, Option.mem_def]
      have hR_portal : ∀ (w : {v : V // v ∈ I}) (hw : (Sum.inl w : Vaux) ∈ U_aux)
          (C : {c : Comp // c ∈ J_nb}),
          (⟨Sum.inl w, hw⟩ : {x : Vaux // x ∈ U_aux}) ∉ R_S →
          ∀ v ∈ N_nb, v ∈ compV C.1 → owner v = w.1 →
          ∀ (hmem : v ∈ V_L), (⟨v, hmem⟩ : {v : V // v ∈ V_L}) ∉ S_L := by
        intro w hw C hwNot v _ hvC hvown hmem hvSL
        apply hwNot
        refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_image.mpr ⟨⟨v, hmem⟩, hvSL, rfl⟩, ?_⟩
        have hvNotI : v ∉ I := fun hvI => Finset.disjoint_left.mp hdisj (hcompV_sub C.1 hvC) hvI
        have h1 : ¬ ∃ hvI : v ∈ I, (Sum.inl ⟨v, hvI⟩ : Vaux) ∈ U_aux := fun h => hvNotI h.1
        have h2 : ∃ hwI : owner v ∈ I, (Sum.inl ⟨owner v, hwI⟩ : Vaux) ∈ U_aux :=
          ⟨hvown ▸ w.2, by simpa [hvown] using hw⟩
        simp only [badRoot, h1, h2, ↓reduceDIte, Option.mem_toFinset, Option.mem_def, Option.some.injEq]
        apply Subtype.ext
        dsimp only
        congr 1
        exact Subtype.ext hvown
      -- Associate each surviving vertex `x ∈ V_L \ S` to a component `C_x ∈ Jstar` within 1 step
      have hassoc : ∀ x : {z : {v : V // v ∈ V_L} // z ∉ S_L},
          ∃ (C : {c : Comp // c ∈ J_nb}) (_hCU : (Sum.inr C : Vaux) ∈ U_aux)
            (x' : {z : {v : V // v ∈ V_L} // z ∉ S_L})
            (p : (deleteVerts L S_L).Walk x x'),
            x'.1.1 ∈ compV C.1 ∧ p.length ≤ 1 := by
        intro x
        rcases Finset.mem_union.mp x.1.2 with hxIstar | hxJ
        · rcases (Finset.mem_filter.mp hxIstar).2 with ⟨hxI, hxU⟩
          obtain ⟨P_x, hPx_card, hPx_spec⟩ := hroot_portals ⟨x.1.1, hxI⟩ hxU
          have hdiff_pos : 0 < (P_x \ S).card := by
            have := Finset.le_card_sdiff S P_x
            omega
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hdiff_pos
          rcases Finset.mem_sdiff.mp hv with ⟨hvP, hvNotS⟩
          rcases hPx_spec v hvP with ⟨hvJ, hadj, C, hCU, hvC⟩
          have hvVL : v ∈ V_L := Finset.mem_union_right _ hvJ
          have hvNotSL : (⟨v, hvVL⟩ : {u : V // u ∈ V_L}) ∉ S_L := fun h =>
            hvNotS (Finset.mem_image.mpr ⟨⟨v, hvVL⟩, h, rfl⟩)
          let x' : {z : {u : V // u ∈ V_L} // z ∉ S_L} := ⟨⟨v, hvVL⟩, hvNotSL⟩
          have hadj' : (deleteVerts L S_L).Adj x x' := hadj
          exact ⟨C, hCU, x', Walk.cons hadj' Walk.nil, hvC, by simp⟩
        · rcases Finset.mem_biUnion.mp hxJ with ⟨C, hCstar, hxC⟩
          rcases (Finset.mem_filter.mp hCstar).2 with ⟨hCnb, hCU⟩
          exact ⟨⟨C, hCnb⟩, hCU, x, Walk.nil, hxC, by simp⟩
      obtain ⟨C_a, hCaU, a', p_a, ha'C, hpa_len⟩ := hassoc a
      obtain ⟨C_b, hCbU, b', p_b, hb'C, hpb_len⟩ := hassoc b
      obtain ⟨P_aux, _, hPaux_len⟩ :=
        hUaux_rob R_S hRS_card ⟨⟨Sum.inr C_a, hCaU⟩, hRS_no_inr C_a hCaU⟩
          ⟨⟨Sum.inr C_b, hCbU⟩, hRS_no_inr C_b hCbU⟩
      obtain ⟨hPaux_even, q_mid, hqmid_len⟩ :=
        lift_bipartite_aux_walk hIstar_mem hJstar_mem hVL_I hVL_J howner_adj hcompV_rob
          hS_card hR_root hR_portal P_aux C_a C_b rfl rfl a' b' ha'C hb'C
      let W_full : (deleteVerts L S_L).Walk a b := p_a.append (q_mid.append p_b.reverse)
      have hW_len : W_full.length ≤ Dlift n := by
        have hlen_eq : W_full.length = p_a.length + q_mid.length + p_b.length := by
          simp only [W_full, Walk.length_append, Walk.length_reverse]
          omega
        set q := P_aux.length / 2
        have hPdiv : q ≤ Daux n / 2 := Nat.div_le_div_right hPaux_len
        have hP2 : P_aux.length = 2 * q := by omega
        have hcomb : (q + 1) * Dprime n + P_aux.length + 2 = (q + 1) * (Dprime n + 2) := by
          rw [hP2]; ring
        have hmono : (q + 1) * (Dprime n + 2) ≤ Dlift n := by
          unfold Dlift
          exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hPdiv 1)
        omega
      exact ⟨W_full.bypass, W_full.bypass_isPath, le_trans W_full.length_bypass_le_length hW_len⟩
    -- Step 5: Apply Lemma 2.6 with `D₀ := Dlift n` to every `w ∈ Istar`
    refine ⟨Istar, hIstar_sub, hIJstar_ne.1, ?_⟩
    intro w hwIstar Fw hwFw hFw_card
    rcases (Finset.mem_filter.mp hwIstar).2 with ⟨hwI, hwU⟩
    let U_L' : Finset V := V_L \ insert w Fw
    have hw_not_UL' : w ∉ U_L' := by simp [U_L']
    have hUL'_rob : IsRobust (H.induce (U_L' : Set V)) (Dlift n) (s0 (Dlift n)) := by
      have hdel_card : ((insert w Fw).subtype (· ∈ V_L)).card ≤ f₀ + 1 := by
        have h1 := card_finsetSubtype_le (insert w Fw) (· ∈ V_L)
        have h2 := Finset.card_insert_le w Fw
        omega
      have hFge : s0 (Dlift n) + (f₀ + 1) ≤ F := by omega
      exact ((hL_rob.mono_f hFge).of_deleteVerts hdel_card).of_iso
        (induceSdiffIso H V_L (insert w Fw))
    obtain ⟨P_w, hPw_card, hPw_spec⟩ := hroot_portals ⟨w, hwI⟩ hwU
    have hPw_sdiff : 2 ≤ (P_w \ Fw).card := by
      have := Finset.le_card_sdiff Fw P_w
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (P_w \ Fw).card)
    rcases Finset.mem_sdiff.mp hx with ⟨hxP, hxFw⟩
    rcases Finset.mem_sdiff.mp hy with ⟨hyP, hyFw⟩
    rcases hPw_spec x hxP with ⟨hxJ, hwx, _, _, _⟩
    rcases hPw_spec y hyP with ⟨hyJ, hwy, _, _, _⟩
    have hxUL' : x ∈ U_L' := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hxJ, ?_⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨hwx.ne.symm, hxFw⟩
    have hyUL' : y ∈ U_L' := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hyJ, ?_⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨hwy.ne.symm, hyFw⟩
    have hnb_UL' : ¬ IsBipartite (deleteVerts (H.induce (U_L' : Set V)) {⟨x, hxUL'⟩, ⟨y, hyUL'⟩}) := by
      intro hbip
      obtain ⟨C₀, hC₀star⟩ := hIJstar_ne.2
      have hC₀nb : C₀ ∈ J_nb := hJstar_sub hC₀star
      apply (Finset.mem_filter.mp hC₀nb).2
      let D_del : Finset {v : V // v ∈ compV C₀} := (insert x (insert y Fw)).subtype (· ∈ compV C₀)
      have hD_card : D_del.card ≤ f₀ + 3 := by
        have h1 : D_del.card ≤ (insert x (insert y Fw)).card := card_finsetSubtype_le _ _
        have h2 := Finset.card_insert_le x (insert y Fw)
        have h3 := Finset.card_insert_le y Fw
        omega
      let f : deleteVerts (H.induce (compV C₀ : Set V)) D_del →g
          deleteVerts (H.induce (U_L' : Set V)) {⟨x, hxUL'⟩, ⟨y, hyUL'⟩} :=
        { toFun := fun z =>
            have hz_not_del : z.1.1 ∉ insert x (insert y Fw) := fun hmem =>
              z.2 (Finset.mem_subtype.mpr hmem)
            have hz_ne_w : z.1.1 ≠ w := fun hEq =>
              Finset.disjoint_left.mp hdisj (hcompV_sub C₀ z.1.2) (hEq ▸ hwI)
            have hz_UL' : z.1.1 ∈ U_L' := by
              refine Finset.mem_sdiff.mpr ⟨hVL_J C₀ hC₀star z.1.2, ?_⟩
              simp only [Finset.mem_insert, not_or]
              exact ⟨hz_ne_w, fun hFw =>
                hz_not_del (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hFw))⟩
            ⟨⟨z.1.1, hz_UL'⟩, by
              simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq]
              rintro (hEq | hEq)
              · exact hz_not_del (hEq ▸ Finset.mem_insert_self _ _)
              · exact hz_not_del (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
          map_rel' := fun hadj => hadj }
      exact ⟨D_del, hD_card, hbip.of_hom f⟩
    have hDlift_pos : 1 ≤ Dlift n := by
      unfold Dlift
      have : 1 ≤ Daux n / 2 + 1 := by omega
      have : 1 ≤ Dprime n + 2 := by omega
      nlinarith
    obtain ⟨A, hAsub, hA2, hAle, habs⟩ :=
      exists_local_absorber_external hDlift_pos H U_L' w x y
        hw_not_UL' hxUL' hyUL' hxy hwx hwy hUL'_rob hnb_UL'
    have hA_target : A ⊆ (U ∪ Istar) \ insert w Fw := by
      intro z hzA
      rcases Finset.mem_sdiff.mp (hAsub hzA) with ⟨hzVL, hzNot⟩
      exact Finset.mem_sdiff.mpr ⟨hVL_sub hzVL, hzNot⟩
    have hins_sub : insert w U_L' ⊆ (U ∪ Istar) \ Fw := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzUL'
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hwIstar, hwFw⟩
      · rcases Finset.mem_sdiff.mp hzUL' with ⟨hzVL, hzNot⟩
        exact Finset.mem_sdiff.mpr ⟨hVL_sub hzVL, fun hFw =>
          hzNot (Finset.mem_insert_of_mem hFw)⟩
    refine ⟨A, hA_target, hA2, le_trans hAle (le_of_lt hlift_lt), fun hw_mem => ?_⟩
    exact habs.induce_mono hins_sub (Finset.mem_insert_self w U_L')
      (hAsub.trans (Finset.subset_insert w U_L'))

end LiftedCoreBound

/-! ## 8. Lemma 3.1: Static Bad-Vertex Bound -/

section StaticBadBound

/-- **Lemma 3.1 (Static bad-vertex bound):**
For `n ≥ 5`, `s_*' ≤ f₀`, a graph `G` on at most `n` vertices, and `S ⊆ V(G)` such that every
`w ∈ S` has a forbidden set `F_w ⊆ V(G) \ {w}` of size `≤ f₀` blocking all simple absorbers for
`w` of support size `≤ s_*'` in `G[S \ F_w]`, we have `|S| ≤ 6 f₀ α(G[S])`. -/
theorem card_le_six_mul_alpha_of_no_small_absorber {V : Type*} [Fintype V] [DecidableEq V]
    (n f₀ : ℕ) (G : SimpleGraph V) (S : Finset V)
    (hn : 5 ≤ n) (hf₀ : sStarPrime n ≤ f₀) (hcard : Fintype.card V ≤ n)
    (hno : ∀ w ∈ S, ∃ Fw : Finset V, w ∉ Fw ∧ Fw.card ≤ f₀ ∧
      ∀ A : Finset V, A ⊆ S \ insert w Fw → A.card ≤ sStarPrime n →
        ∀ hw : w ∈ S \ Fw,
          ¬ Absorber (G.induce ((S \ Fw : Finset V) : Set V)) ⟨w, hw⟩ (A.subtype (· ∈ S \ Fw))) :
    S.card ≤ 6 * f₀ * indepNum (G.induce (S : Set V)) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  have h12_lt : 12 < sStarPrime n := twelve_lt_sStarPrime hn
  have hDp_ge : 1532 ≤ Dprime n := Dprime_ge_of_five_le hn
  let H_S := G.induce (S : Set V)
  have hcardS_pos : 1 ≤ Fintype.card {v : V // v ∈ S} := by
    rw [Fintype.card_coe]; exact Finset.card_pos.mpr hSne
  have hcardS_le : Fintype.card {v : V // v ∈ S} ≤ n := by
    rw [Fintype.card_coe]; exact le_trans (Finset.card_le_univ S) hcard
  have huniv_ne : (Finset.univ : Finset {v : V // v ∈ S}).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  set f : ℕ := f₀ + sStarPrime n + 1
  obtain ⟨Z_S, _, hZ_rob, _, hZ_bound⟩ :=
    exists_weighted_robust_decomp n f H_S Finset.univ hn hcardS_pos hcardS_le huniv_ne (by omega : 1 ≤ f)
  let Comp := (deleteVerts H_S Z_S).ConnectedComponent
  let _ : Fintype Comp := Fintype.ofFinite _
  set M : ℕ := numComponents (deleteVerts H_S Z_S)
  have hM_card : M = Fintype.card Comp := numComponents_eq_fintype_card _
  have hM_le_alpha : M ≤ indepNum H_S := numComponents_deleteVerts_le_indepNum H_S Z_S
  have hZ_nat : 15 * Z_S.card ≤ 30 * f * M + S.card := by
    have h1 := hZ_bound
    have huniv_card : (Finset.univ : Finset {v : V // v ∈ S}).card = S.card := by
      rw [Finset.card_univ, Fintype.card_coe]
    rw [Finset.inter_univ, huniv_card] at h1
    have hf_nn : (0 : ℝ) ≤ (f : ℝ) := Nat.cast_nonneg f
    have h15 : (15 : ℝ) * (Z_S.card : ℝ) ≤ 30 * (f : ℝ) * (M : ℝ) + (S.card : ℝ) := by linarith
    exact_mod_cast h15
  -- Claim: every component of `H_S - Z_S` is `(f₀ + 3)`-near-bipartite
  have hall_near : ∀ C : Comp, IsNearBipartite (H_S.induce (compVerts H_S Z_S C : Set _)) (f₀ + 3) := by
    intro C
    by_contra hnotnear
    let embS : {v : V // v ∈ S} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let compV_C : Finset V := (compVerts H_S Z_S C).map embS
    let isoC : H_S.induce (compVerts H_S Z_S C : Set _) ≃g G.induce (compV_C : Set V) :=
      induceCompMapIso G S (compVerts H_S Z_S C)
    have hcompV_sub : compV_C ⊆ S := by
      intro v hv
      rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩
      exact u.2
    have hrob_C : IsRobust (G.induce (compV_C : Set V)) (Dprime n) f :=
      ((hZ_rob C).of_iso (compVertsIso H_S Z_S C)).of_iso isoC
    have hnotnear_C : ¬ IsNearBipartite (G.induce (compV_C : Set V)) (f₀ + 3) :=
      fun h => hnotnear (h.of_iso isoC.symm)
    -- Step (a): `|compV_C| ≥ f₀ + 6`
    have hC_ge : f₀ + 6 ≤ compV_C.card := by
      by_contra hlt
      push Not at hlt
      have hk_le : compV_C.card - 2 ≤ compV_C.card := Nat.sub_le _ _
      obtain ⟨D_sub, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hk_le
      let D_del : Finset {v : V // v ∈ compV_C} := D_sub.subtype (· ∈ compV_C)
      have hDdel_card : D_del.card = compV_C.card - 2 := by
        rw [← hDcard]
        refine Finset.card_bij (fun x _ => x.1) (fun _ hx => Finset.mem_subtype.mp hx)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun v hv => ⟨⟨v, hDsub hv⟩, Finset.mem_subtype.mpr hv, rfl⟩)
      have hrem_le2 : Fintype.card {x : {v : V // v ∈ compV_C} // x ∉ D_del} ≤ 2 := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, hDdel_card]
        omega
      exact hnotnear_C ⟨D_del, by omega, isBipartite_of_card_le_two _ hrem_le2⟩
    -- Pick any `w ∈ compV_C` and its forbidden set `Fw`
    obtain ⟨w, hwC⟩ := Finset.card_pos.mp (by omega : 0 < compV_C.card)
    obtain ⟨Fw, hwFw, hFw_card, hFw_no⟩ := hno w (hcompV_sub hwC)
    let U' : Finset V := compV_C \ insert w Fw
    have hw_not_U' : w ∉ U' := by simp [U']
    -- (i) `G[U']` is `(Dprime n, s0 (Dprime n))`-robust
    have hU'_rob : IsRobust (G.induce (U' : Set V)) (Dprime n) (s0 (Dprime n)) := by
      have hdel_card : ((insert w Fw).subtype (· ∈ compV_C)).card ≤ f₀ + 1 := by
        have h1 := card_finsetSubtype_le (insert w Fw) (· ∈ compV_C)
        have h2 := Finset.card_insert_le w Fw
        omega
      have hf_eq : s0 (Dprime n) + (f₀ + 1) ≤ f := by
        change sStarPrime n + (f₀ + 1) ≤ f₀ + sStarPrime n + 1
        omega
      exact ((hrob_C.mono_f hf_eq).of_deleteVerts hdel_card).of_iso
        (induceSdiffIso G compV_C (insert w Fw))
    -- (ii) `w` has at least `2` neighbors in `U'`
    have hnbrs_ge2 : 2 ≤ (U'.filter (G.Adj w)).card := by
      by_contra hlt
      push Not at hlt
      let F_deg : Finset {v : V // v ∈ compV_C} := (Fw ∪ U'.filter (G.Adj w)).subtype (· ∈ compV_C)
      have hFdeg_le : F_deg.card ≤ (Fw ∪ U'.filter (G.Adj w)).card := card_finsetSubtype_le _ _
      have hFdeg_card : F_deg.card ≤ f := by
        have h2 := Finset.card_union_le Fw (U'.filter (G.Adj w))
        omega
      have hw_not_Fdeg : (⟨w, hwC⟩ : {v : V // v ∈ compV_C}) ∉ F_deg := by
        intro hmem
        rcases Finset.mem_union.mp (Finset.mem_subtype.mp hmem) with h1 | h2
        · exact hwFw h1
        · exact G.loopless.irrefl w (Finset.mem_filter.mp h2).2
      have hrem_pos : 0 < (Finset.univ \ insert (⟨w, hwC⟩ : {v : V // v ∈ compV_C}) F_deg).card := by
        have h1 := Finset.le_card_sdiff (insert (⟨w, hwC⟩ : {v : V // v ∈ compV_C}) F_deg) Finset.univ
        have h2 := Finset.card_insert_le (⟨w, hwC⟩ : {v : V // v ∈ compV_C}) F_deg
        have h4 := Finset.card_union_le Fw (U'.filter (G.Adj w))
        rw [Finset.card_univ, Fintype.card_coe] at h1
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hrem_pos
      have hz_not : z ∉ insert (⟨w, hwC⟩ : {v : V // v ∈ compV_C}) F_deg :=
        (Finset.mem_sdiff.mp hz).2
      have hzw : (⟨w, hwC⟩ : {v : V // v ∈ compV_C}) ≠ z := fun h =>
        hz_not (h ▸ Finset.mem_insert_self _ _)
      have hz_not_Fdeg : z ∉ F_deg := fun h => hz_not (Finset.mem_insert_of_mem h)
      obtain ⟨p, _, _⟩ := hrob_C F_deg hFdeg_card ⟨⟨w, hwC⟩, hw_not_Fdeg⟩ ⟨z, hz_not_Fdeg⟩
      have hne_sub : (⟨⟨w, hwC⟩, hw_not_Fdeg⟩ : {x : {v : V // v ∈ compV_C} // x ∉ F_deg}) ≠
          ⟨z, hz_not_Fdeg⟩ := fun h => hzw (congrArg Subtype.val h)
      obtain ⟨u, hu_adj⟩ := p.reachable.nonempty_neighborSet_left hne_sub
      have hu_adjG : G.Adj w u.1.1 := hu_adj
      have hu_not_Fw : u.1.1 ∉ Fw := fun h =>
        u.2 (Finset.mem_subtype.mpr (Finset.mem_union_left _ h))
      have hu_U' : u.1.1 ∈ U' := by
        refine Finset.mem_sdiff.mpr ⟨u.1.2, ?_⟩
        simp only [Finset.mem_insert, not_or]
        exact ⟨hu_adjG.ne.symm, hu_not_Fw⟩
      exact u.2 (Finset.mem_subtype.mpr (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hu_U', hu_adjG⟩)))
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (U'.filter (G.Adj w)).card)
    have hxU' : x ∈ U' := (Finset.mem_filter.mp hx).1
    have hwx : G.Adj w x := (Finset.mem_filter.mp hx).2
    have hyU' : y ∈ U' := (Finset.mem_filter.mp hy).1
    have hwy : G.Adj w y := (Finset.mem_filter.mp hy).2
    -- (iii) `G[U'] - {x, y}` is nonbipartite
    have hnb_U' : ¬ IsBipartite (deleteVerts (G.induce (U' : Set V)) {⟨x, hxU'⟩, ⟨y, hyU'⟩}) := by
      intro hbip
      apply hnotnear_C
      let D_del : Finset {v : V // v ∈ compV_C} :=
        (insert w (insert x (insert y Fw))).subtype (· ∈ compV_C)
      have hD_card : D_del.card ≤ f₀ + 3 := by
        have h1 : D_del.card ≤ (insert w (insert x (insert y Fw))).card := card_finsetSubtype_le _ _
        have h2 := Finset.card_insert_le w (insert x (insert y Fw))
        have h3 := Finset.card_insert_le x (insert y Fw)
        have h4 := Finset.card_insert_le y Fw
        omega
      let g : deleteVerts (G.induce (compV_C : Set V)) D_del →g
          deleteVerts (G.induce (U' : Set V)) {⟨x, hxU'⟩, ⟨y, hyU'⟩} :=
        { toFun := fun z =>
            have hz_not_del : z.1.1 ∉ insert w (insert x (insert y Fw)) := fun hmem =>
              z.2 (Finset.mem_subtype.mpr hmem)
            have hz_U' : z.1.1 ∈ U' := by
              refine Finset.mem_sdiff.mpr ⟨z.1.2, ?_⟩
              simp only [Finset.mem_insert, not_or]
              exact ⟨fun h => hz_not_del (h ▸ Finset.mem_insert_self _ _),
                fun hFw => hz_not_del (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hFw)))⟩
            ⟨⟨z.1.1, hz_U'⟩, by
              simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq]
              rintro (hEq | hEq)
              · exact hz_not_del (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              · exact hz_not_del (hEq ▸ Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))⟩
          map_rel' := fun hadj => hadj }
      exact ⟨D_del, hD_card, hbip.of_hom g⟩
    -- Apply Lemma 2.6 and contradict `hFw_no`
    obtain ⟨A, hAsub, _, hAle, habs⟩ :=
      exists_local_absorber_external (by omega : 1 ≤ Dprime n) G U' w x y
        hw_not_U' hxU' hyU' hxy hwx hwy hU'_rob hnb_U'
    have hA_target : A ⊆ S \ insert w Fw := by
      intro z hzA
      rcases Finset.mem_sdiff.mp (hAsub hzA) with ⟨hzC, hzNot⟩
      exact Finset.mem_sdiff.mpr ⟨hcompV_sub hzC, hzNot⟩
    have hins_sub : insert w U' ⊆ S \ Fw := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzU'
      · exact Finset.mem_sdiff.mpr ⟨hcompV_sub hwC, hwFw⟩
      · rcases Finset.mem_sdiff.mp hzU' with ⟨hzC, hzNot⟩
        exact Finset.mem_sdiff.mpr ⟨hcompV_sub hzC, fun hFw =>
          hzNot (Finset.mem_insert_of_mem hFw)⟩
    have hw_mem : w ∈ S \ Fw := Finset.mem_sdiff.mpr ⟨hcompV_sub hwC, hwFw⟩
    exact hFw_no A hA_target hAle hw_mem
      (habs.induce_mono hins_sub (Finset.mem_insert_self w U')
        (hAsub.trans (Finset.subset_insert w U')))
  -- Final counting: every vertex of `S` lies in `Z_S` or in a `(f₀ + 3)`-near-bipartite component
  have hcomp_sum : (Finset.univ \ Z_S).card ≤ (f₀ + 5) * indepNum H_S := by
    rw [← biUnion_compVerts H_S Z_S]
    have hle := card_nearBipartite_comps_le H_S Z_S (f₀ + 3) Finset.univ (fun C _ => hall_near C)
    have hcard_univ : (Finset.univ : Finset Comp).card = M := by
      rw [Finset.card_univ, hM_card]
    rw [hcard_univ] at hle
    have hmul : (f₀ + 3) * M ≤ (f₀ + 3) * indepNum H_S := Nat.mul_le_mul_left _ hM_le_alpha
    have hlin : (f₀ + 3) * indepNum H_S + 2 * indepNum H_S = (f₀ + 5) * indepNum H_S := by ring
    omega
  have hS_split : S.card = (Finset.univ \ Z_S).card + Z_S.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Z_S)
    rw [Finset.card_univ, card_coe_finset_set] at h
    exact h.symm
  have hf_le : f ≤ 2 * f₀ + 1 := by omega
  have hfM : 30 * f * M ≤ (60 * f₀ + 30) * indepNum H_S := by
    calc 30 * f * M ≤ 30 * (2 * f₀ + 1) * M :=
          Nat.mul_le_mul_right M (Nat.mul_le_mul_left 30 hf_le)
      _ ≤ 30 * (2 * f₀ + 1) * indepNum H_S := Nat.mul_le_mul_left _ hM_le_alpha
      _ = (60 * f₀ + 30) * indepNum H_S := by ring
  have h14S : 14 * S.card ≤ (75 * f₀ + 105) * indepNum H_S := by
    have h1 : 15 * ((f₀ + 5) * indepNum H_S) = (15 * f₀ + 75) * indepNum H_S := by ring
    have h2 : (60 * f₀ + 30) * indepNum H_S + (15 * f₀ + 75) * indepNum H_S =
        (75 * f₀ + 105) * indepNum H_S := by ring
    omega
  have h75_le_84 : 75 * f₀ + 105 ≤ 84 * f₀ := by omega
  have h14_bound : 14 * S.card ≤ 14 * (6 * f₀ * indepNum H_S) := by
    calc 14 * S.card ≤ (75 * f₀ + 105) * indepNum H_S := h14S
      _ ≤ (84 * f₀) * indepNum H_S := Nat.mul_le_mul_right _ h75_le_84
      _ = 14 * (6 * f₀ * indepNum H_S) := by ring
  exact Nat.le_of_mul_le_mul_left h14_bound (by omega)

end StaticBadBound

end SubSqrtToughness
