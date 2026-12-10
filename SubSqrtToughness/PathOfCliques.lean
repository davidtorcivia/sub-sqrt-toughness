import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import SubSqrtToughness.Defs

/-!
# Exact-Toughness Path-of-Cliques Family (Proposition 1.4)

Formalization of the exact-toughness path-of-cliques family `pathOfCliquesGraph` establishing
Proposition 1.4 of the paper:

1. **Construction (`pathOfCliquesGraph`):**
   Given parameters `u`, `m`, `L` and bag sizes `bagSize : Fin m → ℕ`, build the graph on
   `Option ((i : Fin m) × Fin (bagSize i))` whose host consists of `m` clique bags joined
   completely between consecutive bags, together with a root `w = none` adjacent to slot `0` in
   bags `0, L, 2L, ..., (2u - 1)L`.
2. **Exact toughness and independence (`pathOfCliques_isTough`, `pathOfCliques_tough_sharp`,
   `pathOfCliques_indepNum_ge`):**
   For `u ≥ 1`, `L ≥ 1`, `m ≥ 1 + (2u - 1)L`, and `∀ i, 4u ≤ bagSize i`, the graph is `u`-tough,
   not `(u + ε)`-tough for any `ε > 0`, has minimum cut size `2u`, and satisfies
   `⌈m / 2⌉ ≤ α(G)` (so `2u < α(G)` whenever `4u < m`).
3. **Absorber lower bound (`pathOfCliques_absorber_card_ge`):**
   Every fixed-endpoint absorber `S` for `w = none` satisfies `L + 1 ≤ S.card`.
4. **Explicit `2L + 2` absorber (`pathOfCliques_exists_absorber_2L_plus_2`):**
   Constructs an explicit absorber `S` for `w = none` with `S.card = 2 * L + 2`.
5. **Hereditary Erdős–Hajnal exponent `1/4` (`pathOfCliques_erdos_hajnal`):**
   Every induced subgraph `H = G.induce U` satisfies `U.card ≤ (max (indepNum H) (cliqueNum H)) ^ 4`.
6. **Exact-order `n` instantiation (`proposition_1_4_exact_order`):**
   Instantiates the family on exactly `n` vertices for `u ≥ 2` and `n ≥ 32 * u^2`, yielding all
   quantitative assertions of Proposition 1.4 (with the lower bound stated for simple absorbers).
-/

namespace SubSqrtToughness

open SimpleGraph Finset

/-! ## 1. Construction and Basic Properties -/

section Construction

/-- Clique number `ω(G)`: the maximum cardinality of a clique in `G`. -/
noncomputable abbrev cliqueNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  G.cliqueNum

/-- Equality of host vertices `((i : Fin m) × Fin (bagSize i))` from equality of their bag and
slot indices. -/
lemma hostVert_eq_of_val_eq {m : ℕ} {bagSize : Fin m → ℕ}
    {x y : (i : Fin m) × Fin (bagSize i)}
    (h1 : x.1.val = y.1.val) (h2 : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨i₁, k₁⟩
  rcases y with ⟨i₂, k₂⟩
  have hi : i₁ = i₂ := Fin.ext h1
  subst hi
  have hk : k₁ = k₂ := Fin.ext h2
  subst hk
  rfl

/-- Predicate characterizing the `2 * u` host vertices adjacent to the root `none`: slot `0` in
bags `0, L, 2L, ..., (2u - 1)L`. -/
def isRootNbr (u L : ℕ) {m : ℕ} {bagSize : Fin m → ℕ}
    (x : (i : Fin m) × Fin (bagSize i)) : Prop :=
  x.2.val = 0 ∧ ∃ j : Fin (2 * u), x.1.val = j.val * L

/-- Adjacency relation for the path-of-cliques graph with attached root `none`. -/
def pathOfCliquesAdj (u L : ℕ) {m : ℕ} {bagSize : Fin m → ℕ} :
    Option ((i : Fin m) × Fin (bagSize i)) →
    Option ((i : Fin m) × Fin (bagSize i)) → Prop
  | none, none => False
  | none, some x => isRootNbr u L x
  | some x, none => isRootNbr u L x
  | some x, some y => x ≠ y ∧ x.1.val ≤ y.1.val + 1 ∧ y.1.val ≤ x.1.val + 1

/-- The exact-toughness path-of-cliques graph on `Option ((i : Fin m) × Fin (bagSize i))`:
- `none` is the root `w`, adjacent to slot `0` in bags `0, L, 2L, ..., (2u - 1)L`;
- `some x` and `some y` are adjacent iff they are distinct and their bag indices differ by at
  most `1`. -/
def pathOfCliquesGraph (u m L : ℕ) (bagSize : Fin m → ℕ) :
    SimpleGraph (Option ((i : Fin m) × Fin (bagSize i))) where
  Adj := pathOfCliquesAdj u L
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact h
    · exact h.1 rfl⟩

@[simp]
lemma pathOfCliquesGraph_adj_none_none (u m L : ℕ) (bagSize : Fin m → ℕ) :
    ¬ (pathOfCliquesGraph u m L bagSize).Adj none none :=
  id

@[simp]
lemma pathOfCliquesGraph_adj_none_some (u m L : ℕ) (bagSize : Fin m → ℕ)
    (x : (i : Fin m) × Fin (bagSize i)) :
    (pathOfCliquesGraph u m L bagSize).Adj none (some x) ↔ isRootNbr u L x :=
  Iff.rfl

@[simp]
lemma pathOfCliquesGraph_adj_some_none (u m L : ℕ) (bagSize : Fin m → ℕ)
    (x : (i : Fin m) × Fin (bagSize i)) :
    (pathOfCliquesGraph u m L bagSize).Adj (some x) none ↔ isRootNbr u L x :=
  Iff.rfl

@[simp]
lemma pathOfCliquesGraph_adj_some_some (u m L : ℕ) (bagSize : Fin m → ℕ)
    (x y : (i : Fin m) × Fin (bagSize i)) :
    (pathOfCliquesGraph u m L bagSize).Adj (some x) (some y) ↔
      x ≠ y ∧ x.1.val ≤ y.1.val + 1 ∧ y.1.val ≤ x.1.val + 1 :=
  Iff.rfl

/-- The `j`-th host neighbor `x_j` of the root `none`, located at slot `0` of bag `j * L`. -/
def rootNbrVertex {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hm : 1 + (2 * u - 1) * L ≤ m) (hbag : ∀ i, 4 * u ≤ bagSize i)
    (j : Fin (2 * u)) : (i : Fin m) × Fin (bagSize i) :=
  let idx : Fin m := ⟨j.val * L, by
    have hj : j.val ≤ 2 * u - 1 := by omega
    have hmul : j.val * L ≤ (2 * u - 1) * L := Nat.mul_le_mul_right L hj
    omega⟩
  ⟨idx, ⟨0, by have := hbag idx; omega⟩⟩

lemma rootNbrVertex_injective {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hL : 1 ≤ L) (hm : 1 + (2 * u - 1) * L ≤ m)
    (hbag : ∀ i, 4 * u ≤ bagSize i) :
    Function.Injective (rootNbrVertex hu hm hbag) := by
  intro j₁ j₂ hEq
  have h1 : (rootNbrVertex hu hm hbag j₁).1.val = (rootNbrVertex hu hm hbag j₂).1.val :=
    congrArg (fun x => x.1.val) hEq
  dsimp only [rootNbrVertex] at h1
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) h1)

/-- The `2 * u`-element neighborhood `X` of the root `none` in `pathOfCliquesGraph`. -/
def rootNbrSet {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hm : 1 + (2 * u - 1) * L ≤ m) (hbag : ∀ i, 4 * u ≤ bagSize i) :
    Finset (Option ((i : Fin m) × Fin (bagSize i))) :=
  Finset.univ.image (fun j : Fin (2 * u) => some (rootNbrVertex hu hm hbag j))

lemma rootNbrSet_card {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hL : 1 ≤ L) (hm : 1 + (2 * u - 1) * L ≤ m)
    (hbag : ∀ i, 4 * u ≤ bagSize i) :
    (rootNbrSet hu hm hbag).card = 2 * u := by
  dsimp only [rootNbrSet]
  rw [Finset.card_image_of_injective _ (fun j₁ j₂ h =>
    rootNbrVertex_injective hu hL hm hbag (Option.some.inj h)), Finset.card_univ, Fintype.card_fin]

lemma none_notMem_rootNbrSet {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hm : 1 + (2 * u - 1) * L ≤ m) (hbag : ∀ i, 4 * u ≤ bagSize i) :
    none ∉ rootNbrSet hu hm hbag := by
  simp [rootNbrSet]

lemma adj_none_iff_mem_rootNbrSet {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hm : 1 + (2 * u - 1) * L ≤ m) (hbag : ∀ i, 4 * u ≤ bagSize i)
    (v : Option ((i : Fin m) × Fin (bagSize i))) :
    (pathOfCliquesGraph u m L bagSize).Adj none v ↔ v ∈ rootNbrSet hu hm hbag := by
  cases v with
  | none =>
    simp [none_notMem_rootNbrSet]
  | some x =>
    simp only [pathOfCliquesGraph_adj_none_some, isRootNbr, rootNbrSet, Finset.mem_image,
      Finset.mem_univ, true_and, Option.some.injEq]
    constructor
    · rintro ⟨hx0, j, hxj⟩
      refine ⟨j, hostVert_eq_of_val_eq ?_ ?_⟩
      · exact hxj.symm
      · exact hx0.symm
    · rintro ⟨j, rfl⟩
      exact ⟨rfl, j, rfl⟩

lemma some_slot_ne_zero_notMem_rootNbrSet {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hm : 1 + (2 * u - 1) * L ≤ m) (hbag : ∀ i, 4 * u ≤ bagSize i)
    (i : Fin m) (k : Fin (bagSize i)) (hk : k.val ≠ 0) :
    some ⟨i, k⟩ ∉ rootNbrSet hu hm hbag := by
  intro hmem
  rw [← adj_none_iff_mem_rootNbrSet hu hm hbag] at hmem
  exact hk hmem.1

end Construction

/-! ## 2. Exact Toughness and Independence Number -/

section ToughnessAndIndep

/-- Any two surviving host vertices in bags connected by an interval of occupied bags lie in the
same connected component of `deleteVerts (pathOfCliquesGraph u m L bagSize) S`. -/
lemma pathOfCliques_reachable_of_interval {u m L : ℕ} {bagSize : Fin m → ℕ}
    (S : Finset (Option ((i : Fin m) × Fin (bagSize i))))
    {a b : Fin m} (hab : a.val ≤ b.val)
    (hinter : ∀ t : Fin m, a.val ≤ t.val → t.val ≤ b.val →
      ∃ k : Fin (bagSize t), some ⟨t, k⟩ ∉ S)
    {ka : Fin (bagSize a)} {kb : Fin (bagSize b)}
    (ha : some ⟨a, ka⟩ ∉ S) (hb : some ⟨b, kb⟩ ∉ S) :
    (deleteVerts (pathOfCliquesGraph u m L bagSize) S).Reachable
      ⟨some ⟨a, ka⟩, ha⟩ ⟨some ⟨b, kb⟩, hb⟩ := by
  suffices h : ∀ d : ℕ, ∀ (b : Fin m) (kb : Fin (bagSize b)) (hb : some ⟨b, kb⟩ ∉ S),
      b.val = a.val + d →
      (∀ t : Fin m, a.val ≤ t.val → t.val ≤ b.val →
        ∃ k : Fin (bagSize t), some ⟨t, k⟩ ∉ S) →
      (deleteVerts (pathOfCliquesGraph u m L bagSize) S).Reachable
        ⟨some ⟨a, ka⟩, ha⟩ ⟨some ⟨b, kb⟩, hb⟩ by
    exact h (b.val - a.val) b kb hb (by omega) hinter
  intro d
  induction d with
  | zero =>
    intro b kb hb hval _
    have hab_eq : a = b := Fin.ext (by omega)
    subst hab_eq
    by_cases hk : ka = kb
    · subst hk
      exact Reachable.refl _
    · apply Adj.reachable
      show (pathOfCliquesGraph u m L bagSize).Adj (some ⟨a, ka⟩) (some ⟨a, kb⟩)
      refine ⟨?_, Nat.le_succ _, Nat.le_succ _⟩
      intro heq
      have h2 : ka.val = kb.val := congrArg (fun x => x.2.val) heq
      exact hk (Fin.ext h2)
  | succ d ih =>
    intro b kb hb hval hinter'
    let b' : Fin m := ⟨a.val + d, by omega⟩
    have hb'_occ : ∃ k' : Fin (bagSize b'), some ⟨b', k'⟩ ∉ S :=
      hinter' b' (by dsimp [b']; omega) (by dsimp [b']; omega)
    rcases hb'_occ with ⟨kb', hkb'⟩
    have hreach1 := ih b' kb' hkb' rfl (fun t ht1 ht2 =>
      hinter' t ht1 (by dsimp [b'] at ht2; omega))
    have hadj : (deleteVerts (pathOfCliquesGraph u m L bagSize) S).Adj
        ⟨some ⟨b', kb'⟩, hkb'⟩ ⟨some ⟨b, kb⟩, hb⟩ := by
      show (pathOfCliquesGraph u m L bagSize).Adj (some ⟨b', kb'⟩) (some ⟨b, kb⟩)
      refine ⟨?_, by dsimp [b']; omega, by dsimp [b']; omega⟩
      intro heq
      have h1 : b'.val = b.val := congrArg (fun x => x.1.val) heq
      dsimp [b'] at h1
      omega
    exact hreach1.trans hadj.reachable

/-- In the path-of-cliques graph, deleting a vertex set `S` satisfies `u * c(G - S) ≤ |S|`
whenever `c(G - S) ≥ 2`. Thus `pathOfCliquesGraph` is `u`-tough. -/
theorem pathOfCliques_isTough {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hL : 1 ≤ L) (hm : 1 + (2 * u - 1) * L ≤ m)
    (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i) :
    IsTough (pathOfCliquesGraph u m L bagSize) (u : ℝ) := by
  classical
  let G := pathOfCliquesGraph u m L bagSize
  intro S h2
  suffices hnat : u * numComponents (deleteVerts G S) ≤ S.card by
    exact_mod_cast hnat
  -- Empty (completely deleted) bags.
  let E : Finset (Fin m) :=
    Finset.univ.filter (fun i : Fin m => ∀ k : Fin (bagSize i), some ⟨i, k⟩ ∈ S)
  have hnotE_iff : ∀ i : Fin m, i ∉ E ↔ ∃ k : Fin (bagSize i), some ⟨i, k⟩ ∉ S := by
    intro i
    simp [E]
  -- Host run starts: occupied bags at index `0` or immediately following an empty bag.
  let R : Finset (Fin m) :=
    Finset.univ.filter (fun i : Fin m =>
      i ∉ E ∧ (i.val = 0 ∨ ∃ h : 0 < i.val, (⟨i.val - 1, by omega⟩ : Fin m) ∈ E))
  -- Every occupied bag is preceded by a run start with all intermediate bags occupied.
  have hexists_run : ∀ i : Fin m, i ∉ E →
      ∃ r ∈ R, r.val ≤ i.val ∧ ∀ t : Fin m, r.val ≤ t.val → t.val ≤ i.val → t ∉ E := by
    suffices h : ∀ n : ℕ, ∀ (hn : n < m), (⟨n, hn⟩ : Fin m) ∉ E →
        ∃ r ∈ R, r.val ≤ n ∧ ∀ t : Fin m, r.val ≤ t.val → t.val ≤ n → t ∉ E by
      intro i hi
      exact h i.val i.isLt hi
    intro n
    induction n with
    | zero =>
      intro hn h0
      refine ⟨⟨0, hn⟩, ?_, le_rfl, ?_⟩
      · simp [R, h0]
      · intro t _ ht2
        have ht0 : t = ⟨0, hn⟩ := Fin.ext (by omega)
        exact ht0 ▸ h0
    | succ n ih =>
      intro hn hsucc
      by_cases hprev : (⟨n, by omega⟩ : Fin m) ∈ E
      · refine ⟨⟨n + 1, hn⟩, ?_, le_rfl, ?_⟩
        · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hsucc, Or.inr ⟨Nat.succ_pos n, ?_⟩⟩
          simpa using hprev
        · intro t ht1 ht2
          have ht_eq : t = ⟨n + 1, hn⟩ := Fin.ext (by dsimp at ht1 ⊢; omega)
          exact ht_eq ▸ hsucc
      · obtain ⟨r, hrR, hrle, hrun⟩ := ih (by omega) hprev
        refine ⟨r, hrR, by omega, ?_⟩
        intro t ht1 ht2
        by_cases htn : t.val ≤ n
        · exact hrun t ht1 htn
        · have ht_eq : t = ⟨n + 1, hn⟩ := Fin.ext (by dsimp; omega)
          exact ht_eq ▸ hsucc
  -- Every empty bag contributes at least `4 * u` disjoint vertices to `S`.
  have hE_cost : 4 * u * E.card ≤ S.card := by
    let bagVerts : Fin m → Finset (Option ((i : Fin m) × Fin (bagSize i))) :=
      fun i => Finset.univ.image (fun k : Fin (bagSize i) => some ⟨i, k⟩)
    have hsub : E.biUnion bagVerts ⊆ S := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨i, hiE, hvi⟩
      rcases Finset.mem_image.mp hvi with ⟨k, _, rfl⟩
      exact (Finset.mem_filter.mp hiE).2 k
    have hdisj : (E : Set (Fin m)).PairwiseDisjoint bagVerts := by
      intro i₁ _ i₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      rcases Finset.mem_image.mp hv₁ with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨k₂, _, hEq⟩
      have h1 : i₂ = i₁ := congrArg (fun x => x.1) (Option.some.inj hEq)
      exact hne h1.symm
    have hcard_bag : ∀ i : Fin m, (bagVerts i).card = bagSize i := by
      intro i
      dsimp only [bagVerts]
      rw [Finset.card_image_of_injective]
      · simp
      · intro k₁ k₂ hEq
        have h2 : k₁.val = k₂.val := congrArg (fun x => x.2.val) (Option.some.inj hEq)
        exact Fin.ext h2
    calc 4 * u * E.card
        = ∑ _i ∈ E, 4 * u := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ E, (bagVerts i).card :=
          Finset.sum_le_sum (fun i _ => by rw [hcard_bag]; exact hbag i)
      _ = (E.biUnion bagVerts).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  -- Case split on the number of host runs `R.card`.
  by_cases hR0 : R.card = 0
  · -- No host runs means no surviving host vertices, leaving at most one vertex (`none`).
    exfalso
    have hnotpre : ¬ (deleteVerts G S).Preconnected :=
      (two_le_numComponents_iff_not_preconnected _).mp h2
    apply hnotpre
    intro x y
    have hRempty : R = ∅ := Finset.card_eq_zero.mp hR0
    have hnone_of : ∀ z : {v : Option ((i : Fin m) × Fin (bagSize i)) // v ∉ S}, z.1 = none := by
      intro z
      cases hz : z.1 with
      | none => rfl
      | some w =>
        have hw : w.1 ∉ E := (hnotE_iff w.1).mpr ⟨w.2, hz ▸ z.2⟩
        obtain ⟨r, hrR, _⟩ := hexists_run w.1 hw
        rw [hRempty] at hrR
        exact (Finset.notMem_empty r hrR).elim
    have hxy : x = y := Subtype.ext ((hnone_of x).trans (hnone_of y).symm)
    subst hxy
    exact Reachable.refl _
  · by_cases hR1 : R.card = 1
    · -- Exactly one host run: all surviving host vertices lie in one connected component.
      obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hR1
      have hrR : r ∈ R := hr_eq ▸ Finset.mem_singleton_self r
      have hr_occ : ∃ kr : Fin (bagSize r), some ⟨r, kr⟩ ∉ S :=
        (hnotE_iff r).mp (Finset.mem_filter.mp hrR).2.1
      rcases hr_occ with ⟨kr, hkr⟩
      let vr : {v : Option ((i : Fin m) × Fin (bagSize i)) // v ∉ S} := ⟨some ⟨r, kr⟩, hkr⟩
      have hhost_reach : ∀ (x : (i : Fin m) × Fin (bagSize i)) (hx : some x ∉ S),
          (deleteVerts G S).Reachable vr ⟨some x, hx⟩ := by
        intro x hx
        have hxE : x.1 ∉ E := (hnotE_iff x.1).mpr ⟨x.2, hx⟩
        obtain ⟨r', hr'R, hr'le, hrun⟩ := hexists_run x.1 hxE
        have hr'eq : r' = r := Finset.mem_singleton.mp (hr_eq ▸ hr'R)
        subst hr'eq
        exact pathOfCliques_reachable_of_interval S hr'le
          (fun t ht1 ht2 => (hnotE_iff t).mp (hrun t ht1 ht2)) hkr hx
      have hnone_notS : none ∉ S := by
        intro hnoneS
        have hpre : (deleteVerts G S).Preconnected := by
          intro x y
          have hrx : (deleteVerts G S).Reachable vr x := by
            rcases x with ⟨v, hv⟩
            cases v with
            | none => exact (hv hnoneS).elim
            | some w => exact hhost_reach w hv
          have hry : (deleteVerts G S).Reachable vr y := by
            rcases y with ⟨v, hv⟩
            cases v with
            | none => exact (hv hnoneS).elim
            | some w => exact hhost_reach w hv
          exact hrx.symm.trans hry
        exact ((two_le_numComponents_iff_not_preconnected _).mp h2) hpre
      let w' : {v : Option ((i : Fin m) × Fin (bagSize i)) // v ∉ S} := ⟨none, hnone_notS⟩
      -- Every root neighbor must be deleted; otherwise `w'` connects to `vr`.
      have hXsub : rootNbrSet hu hm hbag ⊆ S := by
        intro z hz
        by_contra hzS
        have hadj : (deleteVerts G S).Adj w' ⟨z, hzS⟩ :=
          (adj_none_iff_mem_rootNbrSet hu hm hbag z).mpr hz
        have hwr : (deleteVerts G S).Reachable vr w' := by
          cases hz' : z with
          | none => exact (none_notMem_rootNbrSet hu hm hbag (hz' ▸ hz)).elim
          | some x =>
            have hrx : (deleteVerts G S).Reachable vr ⟨some x, hz' ▸ hzS⟩ :=
              hhost_reach x (hz' ▸ hzS)
            have hadj' : (deleteVerts G S).Adj ⟨some x, hz' ▸ hzS⟩ w' := by
              have hsym := hadj.symm
              simpa [hz'] using hsym
            exact hrx.trans hadj'.reachable
        have hpre : (deleteVerts G S).Preconnected := by
          intro a b
          have hra : (deleteVerts G S).Reachable vr a := by
            rcases a with ⟨v, hv⟩
            cases v with
            | none => exact hwr
            | some x => exact hhost_reach x hv
          have hrb : (deleteVerts G S).Reachable vr b := by
            rcases b with ⟨v, hv⟩
            cases v with
            | none => exact hwr
            | some x => exact hhost_reach x hv
          exact hra.symm.trans hrb
        exact ((two_le_numComponents_iff_not_preconnected _).mp h2) hpre
      have hScard : 2 * u ≤ S.card := by
        rw [← rootNbrSet_card hu hL hm hbag]
        exact Finset.card_le_card hXsub
      -- At most 2 components: `{w'}` and the single host run.
      let _ : Fintype (deleteVerts G S).ConnectedComponent := Fintype.ofFinite _
      let φ : Bool → (deleteVerts G S).ConnectedComponent :=
        fun b => if b then (deleteVerts G S).connectedComponentMk w'
                 else (deleteVerts G S).connectedComponentMk vr
      have hφ_surj : Function.Surjective φ := by
        intro c
        obtain ⟨v, rfl⟩ := c.exists_rep
        rcases v with ⟨x, hx⟩
        cases x with
        | none =>
          refine ⟨true, ?_⟩
          exact rfl
        | some w =>
          refine ⟨false, ?_⟩
          simp only [φ, Bool.false_eq_true, ↓reduceIte]
          exact ConnectedComponent.sound (hhost_reach w hx)
      have hc_le : numComponents (deleteVerts G S) ≤ 2 := by
        rw [numComponents_eq_fintype_card]
        calc Fintype.card (deleteVerts G S).ConnectedComponent
            ≤ Fintype.card Bool := Fintype.card_le_of_surjective φ hφ_surj
          _ = 2 := Fintype.card_bool
      nlinarith
    · -- At least two host runs: `R.card ≥ 2`.
      have hR2 : 2 ≤ R.card := by omega
      -- Every run start with index `> 0` has an empty predecessor bag in `E`.
      let Rpos : Finset (Fin m) := R.filter (fun r => 0 < r.val)
      have hm0 : 0 < m := by omega
      have hR_le_Rpos : R.card ≤ Rpos.card + 1 := by
        have hsub : R ⊆ insert (⟨0, hm0⟩ : Fin m) Rpos := by
          intro x hx
          by_cases h0 : 0 < x.val
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx, h0⟩)
          · have hx0 : x = ⟨0, hm0⟩ := Fin.ext (by dsimp; omega)
            rw [hx0]
            exact Finset.mem_insert_self _ _
        calc R.card ≤ (insert (⟨0, hm0⟩ : Fin m) Rpos).card := Finset.card_le_card hsub
          _ ≤ Rpos.card + 1 := Finset.card_insert_le _ _
      have hRpos_le_E : Rpos.card ≤ E.card := by
        let f : {r : Fin m // r ∈ Rpos} → {e : Fin m // e ∈ E} := fun r =>
          have hrR : r.1 ∈ R := (Finset.mem_filter.mp r.2).1
          have hrpos : 0 < r.1.val := (Finset.mem_filter.mp r.2).2
          have hmemE : (⟨r.1.val - 1, by omega⟩ : Fin m) ∈ E := by
            rcases (Finset.mem_filter.mp hrR).2.2 with h0 | ⟨_, hE⟩
            · omega
            · exact hE
          ⟨⟨r.1.val - 1, by omega⟩, hmemE⟩
        have hf_inj : Function.Injective f := by
          intro r₁ r₂ hEq
          have hval : r₁.1.val - 1 = r₂.1.val - 1 := congrArg (fun x => x.1.val) hEq
          have hp1 : 0 < r₁.1.val := (Finset.mem_filter.mp r₁.2).2
          have hp2 : 0 < r₂.1.val := (Finset.mem_filter.mp r₂.2).2
          exact Subtype.ext (Fin.ext (by omega))
        have hcard := Fintype.card_le_of_injective f hf_inj
        simpa using hcard
      -- Bound `numComponents (deleteVerts G S) ≤ R.card + 1`.
      have hrep_exists : ∀ r : {i : Fin m // i ∈ R},
          ∃ k : Fin (bagSize r.1), some ⟨r.1, k⟩ ∉ S := fun r =>
        (hnotE_iff r.1).mp (Finset.mem_filter.mp r.2).2.1
      let rep : {i : Fin m // i ∈ R} →
          {v : Option ((i : Fin m) × Fin (bagSize i)) // v ∉ S} :=
        fun r => ⟨some ⟨r.1, Classical.choose (hrep_exists r)⟩,
          Classical.choose_spec (hrep_exists r)⟩
      obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      let _ : Fintype (deleteVerts G S).ConnectedComponent := Fintype.ofFinite _
      let φ : Option {i : Fin m // i ∈ R} → (deleteVerts G S).ConnectedComponent
        | some r => (deleteVerts G S).connectedComponentMk (rep r)
        | none =>
          if h : none ∉ S then (deleteVerts G S).connectedComponentMk ⟨none, h⟩
          else (deleteVerts G S).connectedComponentMk (rep ⟨r₀, hr₀⟩)
      have hφ_surj : Function.Surjective φ := by
        intro c
        obtain ⟨v, rfl⟩ := c.exists_rep
        rcases v with ⟨x, hx⟩
        cases x with
        | none =>
          refine ⟨none, ?_⟩
          simp only [φ, dif_pos hx]
          rfl
        | some w =>
          have hwE : w.1 ∉ E := (hnotE_iff w.1).mpr ⟨w.2, hx⟩
          obtain ⟨r, hrR, hrle, hrun⟩ := hexists_run w.1 hwE
          refine ⟨some ⟨r, hrR⟩, ?_⟩
          dsimp only [φ]
          exact ConnectedComponent.sound (pathOfCliques_reachable_of_interval S hrle
            (fun t ht1 ht2 => (hnotE_iff t).mp (hrun t ht1 ht2))
            (Classical.choose_spec (hrep_exists ⟨r, hrR⟩)) hx)
      have hc_le : numComponents (deleteVerts G S) ≤ R.card + 1 := by
        rw [numComponents_eq_fintype_card]
        calc Fintype.card (deleteVerts G S).ConnectedComponent
            ≤ Fintype.card (Option {i : Fin m // i ∈ R}) := Fintype.card_le_of_surjective φ hφ_surj
          _ = R.card + 1 := by simp
      have hR_minus_le_E : R.card - 1 ≤ E.card := by omega
      have h4u : 4 * u * (R.card - 1) ≤ S.card :=
        le_trans (Nat.mul_le_mul_left (4 * u) hR_minus_le_E) hE_cost
      have hstep : u * (R.card + 1) ≤ 4 * u * (R.card - 1) := by
        have hlin : R.card + 1 ≤ 4 * (R.card - 1) := by omega
        calc u * (R.card + 1) ≤ u * (4 * (R.card - 1)) := Nat.mul_le_mul_left u hlin
          _ = 4 * u * (R.card - 1) := by ring
      exact le_trans (Nat.mul_le_mul_left u hc_le) (le_trans hstep h4u)

/-- Every vertex cut of `pathOfCliquesGraph` has size at least `2 * u` (giving `κ(G) ≥ 2u`). -/
lemma pathOfCliques_cut_card_ge {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hL : 1 ≤ L) (hm : 1 + (2 * u - 1) * L ≤ m)
    (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i)
    {S : Finset (Option ((i : Fin m) × Fin (bagSize i)))}
    (h2 : 2 ≤ numComponents (deleteVerts (pathOfCliquesGraph u m L bagSize) S)) :
    2 * u ≤ S.card := by
  have ht := pathOfCliques_isTough hu hL hm hbag S h2
  have hc2 : (2 : ℝ) ≤ (numComponents (deleteVerts (pathOfCliquesGraph u m L bagSize) S) : ℝ) := by
    exact_mod_cast h2
  have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
  have hR : ((2 * u : ℕ) : ℝ) ≤ (S.card : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast hR

/-- Deleting the `2 * u` root neighbors leaves exactly `2` connected components: `{none}` and the
connected host `K - X`. -/
lemma pathOfCliques_rootNbrSet_numComponents {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hm : 1 + (2 * u - 1) * L ≤ m) (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i) :
    numComponents (deleteVerts (pathOfCliquesGraph u m L bagSize) (rootNbrSet hu hm hbag)) = 2 := by
  classical
  let G := pathOfCliquesGraph u m L bagSize
  let X := rootNbrSet hu hm hbag
  have hm0 : 0 < m := by omega
  let i₀ : Fin m := ⟨0, hm0⟩
  have h1_lt : ∀ i : Fin m, 1 < bagSize i := fun i => by have := hbag i; omega
  have hsurv1 : ∀ i : Fin m, some ⟨i, ⟨1, h1_lt i⟩⟩ ∉ X := fun i =>
    some_slot_ne_zero_notMem_rootNbrSet hu hm hbag i ⟨1, h1_lt i⟩ Nat.one_ne_zero
  have hnone : none ∉ X := none_notMem_rootNbrSet hu hm hbag
  let w' : {v : Option ((i : Fin m) × Fin (bagSize i)) // v ∉ X} := ⟨none, hnone⟩
  let v₀ : {v : Option ((i : Fin m) × Fin (bagSize i)) // v ∉ X} :=
    ⟨some ⟨i₀, ⟨1, h1_lt i₀⟩⟩, hsurv1 i₀⟩
  have hhost_reach : ∀ (x : (i : Fin m) × Fin (bagSize i)) (hx : some x ∉ X),
      (deleteVerts G X).Reachable v₀ ⟨some x, hx⟩ := by
    intro x hx
    exact pathOfCliques_reachable_of_interval X (Nat.zero_le x.1.val)
      (fun t _ _ => ⟨⟨1, h1_lt t⟩, hsurv1 t⟩) (hsurv1 i₀) hx
  have hcomp_ne : (deleteVerts G X).connectedComponentMk w' ≠
      (deleteVerts G X).connectedComponentMk v₀ := by
    intro hEq
    have hreach : (deleteVerts G X).Reachable w' v₀ := ConnectedComponent.exact hEq
    have hne : w' ≠ v₀ := fun h => by
      have hval : (none : Option ((i : Fin m) × Fin (bagSize i))) = some ⟨i₀, ⟨1, h1_lt i₀⟩⟩ :=
        congrArg Subtype.val h
      cases hval
    obtain ⟨z, hz⟩ := hreach.nonempty_neighborSet_left hne
    have hzX : z.1 ∈ X := (adj_none_iff_mem_rootNbrSet hu hm hbag z.1).mp hz
    exact z.2 hzX
  let φ : Bool → (deleteVerts G X).ConnectedComponent :=
    fun b => if b then (deleteVerts G X).connectedComponentMk w'
             else (deleteVerts G X).connectedComponentMk v₀
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro a b hab
      cases a <;> cases b
      · rfl
      · exact (hcomp_ne hab.symm).elim
      · exact (hcomp_ne hab).elim
      · rfl
    · intro c
      obtain ⟨v, rfl⟩ := c.exists_rep
      rcases v with ⟨x, hx⟩
      cases x with
      | none => exact ⟨true, rfl⟩
      | some w =>
        refine ⟨false, ?_⟩
        exact ConnectedComponent.sound (hhost_reach w hx)
  let e : Bool ≃ (deleteVerts G X).ConnectedComponent := Equiv.ofBijective φ hφ_bij
  rw [numComponents, ← Nat.card_congr e]
  simp

/-- No toughness strictly greater than `u` holds for `pathOfCliquesGraph`. -/
theorem pathOfCliques_not_isTough_of_gt {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hL : 1 ≤ L) (hm : 1 + (2 * u - 1) * L ≤ m)
    (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i)
    {t : ℝ} (ht : (u : ℝ) < t) :
    ¬ IsTough (pathOfCliquesGraph u m L bagSize) t := by
  intro hT
  let X := rootNbrSet hu hm hbag
  have hc : numComponents (deleteVerts (pathOfCliquesGraph u m L bagSize) X) = 2 :=
    pathOfCliques_rootNbrSet_numComponents hu hm hbag
  have hle := hT X (by omega)
  rw [hc, rootNbrSet_card hu hL hm hbag] at hle
  push_cast at hle
  linarith

/-- Exact toughness sharpness: `pathOfCliquesGraph` is not `(u + ε)`-tough for any `ε > 0`. -/
theorem pathOfCliques_tough_sharp {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hL : 1 ≤ L) (hm : 1 + (2 * u - 1) * L ≤ m)
    (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i)
    {ε : ℝ} (hε : 0 < ε) :
    ¬ IsTough (pathOfCliquesGraph u m L bagSize) ((u : ℝ) + ε) :=
  pathOfCliques_not_isTough_of_gt hu hL hm hbag (by linarith)

/-- Selecting one vertex from every even-indexed bag `0, 2, 4, ...` yields an independent set of
size `⌈m / 2⌉ = (m + 1) / 2`. -/
theorem pathOfCliques_indepNum_ge_ceil {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hpos : ∀ i : Fin m, 0 < bagSize i) :
    (m + 1) / 2 ≤ indepNum (pathOfCliquesGraph u m L bagSize) := by
  let f : Fin ((m + 1) / 2) → Option ((i : Fin m) × Fin (bagSize i)) := fun k =>
    let idx : Fin m := ⟨2 * k.val, by omega⟩
    some ⟨idx, ⟨0, hpos idx⟩⟩
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hEq
    have h1 : 2 * k₁.val = 2 * k₂.val :=
      congrArg (fun x => x.1.val) (Option.some.inj hEq)
    exact Fin.ext (by omega)
  let I : Finset (Option ((i : Fin m) × Fin (bagSize i))) := Finset.univ.image f
  have hI : IsIndepSet (pathOfCliquesGraph u m L bagSize) I := by
    rw [isIndepSet_iff]
    intro x hx y hy hadj
    rcases Finset.mem_image.mp hx with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨k₂, _, rfl⟩
    dsimp only [f] at hadj
    rw [pathOfCliquesGraph_adj_some_some] at hadj
    have hne : k₁ ≠ k₂ := by
      intro hEq
      subst hEq
      exact hadj.1 rfl
    have hval_ne : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h)
    have h1 : 2 * k₁.val ≤ 2 * k₂.val + 1 := hadj.2.1
    have h2 : 2 * k₂.val ≤ 2 * k₁.val + 1 := hadj.2.2
    omega
  have hcard : I.card = (m + 1) / 2 := by
    dsimp only [I]
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  exact card_le_indepNum hI

/-- Independence number lower bound `m / 2 ≤ α(G)` for `pathOfCliquesGraph`. -/
theorem pathOfCliques_indepNum_ge {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i) :
    m / 2 ≤ indepNum (pathOfCliquesGraph u m L bagSize) := by
  have hpos : ∀ i : Fin m, 0 < bagSize i := fun i => by have := hbag i; omega
  have h := pathOfCliques_indepNum_ge_ceil (u := u) (L := L) hpos
  omega

/-- Whenever `4 * u < m`, we have `2 * u < α(G)`, violating the Chvátal–Erdős condition `κ ≥ α`. -/
theorem pathOfCliques_two_mul_lt_indepNum {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i) (hm : 4 * u < m) :
    2 * u < indepNum (pathOfCliquesGraph u m L bagSize) := by
  have hpos : ∀ i : Fin m, 0 < bagSize i := fun i => by have := hbag i; omega
  have h := pathOfCliques_indepNum_ge_ceil (u := u) (L := L) hpos
  omega

end ToughnessAndIndep

/-! ## 3. Absorber Lower Bound (`L + 1 ≤ S.card`) -/

section AbsorberLowerBound

/-- Every internal vertex `w` of a simple path `p : G.Walk a b` has two distinct neighbors in
`p.support`. -/
lemma Walk.exists_two_adj_of_mem_support_of_ne {V : Type*} {G : SimpleGraph V}
    {a b w : V} {p : G.Walk a b} (hp : p.IsPath)
    (hw : w ∈ p.support) (hwa : w ≠ a) (hwb : w ≠ b) :
    ∃ x y : V, x ∈ p.support ∧ y ∈ p.support ∧ x ≠ y ∧ G.Adj w x ∧ G.Adj w y := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact (hwa hw).elim
  | @cons u v c huv q ih =>
    have hnodup := List.nodup_cons.mp hp.support_nodup
    have hq : q.IsPath := Walk.IsPath.mk' hnodup.2
    have hu_not_q : u ∉ q.support := hnodup.1
    have hwq : w ∈ q.support := by
      simp only [Walk.support_cons, List.mem_cons] at hw
      exact hw.resolve_left hwa
    by_cases hwv : w = v
    · subst hwv
      cases q with
      | nil => exact (hwb rfl).elim
      | @cons _ v' _ hwv' q' =>
        refine ⟨u, v', List.mem_cons_self,
          List.mem_cons_of_mem u (List.mem_cons_of_mem w (Walk.start_mem_support q')),
          ?_, huv.symm, hwv'⟩
        intro heq
        subst heq
        exact hu_not_q (List.mem_cons_of_mem w (Walk.start_mem_support q'))
    · obtain ⟨x, y, hx, hy, hxy, hwx, hwy⟩ := ih hq hwq hwv hwb
      exact ⟨x, y, List.mem_cons_of_mem u hx, List.mem_cons_of_mem u hy, hxy, hwx, hwy⟩

/-- Every vertex in the support of a walk `p : G.Walk a b` is reached by a subwalk from `a`
whose support is contained in `p.support`. -/
lemma Walk.exists_subwalk_to_mem_support {V : Type*} {G : SimpleGraph V}
    {a b u : V} (p : G.Walk a b) (hu : u ∈ p.support) :
    ∃ q : G.Walk a u, ∀ z ∈ q.support, z ∈ p.support := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hu
    subst hu
    exact ⟨Walk.nil, fun _ hz => hz⟩
  | @cons x y c hxy r ih =>
    simp only [Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hur
    · exact ⟨Walk.nil, fun z hz => by
        simp only [Walk.support_nil, List.mem_singleton] at hz
        subst hz
        exact List.mem_cons_self⟩
    · obtain ⟨q, hq⟩ := ih hur
      refine ⟨Walk.cons hxy q, fun z hz => ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hz ⊢
      exact hz.imp_right (hq z)

/-- Bag index of a vertex (sending `none` to `0`). -/
def bagIdx {m : ℕ} {bagSize : Fin m → ℕ} :
    Option ((i : Fin m) × Fin (bagSize i)) → ℕ
  | none => 0
  | some x => x.1.val

/-- Discrete intermediate value theorem for host walks in `pathOfCliquesGraph`: a walk avoiding
`none` visits every bag index between the bag indices of its endpoints. -/
lemma pathOfCliques_walk_hits_between_ends {u m L : ℕ} {bagSize : Fin m → ℕ}
    {a b : Option ((i : Fin m) × Fin (bagSize i))}
    (p : (pathOfCliquesGraph u m L bagSize).Walk a b)
    (hnone : none ∉ p.support)
    {k : ℕ} (hlo : min (bagIdx a) (bagIdx b) ≤ k) (hhi : k ≤ max (bagIdx a) (bagIdx b)) :
    ∃ z ∈ p.support, bagIdx z = k := by
  induction p with
  | @nil u =>
    refine ⟨u, by simp, ?_⟩
    simp only [min_self, max_self] at hlo hhi
    omega
  | @cons x y c hxy q ih =>
    have hx_ne : x ≠ none := fun hx => hnone (hx ▸ List.mem_cons_self)
    have hnone_q : none ∉ q.support := fun h => hnone (List.mem_cons_of_mem x h)
    have hy_ne : y ≠ none := fun hy => hnone_q (hy ▸ Walk.start_mem_support q)
    have hstep : bagIdx x ≤ bagIdx y + 1 ∧ bagIdx y ≤ bagIdx x + 1 := by
      cases x with
      | none => exact (hx_ne rfl).elim
      | some x₀ =>
        cases y with
        | none => exact (hy_ne rfl).elim
        | some y₀ =>
          exact ⟨hxy.2.1, hxy.2.2⟩
    by_cases hkx : k = bagIdx x
    · exact ⟨x, List.mem_cons_self, hkx.symm⟩
    · have hlo' : min (bagIdx y) (bagIdx c) ≤ k := by omega
      have hhi' : k ≤ max (bagIdx y) (bagIdx c) := by omega
      obtain ⟨z, hz, hzk⟩ := ih hnone_q hlo' hhi'
      exact ⟨z, List.mem_cons_of_mem x hz, hzk⟩

/-- Every fixed-endpoint absorber `S` for the root `none` in `pathOfCliquesGraph` satisfies
`L + 1 ≤ S.card`. -/
theorem pathOfCliques_absorber_card_ge {u m L : ℕ} {bagSize : Fin m → ℕ}
    {S : Finset (Option ((i : Fin m) × Fin (bagSize i)))}
    (hAbs : Absorber (pathOfCliquesGraph u m L bagSize) none S) :
    L + 1 ≤ S.card := by
  classical
  rcases hAbs with ⟨hnoneS, a, b, haS, hbS, _, ⟨P, _, hPsupp⟩, ⟨Pw, hPw, hPwsupp⟩⟩
  have hnone_mem : none ∈ Pw.support := (hPwsupp none).mpr (Or.inl rfl)
  have hnone_ne_a : none ≠ a := fun h => hnoneS (h ▸ haS)
  have hnone_ne_b : none ≠ b := fun h => hnoneS (h ▸ hbS)
  obtain ⟨x, y, hxPw, hyPw, hxy, hwx, hwy⟩ :=
    Walk.exists_two_adj_of_mem_support_of_ne hPw hnone_mem hnone_ne_a hnone_ne_b
  have hxS : x ∈ S := ((hPwsupp x).mp hxPw).resolve_left hwx.ne.symm
  have hyS : y ∈ S := ((hPwsupp y).mp hyPw).resolve_left hwy.ne.symm
  have hxP : x ∈ P.support := (hPsupp x).mpr hxS
  have hyP : y ∈ P.support := (hPsupp y).mpr hyS
  -- Unpack `x` and `y` as distinct root neighbors; their bag indices differ by at least `L`.
  cases x with
  | none => exact (hwx.ne rfl).elim
  | some x₀ =>
    cases y with
    | none => exact (hwy.ne rfl).elim
    | some y₀ =>
      have hx_nbr : isRootNbr u L x₀ := hwx
      have hy_nbr : isRootNbr u L y₀ := hwy
      rcases hx_nbr with ⟨hx0, jx, hxj⟩
      rcases hy_nbr with ⟨hy0, jy, hyj⟩
      have hbag_ne : x₀.1.val ≠ y₀.1.val := by
        intro heq
        exact hxy (congrArg some (hostVert_eq_of_val_eq heq (hx0.trans hy0.symm)))
      have hj_ne : jx.val ≠ jy.val := by
        intro heq
        exact hbag_ne (by rw [hxj, hyj, heq])
      -- `lo` and `hi` are the smaller and larger bag indices of `x₀` and `y₀`, with `lo + L ≤ hi`.
      let lo := min x₀.1.val y₀.1.val
      let hi := max x₀.1.val y₀.1.val
      have hgap : lo + L ≤ hi := by
        dsimp only [lo, hi]
        rcases Nat.lt_or_gt_of_ne hj_ne with hlt | hgt
        · have hmul : jx.val * L + L ≤ jy.val * L := by
            have : (jx.val + 1) * L ≤ jy.val * L := Nat.mul_le_mul_right L (by omega)
            linarith
          rw [hxj, hyj]
          omega
        · have hmul : jy.val * L + L ≤ jx.val * L := by
            have : (jy.val + 1) * L ≤ jx.val * L := Nat.mul_le_mul_right L (by omega)
            linarith
          rw [hxj, hyj]
          omega
      have hnone_not_P : none ∉ P.support := fun h => hnoneS ((hPsupp none).mp h)
      obtain ⟨qx, hqx⟩ := Walk.exists_subwalk_to_mem_support P hxP
      obtain ⟨qy, hqy⟩ := Walk.exists_subwalk_to_mem_support P hyP
      have hnone_qx : none ∉ qx.support := fun h => hnone_not_P (hqx none h)
      have hnone_qy : none ∉ qy.support := fun h => hnone_not_P (hqy none h)
      -- Every bag index `k ∈ [lo, hi]` lies between `a` and `x`, or between `a` and `y`.
      have hIcc_sub : Finset.Icc lo hi ⊆ S.image bagIdx := by
        intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
        suffices hmemP : ∃ z ∈ P.support, bagIdx z = k by
          rcases hmemP with ⟨z, hzP, hzk⟩
          exact Finset.mem_image.mpr ⟨z, (hPsupp z).mp hzP, hzk⟩
        -- Check whether `k` lies between `bagIdx a` and `x₀.1.val`, or between `bagIdx a` and `y₀.1.val`.
        by_cases hka : min (bagIdx a) (bagIdx (some x₀)) ≤ k ∧
            k ≤ max (bagIdx a) (bagIdx (some x₀))
        · obtain ⟨z, hz, hzk⟩ :=
            pathOfCliques_walk_hits_between_ends qx hnone_qx hka.1 hka.2
          exact ⟨z, hqx z hz, hzk⟩
        · have hka' : min (bagIdx a) (bagIdx (some y₀)) ≤ k ∧
              k ≤ max (bagIdx a) (bagIdx (some y₀)) := by
            dsimp only [lo, hi, bagIdx] at hk1 hk2 hka ⊢
            omega
          obtain ⟨z, hz, hzk⟩ :=
            pathOfCliques_walk_hits_between_ends qy hnone_qy hka'.1 hka'.2
          exact ⟨z, hqy z hz, hzk⟩
      calc L + 1 ≤ hi + 1 - lo := by omega
        _ = (Finset.Icc lo hi).card := (Nat.card_Icc lo hi).symm
        _ ≤ (S.image bagIdx).card := Finset.card_le_card hIcc_sub
        _ ≤ S.card := Finset.card_image_le

end AbsorberLowerBound

/-! ## 4. Explicit `2 * L + 2` Absorber Upper Bound -/

section AbsorberUpperBound

/-- Auxiliary lemma: `List.ofFn f` forms an `R`-chain whenever consecutive entries satisfy `R`. -/
lemma isChain_ofFn {α : Type*} {R : α → α → Prop} :
    ∀ {n : ℕ} (f : Fin n → α),
      (∀ (i : ℕ) (hi : i + 1 < n), R (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) →
      (List.ofFn f).IsChain R
  | 0, _, _ => by simp
  | 1, _, _ => by simp
  | n + 2, f, hadj => by
    rw [List.ofFn_succ, List.ofFn_succ, List.isChain_cons_cons]
    refine ⟨hadj 0 (by omega), ?_⟩
    have ih := isChain_ofFn (fun i : Fin (n + 1) => f i.succ) (fun i hi => by
      simpa using hadj (i + 1) (by omega))
    simpa [List.ofFn_succ] using ih

/-- Build a simple path in `G` from an injective sequence `f : Fin n → V` whose consecutive terms
are adjacent, recording its exact support set. -/
def pathOfFn {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 0 < n) (f : Fin n → V)
    (hinj : Function.Injective f)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < n), G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) :
    {p : G.Walk (f ⟨0, hn⟩) (f ⟨n - 1, by omega⟩) //
      p.IsPath ∧ ∀ x : V, x ∈ p.support ↔ ∃ i : Fin n, f i = x} := by
  let l : List V := List.ofFn f
  have hl_ne : l ≠ [] := by
    intro h
    have hlen : l.length = n := List.length_ofFn
    rw [h] at hlen
    simp at hlen
    omega
  have hl_chain : l.IsChain G.Adj := isChain_ofFn f hadj
  have hl_nodup : l.Nodup := List.nodup_ofFn.mpr hinj
  let res := walkOfChain l hl_ne hl_chain
  have hhead : l.head hl_ne = f ⟨0, hn⟩ := by
    cases n with
    | zero => omega
    | succ k => simp [l, List.ofFn_succ]
  have hlast : l.getLast hl_ne = f ⟨n - 1, by omega⟩ := by
    rw [List.getLast_eq_getElem]
    have hlen : l.length = n := List.length_ofFn
    simp [l]
  let p : G.Walk (f ⟨0, hn⟩) (f ⟨n - 1, by omega⟩) := res.1.copy hhead hlast
  have hpsupp : p.support = l := by
    rw [Walk.support_copy, res.2]
  refine ⟨p, Walk.IsPath.mk' (hpsupp ▸ hl_nodup), fun x => ?_⟩
  rw [hpsupp]
  exact List.mem_ofFn

/-- Vertex `(i, c)` (`0 ≤ i ≤ L`, `c ∈ {0, 1}`) used in the explicit `2 * L + 2` absorber support:
`(0, 0) = x`, `(0, 1) = x'`, `(i, 0) = a_i`, `(i, 1) = b_i`, `(L, 0) = y`, `(L, 1) = y'`. -/
def absorberVert {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hm : 1 + (2 * u - 1) * L ≤ m) (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i)
    (i : ℕ) (hi : i ≤ L) (c : Fin 2) : Option ((k : Fin m) × Fin (bagSize k)) :=
  have him : i < m := by
    have h2u : 1 ≤ 2 * u - 1 := by omega
    have hmul : L ≤ (2 * u - 1) * L := by
      simpa using Nat.mul_le_mul_right L h2u
    omega
  let idx : Fin m := ⟨i, him⟩
  some ⟨idx, ⟨c.val, by have := hbag idx; omega⟩⟩

lemma absorberVert_eq_iff {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hm : 1 + (2 * u - 1) * L ≤ m) (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i)
    {i₁ i₂ : ℕ} (hi₁ : i₁ ≤ L) (hi₂ : i₂ ≤ L) {c₁ c₂ : Fin 2} :
    absorberVert hu hm hbag i₁ hi₁ c₁ = absorberVert hu hm hbag i₂ hi₂ c₂ ↔
      i₁ = i₂ ∧ c₁ = c₂ := by
  constructor
  · intro hEq
    have h := Option.some.inj hEq
    have h1 : i₁ = i₂ := congrArg (fun x => x.1.val) h
    have h2 : c₁.val = c₂.val := congrArg (fun x => x.2.val) h
    exact ⟨h1, Fin.ext h2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma absorberVert_adj_of_dist_le_one {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hm : 1 + (2 * u - 1) * L ≤ m) (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i)
    {i₁ i₂ : ℕ} (hi₁ : i₁ ≤ L) (hi₂ : i₂ ≤ L) {c₁ c₂ : Fin 2}
    (hne : i₁ ≠ i₂ ∨ c₁ ≠ c₂) (hd1 : i₁ ≤ i₂ + 1) (hd2 : i₂ ≤ i₁ + 1) :
    (pathOfCliquesGraph u m L bagSize).Adj
      (absorberVert hu hm hbag i₁ hi₁ c₁) (absorberVert hu hm hbag i₂ hi₂ c₂) := by
  dsimp only [absorberVert]
  rw [pathOfCliquesGraph_adj_some_some]
  refine ⟨?_, hd1, hd2⟩
  intro hEq
  have h1 : i₁ = i₂ := congrArg (fun x => x.1.val) hEq
  have h2 : c₁.val = c₂.val := congrArg (fun x => x.2.val) hEq
  rcases hne with h | h
  · exact h h1
  · exact h (Fin.ext h2)

/-- Explicit `2 * L + 2`-vertex absorber support for `none` in `pathOfCliquesGraph`, consisting of
`{x, x', y, y'} ∪ {a_i, b_i : 1 ≤ i ≤ L - 1}`. -/
def absorberSupport {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hm : 1 + (2 * u - 1) * L ≤ m) (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i) :
    Finset (Option ((i : Fin m) × Fin (bagSize i))) :=
  Finset.univ.image (fun p : Fin (L + 1) × Fin 2 =>
    absorberVert hu hm hbag p.1.val (by omega) p.2)

lemma absorberSupport_card {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hm : 1 + (2 * u - 1) * L ≤ m) (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i) :
    (absorberSupport hu hm hbag).card = 2 * L + 2 := by
  dsimp only [absorberSupport]
  rw [Finset.card_image_of_injective]
  · simp
    omega
  · intro p₁ p₂ hEq
    rw [absorberVert_eq_iff] at hEq
    exact Prod.ext (Fin.ext hEq.1) hEq.2

/-- Explicit `2 * L + 2` absorber upper bound: `pathOfCliquesGraph` admits an absorber `S` for
`none` of cardinality `2 * L + 2`, realized by the two paths
`x, x', a₁, b₁, ..., a_{L-1}, b_{L-1}, y, y'` and
`x, w, y, a_{L-1}, ..., a₁, x', b₁, ..., b_{L-1}, y'`. -/
theorem pathOfCliques_exists_absorber_2L_plus_2 {u m L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hL : 1 ≤ L) (hm : 1 + (2 * u - 1) * L ≤ m)
    (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i) :
    ∃ S : Finset (Option ((i : Fin m) × Fin (bagSize i))),
      S.card = 2 * L + 2 ∧ Absorber (pathOfCliquesGraph u m L bagSize) none S := by
  let G := pathOfCliquesGraph u m L bagSize
  let S := absorberSupport hu hm hbag
  refine ⟨S, absorberSupport_card hu hm hbag, ?_⟩
  let xV := absorberVert hu hm hbag 0 (Nat.zero_le L) 0
  let y'V := absorberVert hu hm hbag L le_rfl 1
  have hnoneS : none ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨⟨i, c⟩, _, hEq⟩
    dsimp only [absorberVert] at hEq
    cases hEq
  have hxS : xV ∈ S :=
    Finset.mem_image.mpr ⟨(⟨0, Nat.succ_pos L⟩, 0), Finset.mem_univ _, rfl⟩
  have hy'S : y'V ∈ S :=
    Finset.mem_image.mpr ⟨(⟨L, Nat.lt_succ_self L⟩, 1), Finset.mem_univ _, rfl⟩
  have hxy'_ne : xV ≠ y'V := by
    intro hEq
    have h := (absorberVert_eq_iff hu hm hbag _ _).mp hEq
    omega
  -- Base path `P⁻`: `(0,0), (0,1), (1,0), (1,1), ..., (L,0), (L,1)`.
  let fMinus : Fin (2 * L + 2) → Option ((i : Fin m) × Fin (bagSize i)) := fun k =>
    absorberVert hu hm hbag (k.val / 2) (by omega) ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩
  have hfMinus_inj : Function.Injective fMinus := by
    intro k₁ k₂ hEq
    have h := (absorberVert_eq_iff hu hm hbag _ _).mp hEq
    have hmod : k₁.val % 2 = k₂.val % 2 := congrArg Fin.val h.2
    exact Fin.ext (by omega)
  have hfMinus_adj : ∀ (i : ℕ) (hi : i + 1 < 2 * L + 2),
      G.Adj (fMinus ⟨i, by omega⟩) (fMinus ⟨i + 1, hi⟩) := by
    intro i hi
    dsimp only [fMinus]
    apply absorberVert_adj_of_dist_le_one
    · by_cases hdiv : i / 2 = (i + 1) / 2
      · right
        intro hEq
        have hmod : i % 2 = (i + 1) % 2 := congrArg Fin.val hEq
        omega
      · exact Or.inl hdiv
    · omega
    · omega
  let resMinus := pathOfFn (G := G) (by omega : 0 < 2 * L + 2) fMinus hfMinus_inj hfMinus_adj
  have hMinus_start : fMinus ⟨0, by omega⟩ = xV := by
    dsimp only [fMinus, xV]
    exact (absorberVert_eq_iff hu hm hbag _ _).mpr ⟨rfl, rfl⟩
  have hMinus_end : fMinus ⟨2 * L + 2 - 1, by omega⟩ = y'V := by
    dsimp only [fMinus, y'V]
    apply (absorberVert_eq_iff hu hm hbag _ _).mpr
    exact ⟨by omega, Fin.ext (by change (2 * L + 2 - 1) % 2 = 1; omega)⟩
  let Pminus : G.Walk xV y'V := resMinus.1.copy hMinus_start hMinus_end
  have hPminus_path : Pminus.IsPath :=
    Walk.IsPath.mk' (by rw [Walk.support_copy]; exact resMinus.2.1.support_nodup)
  have hPminus_supp : ∀ z, z ∈ Pminus.support ↔ z ∈ S := by
    intro z
    rw [Walk.support_copy, resMinus.2.2]
    constructor
    · rintro ⟨k, rfl⟩
      exact Finset.mem_image.mpr
        ⟨(⟨k.val / 2, by omega⟩, ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩), Finset.mem_univ _, rfl⟩
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨⟨i, c⟩, _, rfl⟩
      refine ⟨⟨2 * i.val + c.val, by omega⟩, ?_⟩
      dsimp only [fMinus]
      apply (absorberVert_eq_iff hu hm hbag _ _).mpr
      exact ⟨by omega, Fin.ext (by change (2 * i.val + c.val) % 2 = c.val; omega)⟩
  -- Absorbing path `P⁺`: `x, w, y, a_{L-1}, ..., a₁, x', b₁, ..., b_{L-1}, y'`.
  let fPlus : Fin (2 * L + 3) → Option ((i : Fin m) × Fin (bagSize i)) := fun k =>
    if h0 : k.val = 0 then
      absorberVert hu hm hbag 0 (Nat.zero_le L) 0
    else if h1 : k.val = 1 then
      none
    else if hle : k.val ≤ L + 1 then
      absorberVert hu hm hbag (L + 2 - k.val) (by omega) 0
    else
      absorberVert hu hm hbag (k.val - (L + 2)) (by omega) 1
  have hfPlus_inj : Function.Injective fPlus := by
    intro k₁ k₂ hEq
    dsimp only [fPlus] at hEq
    by_cases h10 : k₁.val = 0 <;> by_cases h20 : k₂.val = 0
    · exact Fin.ext (by omega)
    · rw [dif_pos h10, dif_neg h20] at hEq
      by_cases h21 : k₂.val = 1
      · rw [dif_pos h21] at hEq; dsimp only [absorberVert] at hEq; cases hEq
      · rw [dif_neg h21] at hEq
        by_cases h2le : k₂.val ≤ L + 1
        · rw [dif_pos h2le] at hEq
          have h := (absorberVert_eq_iff hu hm hbag _ _).mp hEq
          omega
        · rw [dif_neg h2le] at hEq
          have h := (absorberVert_eq_iff hu hm hbag _ _).mp hEq
          exact absurd (congrArg Fin.val h.2) (by decide)
    · rw [dif_neg h10, dif_pos h20] at hEq
      by_cases h11 : k₁.val = 1
      · rw [dif_pos h11] at hEq; dsimp only [absorberVert] at hEq; cases hEq
      · rw [dif_neg h11] at hEq
        by_cases h1le : k₁.val ≤ L + 1
        · rw [dif_pos h1le] at hEq
          have h := (absorberVert_eq_iff hu hm hbag _ _).mp hEq
          omega
        · rw [dif_neg h1le] at hEq
          have h := (absorberVert_eq_iff hu hm hbag _ _).mp hEq
          exact absurd (congrArg Fin.val h.2) (by decide)
    · rw [dif_neg h10, dif_neg h20] at hEq
      by_cases h11 : k₁.val = 1 <;> by_cases h21 : k₂.val = 1
      · exact Fin.ext (by omega)
      · rw [dif_pos h11, dif_neg h21] at hEq
        split_ifs at hEq <;> (dsimp only [absorberVert] at hEq; cases hEq)
      · rw [dif_neg h11, dif_pos h21] at hEq
        split_ifs at hEq <;> (dsimp only [absorberVert] at hEq; cases hEq)
      · rw [dif_neg h11, dif_neg h21] at hEq
        by_cases h1le : k₁.val ≤ L + 1 <;> by_cases h2le : k₂.val ≤ L + 1
        · rw [dif_pos h1le, dif_pos h2le] at hEq
          have h := (absorberVert_eq_iff hu hm hbag _ _).mp hEq
          exact Fin.ext (by omega)
        · rw [dif_pos h1le, dif_neg h2le] at hEq
          have h := (absorberVert_eq_iff hu hm hbag _ _).mp hEq
          exact absurd (congrArg Fin.val h.2) (by decide)
        · rw [dif_neg h1le, dif_pos h2le] at hEq
          have h := (absorberVert_eq_iff hu hm hbag _ _).mp hEq
          exact absurd (congrArg Fin.val h.2) (by decide)
        · rw [dif_neg h1le, dif_neg h2le] at hEq
          have h := (absorberVert_eq_iff hu hm hbag _ _).mp hEq
          exact Fin.ext (by omega)
  have hfPlus_adj : ∀ (i : ℕ) (hi : i + 1 < 2 * L + 3),
      G.Adj (fPlus ⟨i, by omega⟩) (fPlus ⟨i + 1, hi⟩) := by
    intro i hi
    dsimp only [fPlus]
    by_cases hi0 : i = 0
    · subst hi0
      rw [dif_pos rfl, dif_neg (by omega), dif_pos rfl]
      show isRootNbr u L _
      refine ⟨rfl, ⟨0, by omega⟩, ?_⟩
      simp
    · by_cases hi1 : i = 1
      · subst hi1
        have h2le : 1 + 1 ≤ L + 1 := by omega
        rw [dif_neg (by omega), dif_pos rfl, dif_neg (by omega), dif_neg (by omega), dif_pos h2le]
        show isRootNbr u L _
        refine ⟨rfl, ⟨1, by omega⟩, ?_⟩
        simp
      · have hi10 : i + 1 ≠ 0 := by omega
        have hi11 : i + 1 ≠ 1 := by omega
        rw [dif_neg hi0, dif_neg hi1, dif_neg hi10, dif_neg hi11]
        by_cases hile : i + 1 ≤ L + 1
        · have hiL : i ≤ L + 1 := by omega
          rw [dif_pos hiL, dif_pos hile]
          exact absorberVert_adj_of_dist_le_one hu hm hbag _ _
            (Or.inl (by omega)) (by omega) (by omega)
        · by_cases hiL : i ≤ L + 1
          · rw [dif_pos hiL, dif_neg hile]
            exact absorberVert_adj_of_dist_le_one hu hm hbag _ _
              (Or.inl (by omega)) (by omega) (by omega)
          · rw [dif_neg hiL, dif_neg hile]
            exact absorberVert_adj_of_dist_le_one hu hm hbag _ _
              (Or.inl (by omega)) (by omega) (by omega)
  let resPlus := pathOfFn (G := G) (by omega : 0 < 2 * L + 3) fPlus hfPlus_inj hfPlus_adj
  have hPlus_start : fPlus ⟨0, by omega⟩ = xV := by
    dsimp only [fPlus, xV]
    rw [dif_pos rfl]
  have hPlus_end : fPlus ⟨2 * L + 3 - 1, by omega⟩ = y'V := by
    dsimp only [fPlus, y'V]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    exact (absorberVert_eq_iff hu hm hbag _ _).mpr ⟨by omega, rfl⟩
  let Pplus : G.Walk xV y'V := resPlus.1.copy hPlus_start hPlus_end
  have hPplus_path : Pplus.IsPath :=
    Walk.IsPath.mk' (by rw [Walk.support_copy]; exact resPlus.2.1.support_nodup)
  have hPplus_supp : ∀ z, z ∈ Pplus.support ↔ z = none ∨ z ∈ S := by
    intro z
    rw [Walk.support_copy, resPlus.2.2]
    constructor
    · rintro ⟨k, rfl⟩
      dsimp only [fPlus]
      by_cases hk0 : k.val = 0
      · rw [dif_pos hk0]
        exact Or.inr (Finset.mem_image.mpr ⟨(⟨0, Nat.succ_pos L⟩, 0), Finset.mem_univ _, rfl⟩)
      · rw [dif_neg hk0]
        by_cases hk1 : k.val = 1
        · rw [dif_pos hk1]
          exact Or.inl rfl
        · rw [dif_neg hk1]
          by_cases hkle : k.val ≤ L + 1
          · rw [dif_pos hkle]
            exact Or.inr (Finset.mem_image.mpr
              ⟨(⟨L + 2 - k.val, by omega⟩, 0), Finset.mem_univ _, rfl⟩)
          · rw [dif_neg hkle]
            exact Or.inr (Finset.mem_image.mpr
              ⟨(⟨k.val - (L + 2), by omega⟩, 1), Finset.mem_univ _, rfl⟩)
    · rintro (rfl | hzS)
      · refine ⟨⟨1, by omega⟩, ?_⟩
        dsimp only [fPlus]
        rw [dif_neg (by omega), dif_pos rfl]
      · rcases Finset.mem_image.mp hzS with ⟨⟨i, c⟩, _, rfl⟩
        fin_cases c
        · by_cases hi0 : i.val = 0
          · refine ⟨⟨0, by omega⟩, ?_⟩
            dsimp only [fPlus]
            rw [dif_pos rfl]
            exact (absorberVert_eq_iff hu hm hbag _ _).mpr ⟨hi0.symm, rfl⟩
          · refine ⟨⟨L + 2 - i.val, by omega⟩, ?_⟩
            dsimp only [fPlus]
            rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
            exact (absorberVert_eq_iff hu hm hbag _ _).mpr ⟨by omega, rfl⟩
        · refine ⟨⟨i.val + (L + 2), by omega⟩, ?_⟩
          dsimp only [fPlus]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          exact (absorberVert_eq_iff hu hm hbag _ _).mpr ⟨by omega, rfl⟩
  exact ⟨hnoneS, xV, y'V, hxS, hy'S, hxy'_ne,
    ⟨Pminus, hPminus_path, hPminus_supp⟩, ⟨Pplus, hPplus_path, hPplus_supp⟩⟩

end AbsorberUpperBound

/-! ## 5. Hereditary Erdős–Hajnal Property (Exponent `1/4`) -/

section ErdosHajnal

/-- Every induced subgraph `H = G.induce U` of `pathOfCliquesGraph` satisfies the hereditary
Erdős–Hajnal inequality `U.card ≤ (max (indepNum H) (cliqueNum H)) ^ 4`. -/
theorem pathOfCliques_erdos_hajnal {u m L : ℕ} {bagSize : Fin m → ℕ}
    (U : Finset (Option ((i : Fin m) × Fin (bagSize i)))) :
    let H := (pathOfCliquesGraph u m L bagSize).induce (U : Set _)
    U.card ≤ (max (indepNum H) (cliqueNum H)) ^ 4 := by
  classical
  let G := pathOfCliquesGraph u m L bagSize
  let H := G.induce (U : Set _)
  let M := max (indepNum H) (cliqueNum H)
  change U.card ≤ M ^ 4
  by_cases hU0 : U.card = 0
  · rw [hU0]
    exact Nat.zero_le _
  · by_cases hU1 : U.card = 1
    · rw [hU1]
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hU1
      have hvU : v ∈ (U : Set _) := by rw [hv]; simp
      let I : Finset {x // x ∈ (U : Set _)} := {⟨v, hvU⟩}
      have hI : H.IsIndepSet (I : Set _) := by
        intro a ha b hb hab
        simp only [I, Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
        exact (hab (ha.trans hb.symm)).elim
      have h1 : 1 ≤ indepNum H := by
        simpa [I] using hI.card_le_indepNum
      have hM1 : 1 ≤ M := le_trans h1 (le_max_left _ _)
      have : 1 ^ 4 ≤ M ^ 4 := Nat.pow_le_pow_left hM1 4
      simpa using this
    · have hU2 : 2 ≤ U.card := by omega
      -- Step 1: `2 ≤ M` since any two distinct vertices of `U` form a `2`-clique or `2`-indep set.
      obtain ⟨v₁, hv₁, v₂, hv₂, hvne⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
      let x₁ : {x // x ∈ (U : Set _)} := ⟨v₁, hv₁⟩
      let x₂ : {x // x ∈ (U : Set _)} := ⟨v₂, hv₂⟩
      have hxne : x₁ ≠ x₂ := fun h => hvne (congrArg Subtype.val h)
      have hM2 : 2 ≤ M := by
        let P : Finset {x // x ∈ (U : Set _)} := {x₁, x₂}
        have hPcard : P.card = 2 := Finset.card_pair hxne
        by_cases hadj : H.Adj x₁ x₂
        · have hcl : H.IsClique (P : Set _) := by
            intro a ha b hb hab
            simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact (hab rfl).elim
            · exact hadj
            · exact hadj.symm
            · exact (hab rfl).elim
          have h2 : 2 ≤ cliqueNum H := hPcard ▸ hcl.card_le_cliqueNum
          exact le_trans h2 (le_max_right _ _)
        · have hind : H.IsIndepSet (P : Set _) := by
            intro a ha b hb hab
            simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact (hab rfl).elim
            · exact hadj
            · exact fun h => hadj h.symm
            · exact (hab rfl).elim
          have h2 : 2 ≤ indepNum H := hPcard ▸ hind.card_le_indepNum
          exact le_trans h2 (le_max_left _ _)
      -- Step 2: Occupied bags `B ⊆ Fin m`.
      let B : Finset (Fin m) :=
        Finset.univ.filter (fun i : Fin m => ∃ k : Fin (bagSize i), some ⟨i, k⟩ ∈ U)
      let instF : Fintype {x : Option ((i : Fin m) × Fin (bagSize i)) // x ∈ (U : Set _)} :=
        Fintype.ofFinite _
      let allU : Finset {x : Option ((i : Fin m) × Fin (bagSize i)) // x ∈ (U : Set _)} :=
        @Finset.univ _ instF
      have hallU_card : allU.card = U.card := by
        refine Finset.card_bij (fun x _ => x.1) (fun x _ => x.2)
          (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hv⟩, @Finset.mem_univ _ instF _, rfl⟩)
      -- Each occupied bag contributes a clique in `H`, hence at most `M` vertices.
      let bagFiber : Fin m → Finset {x : Option ((i : Fin m) × Fin (bagSize i)) // x ∈ (U : Set _)} :=
        fun i => allU.filter (fun v => ∃ k : Fin (bagSize i), v.1 = some ⟨i, k⟩)
      have hbag_le : ∀ i : Fin m, (bagFiber i).card ≤ M := by
        intro i
        have hcl : H.IsClique ((bagFiber i) : Set _) := by
          intro a ha b hb hab
          rcases (Finset.mem_filter.mp ha).2 with ⟨ka, hka⟩
          rcases (Finset.mem_filter.mp hb).2 with ⟨kb, hkb⟩
          change G.Adj a.1 b.1
          rw [hka, hkb, pathOfCliquesGraph_adj_some_some]
          refine ⟨?_, Nat.le_succ _, Nat.le_succ _⟩
          intro hEq
          exact hab (Subtype.ext (by rw [hka, hkb, hEq]))
        exact le_trans hcl.card_le_cliqueNum (le_max_right _ _)
      -- Counting `U.card ≤ B.card * M + 1`.
      let nonePart : Finset {x : Option ((i : Fin m) × Fin (bagSize i)) // x ∈ (U : Set _)} :=
        allU.filter (fun v => v.1 = none)
      have hnone_le : nonePart.card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro a ha b hb
        exact Subtype.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      have hcover : allU ⊆ nonePart ∪ B.biUnion bagFiber := by
        intro v _
        rcases hv : v.1 with _ | ⟨i, k⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨@Finset.mem_univ _ instF _, hv⟩)
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨k, hv ▸ v.2⟩⟩
          · exact Finset.mem_filter.mpr ⟨@Finset.mem_univ _ instF _, ⟨k, hv⟩⟩
      have hU_le_BM : U.card ≤ B.card * M + 1 := by
        calc U.card = allU.card := hallU_card.symm
          _ ≤ (nonePart ∪ B.biUnion bagFiber).card := Finset.card_le_card hcover
          _ ≤ nonePart.card + (B.biUnion bagFiber).card := Finset.card_union_le _ _
          _ ≤ 1 + ∑ i ∈ B, (bagFiber i).card :=
              Nat.add_le_add hnone_le Finset.card_biUnion_le
          _ ≤ 1 + ∑ _i ∈ B, M :=
              Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => hbag_le i)) 1
          _ = B.card * M + 1 := by rw [Finset.sum_const, smul_eq_mul]; omega
      -- Step 3: Alternating occupied bags form an independent set of size `(B.card + 1) / 2 ≤ M`.
      let e : Fin B.card ↪o Fin m := B.orderEmbOfFin rfl
      have he_mem : ∀ j : Fin B.card, e j ∈ B := fun j => B.orderEmbOfFin_mem rfl j
      have hexists_vert : ∀ j : Fin B.card,
          ∃ k : Fin (bagSize (e j)), some ⟨e j, k⟩ ∈ U :=
        fun j => (Finset.mem_filter.mp (he_mem j)).2
      let pick : Fin ((B.card + 1) / 2) →
          {x : Option ((i : Fin m) × Fin (bagSize i)) // x ∈ (U : Set _)} := fun r =>
        let j : Fin B.card := ⟨2 * r.val, by omega⟩
        ⟨some ⟨e j, Classical.choose (hexists_vert j)⟩, Classical.choose_spec (hexists_vert j)⟩
      have hpick_inj : Function.Injective pick := by
        intro r₁ r₂ hEq
        have hv : (pick r₁).1 = (pick r₂).1 := congrArg Subtype.val hEq
        have he : e ⟨2 * r₁.val, by omega⟩ = e ⟨2 * r₂.val, by omega⟩ :=
          congrArg (fun x => x.1) (Option.some.inj hv)
        have h2 : (⟨2 * r₁.val, by omega⟩ : Fin B.card) = ⟨2 * r₂.val, by omega⟩ :=
          e.injective he
        have hval : 2 * r₁.val = 2 * r₂.val := congrArg Fin.val h2
        exact Fin.ext (by omega)
      let Ialt : Finset {x : Option ((i : Fin m) × Fin (bagSize i)) // x ∈ (U : Set _)} :=
        Finset.univ.image pick
      have hIalt_indep : H.IsIndepSet (Ialt : Set _) := by
        intro a ha b hb hab hadj
        rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨r₂, _, rfl⟩
        have hrne : r₁ ≠ r₂ := fun h => hab (by subst h; rfl)
        have hval_ne : r₁.val ≠ r₂.val := fun h => hrne (Fin.ext h)
        change G.Adj (pick r₁).1 (pick r₂).1 at hadj
        dsimp only [pick] at hadj
        rw [pathOfCliquesGraph_adj_some_some] at hadj
        rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
        · have hstep1 : e ⟨2 * r₁.val, by omega⟩ < e ⟨2 * r₁.val + 1, by omega⟩ :=
            e.strictMono (show (⟨2 * r₁.val, by omega⟩ : Fin B.card) < ⟨2 * r₁.val + 1, by omega⟩
              from Nat.lt_succ_self _)
          have hstep2 : e ⟨2 * r₁.val + 1, by omega⟩ < e ⟨2 * r₂.val, by omega⟩ :=
            e.strictMono (show (⟨2 * r₁.val + 1, by omega⟩ : Fin B.card) < ⟨2 * r₂.val, by omega⟩
              from by change 2 * r₁.val + 1 < 2 * r₂.val; omega)
          have hgap : (e ⟨2 * r₁.val, by omega⟩).val + 2 ≤ (e ⟨2 * r₂.val, by omega⟩).val := by
            have h1 : (e ⟨2 * r₁.val, by omega⟩).val < (e ⟨2 * r₁.val + 1, by omega⟩).val := hstep1
            have h2 : (e ⟨2 * r₁.val + 1, by omega⟩).val < (e ⟨2 * r₂.val, by omega⟩).val := hstep2
            omega
          have hbad : (e ⟨2 * r₂.val, by omega⟩).val ≤ (e ⟨2 * r₁.val, by omega⟩).val + 1 :=
            hadj.2.2
          omega
        · have hstep1 : e ⟨2 * r₂.val, by omega⟩ < e ⟨2 * r₂.val + 1, by omega⟩ :=
            e.strictMono (show (⟨2 * r₂.val, by omega⟩ : Fin B.card) < ⟨2 * r₂.val + 1, by omega⟩
              from Nat.lt_succ_self _)
          have hstep2 : e ⟨2 * r₂.val + 1, by omega⟩ < e ⟨2 * r₁.val, by omega⟩ :=
            e.strictMono (show (⟨2 * r₂.val + 1, by omega⟩ : Fin B.card) < ⟨2 * r₁.val, by omega⟩
              from by change 2 * r₂.val + 1 < 2 * r₁.val; omega)
          have hgap : (e ⟨2 * r₂.val, by omega⟩).val + 2 ≤ (e ⟨2 * r₁.val, by omega⟩).val := by
            have h1 : (e ⟨2 * r₂.val, by omega⟩).val < (e ⟨2 * r₂.val + 1, by omega⟩).val := hstep1
            have h2 : (e ⟨2 * r₂.val + 1, by omega⟩).val < (e ⟨2 * r₁.val, by omega⟩).val := hstep2
            omega
          have hbad : (e ⟨2 * r₁.val, by omega⟩).val ≤ (e ⟨2 * r₂.val, by omega⟩).val + 1 :=
            hadj.2.1
          omega
      have hIalt_card : Ialt.card = (B.card + 1) / 2 := by
        dsimp only [Ialt]
        rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_fin]
      have hB_le : B.card ≤ 2 * M := by
        have hle : (B.card + 1) / 2 ≤ M := by
          rw [← hIalt_card]
          exact le_trans hIalt_indep.card_le_indepNum (le_max_left _ _)
        omega
      -- Step 4: `U.card ≤ B.card * M + 1 ≤ 2 * M^2 + 1 ≤ M^4` for `M ≥ 2`.
      have hU_le_quad : U.card ≤ 2 * M ^ 2 + 1 := by
        calc U.card ≤ B.card * M + 1 := hU_le_BM
          _ ≤ (2 * M) * M + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right M hB_le) 1
          _ = 2 * M ^ 2 + 1 := by ring
      have hquad_le : 2 * M ^ 2 + 1 ≤ M ^ 4 := by
        have hMsq : 4 ≤ M ^ 2 := by nlinarith
        nlinarith
      exact le_trans hU_le_quad hquad_le

end ErdosHajnal

/-! ## 6. Exact-Order `n` Instantiation (Proposition 1.4) -/

section ExactOrder

/-- Bag-size profile achieving exact order `n`: the first `m - 1` bags have size `4 * u`, and the
final bag absorbs the remainder `(n - 1) - 4 * u * (m - 1)`. -/
def exactOrderBagSize (u m n : ℕ) : Fin m → ℕ :=
  fun i => if i.val + 1 < m then 4 * u else (n - 1) - 4 * u * (m - 1)

lemma exactOrderBagSize_ge {u m n : ℕ} (hm1 : 1 ≤ m) (hmn : 4 * u * m ≤ n - 1) :
    ∀ i : Fin m, 4 * u ≤ exactOrderBagSize u m n i := by
  intro i
  dsimp only [exactOrderBagSize]
  split_ifs
  · exact le_rfl
  · have hmul : 4 * u * (m - 1) + 4 * u = 4 * u * m := by
      calc 4 * u * (m - 1) + 4 * u = 4 * u * ((m - 1) + 1) := by ring
        _ = 4 * u * m := by rw [Nat.sub_add_cancel hm1]
    omega

lemma exactOrder_card {u m n : ℕ} (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) (hmn : 4 * u * m ≤ n - 1) :
    Fintype.card (Option ((i : Fin m) × Fin (exactOrderBagSize u m n i))) = n := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  let last : Fin m := ⟨m - 1, by omega⟩
  have hsplit : ∑ i : Fin m, exactOrderBagSize u m n i =
      exactOrderBagSize u m n last + ∑ i ∈ Finset.univ.erase last, exactOrderBagSize u m n i :=
    (Finset.add_sum_erase Finset.univ (exactOrderBagSize u m n) (Finset.mem_univ last)).symm
  have hlast : exactOrderBagSize u m n last = (n - 1) - 4 * u * (m - 1) := by
    dsimp only [exactOrderBagSize, last]
    rw [if_neg (by omega)]
  have hrest : ∀ i ∈ Finset.univ.erase last, exactOrderBagSize u m n i = 4 * u := by
    intro i hi
    have hne : i ≠ last := (Finset.mem_erase.mp hi).1
    have hval_ne : i.val ≠ m - 1 := fun h => hne (Fin.ext h)
    dsimp only [exactOrderBagSize]
    rw [if_pos (by omega)]
  have hsum_rest : ∑ i ∈ Finset.univ.erase last, exactOrderBagSize u m n i = 4 * u * (m - 1) := by
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hmul_le : 4 * u * (m - 1) ≤ n - 1 :=
    le_trans (Nat.mul_le_mul_left (4 * u) (Nat.sub_le m 1)) hmn
  rw [hsplit, hlast, hsum_rest]
  omega

/-- **Proposition 1.4 (Exact-order `n` path-of-cliques instantiation):**
For every `u ≥ 2` and `n ≥ 32 * u^2`, setting `m = ⌊(n - 1) / (4u)⌋` and
`L = ⌊(m - 1) / (2u - 1)⌋`, the path-of-cliques graph `G` with bag profile
`exactOrderBagSize u m n` has exact order `n` and satisfies:
1. exact toughness `u` (`IsTough G u` and `∀ ε > 0, ¬ IsTough G (u + ε)`) and `2u < α(G)`
   (minimum cut size `2u` is proved separately in Section 2);
2. every simple absorber `S` for `w = none` satisfies `L + 1 ≤ S.card` and `n < 16 * u^2 * S.card`,
   while there exists a simple absorber `S` for `w = none` with `S.card = 2 * L + 2` and
   `u^2 * S.card < n`;
3. every induced subgraph `H = G.induce U` satisfies `U.card ≤ (max (indepNum H) (cliqueNum H)) ^ 4`. -/
theorem proposition_1_4_exact_order {u n : ℕ} (hu : 2 ≤ u) (hn : 32 * u ^ 2 ≤ n) :
    let m := (n - 1) / (4 * u)
    let L := (m - 1) / (2 * u - 1)
    let bagSize := exactOrderBagSize u m n
    let G := pathOfCliquesGraph u m L bagSize
    Fintype.card (Option ((i : Fin m) × Fin (bagSize i))) = n ∧
    IsTough G (u : ℝ) ∧
    (∀ ε : ℝ, 0 < ε → ¬ IsTough G ((u : ℝ) + ε)) ∧
    2 * u < indepNum G ∧
    (∀ S : Finset (Option ((i : Fin m) × Fin (bagSize i))),
      Absorber G none S → L + 1 ≤ S.card ∧ n < 16 * u ^ 2 * S.card) ∧
    (∃ S : Finset (Option ((i : Fin m) × Fin (bagSize i))),
      S.card = 2 * L + 2 ∧ u ^ 2 * S.card < n ∧ Absorber G none S) ∧
    (∀ U : Finset (Option ((i : Fin m) × Fin (bagSize i))),
      U.card ≤ (max (indepNum (G.induce (U : Set _))) (cliqueNum (G.induce (U : Set _)))) ^ 4) := by
  intro m L bagSize G
  have hu1 : 1 ≤ u := by omega
  have h4u_pos : 0 < 4 * u := by omega
  have h2u1_pos : 0 < 2 * u - 1 := by omega
  have hn1 : 1 ≤ n := by nlinarith
  have hmn : 4 * u * m ≤ n - 1 := Nat.mul_div_le (n - 1) (4 * u)
  have hm_ge : 4 * u + 1 ≤ m := by
    have hmul : (4 * u + 1) * (4 * u) + 1 ≤ n := by nlinarith
    exact (Nat.le_div_iff_mul_le h4u_pos).mpr (by omega)
  have hm1 : 1 ≤ m := by omega
  have hL2 : 2 ≤ L := by
    have hmul : (2 * u - 1) * 2 ≤ m - 1 := by omega
    exact (Nat.le_div_iff_mul_le h2u1_pos).mpr (by linarith)
  have hL1 : 1 ≤ L := by omega
  have hm_L : 1 + (2 * u - 1) * L ≤ m := by
    have hdiv : (2 * u - 1) * L ≤ m - 1 := Nat.mul_div_le (m - 1) (2 * u - 1)
    omega
  have hbag : ∀ i : Fin m, 4 * u ≤ bagSize i := exactOrderBagSize_ge hm1 hmn
  refine ⟨exactOrder_card hm1 hn1 hmn,
    pathOfCliques_isTough hu1 hL1 hm_L hbag,
    fun ε hε => pathOfCliques_tough_sharp hu1 hL1 hm_L hbag hε,
    pathOfCliques_two_mul_lt_indepNum hu1 hbag (by omega),
    ?_, ?_, fun U => pathOfCliques_erdos_hajnal U⟩
  · intro S hAbs
    have hS : L + 1 ≤ S.card := pathOfCliques_absorber_card_ge hAbs
    refine ⟨hS, ?_⟩
    have hm_lt : n - 1 < 4 * u * (m + 1) := Nat.lt_mul_div_succ (n - 1) h4u_pos
    have hL_lt : m - 1 < (2 * u - 1) * (L + 1) := Nat.lt_mul_div_succ (m - 1) h2u1_pos
    have hL_lt2 : m - 1 < 2 * u * (L + 1) := by
      have hle : (2 * u - 1) * (L + 1) ≤ 2 * u * (L + 1) :=
        Nat.mul_le_mul_right (L + 1) (by omega)
      omega
    have h2 : n < 8 * u * (m - 1) := by
      have h8' : 2 * (8 * u + 1) < n := by nlinarith
      have h8 : 8 * u + 1 < n - (8 * u + 1) := by omega
      have h4m : n - (8 * u + 1) < 4 * u * (m - 1) := by
        have hstep : 4 * u * (m + 1) = 4 * u * (m - 1) + 8 * u := by
          have : m + 1 = (m - 1) + 2 := by omega
          rw [this]; ring
        omega
      have hdouble : 2 * (4 * u * (m - 1)) = 8 * u * (m - 1) := by ring
      omega
    have hmul : 8 * u * (m - 1) < 16 * u ^ 2 * (L + 1) := by
      have h := Nat.mul_lt_mul_of_pos_left hL_lt2 (show 0 < 8 * u by omega)
      calc 8 * u * (m - 1) < 8 * u * (2 * u * (L + 1)) := h
        _ = 16 * u ^ 2 * (L + 1) := by ring
    have hS_mul : 16 * u ^ 2 * (L + 1) ≤ 16 * u ^ 2 * S.card :=
      Nat.mul_le_mul_left (16 * u ^ 2) hS
    omega
  · obtain ⟨S, hScard, hAbs⟩ := pathOfCliques_exists_absorber_2L_plus_2 hu1 hL1 hm_L hbag
    refine ⟨S, hScard, ?_, hAbs⟩
    have hL_mul : (2 * u - 1) * L ≤ m - 1 := Nat.mul_div_le (m - 1) (2 * u - 1)
    have h4uL : 4 * u * ((2 * u - 1) * L) < n := by
      have h1 : 4 * u * ((2 * u - 1) * L) ≤ 4 * u * (m - 1) :=
        Nat.mul_le_mul_left (4 * u) hL_mul
      have h2 : 4 * u * (m - 1) < 4 * u * m :=
        Nat.mul_lt_mul_of_pos_left (by omega : m - 1 < m) h4u_pos
      omega
    have h3u : 3 * u ^ 2 ≤ 4 * u * (2 * u - 1) := by
      have h2u : u ≤ 2 * u - 1 := by omega
      have h1 : 4 * u * u ≤ 4 * u * (2 * u - 1) := Nat.mul_le_mul_left (4 * u) h2u
      nlinarith
    have hS_le : S.card ≤ 3 * L := by omega
    calc u ^ 2 * S.card ≤ u ^ 2 * (3 * L) := Nat.mul_le_mul_left (u ^ 2) hS_le
      _ = 3 * u ^ 2 * L := by ring
      _ ≤ 4 * u * (2 * u - 1) * L := Nat.mul_le_mul_right L h3u
      _ = 4 * u * ((2 * u - 1) * L) := by ring
      _ < n := h4uL

end ExactOrder

end SubSqrtToughness
