import Mathlib.Tactic.Ring
import SubSqrtToughness.Defs

/-!
# Comb Path-of-Cliques Sharpness Construction (Proposition 3.3)

Formalization of the comb path-of-cliques family `combGraph` establishing Proposition 3.3 of the
paper:

1. **Construction and attachment separation (`combGraph`, `attachIdx_sep`, `toothNbrSet_disjoint`):**
   Given parameters `u`, `k`, `m`, `dgap`, `L` and bag sizes `bagSize : Fin m → ℕ`, build the
   graph on `CombVert k m bagSize := Sum (Fin k) ((i : Fin m) × Fin (bagSize i))` whose host `H₀`
   consists of `m` clique bags joined completely between consecutive bags, together with an
   independent set `I = {Sum.inl a : a ∈ Fin k}` of `k` comb teeth where tooth `w_a = Sum.inl a`
   is adjacent to slot `0` in bags `a * dgap + j * L` for `j ∈ Fin (2 * u)`.
   Under `k * dgap ≤ L` and `2 * u * L ≤ m`, all `2 * u * k` attachment vertices lie in pairwise
   distinct bags at index distance at least `dgap`, so the neighborhoods `N_G(w_a)` are pairwise
   disjoint of size `2 * u` and every bag contains at most one vertex of `N_G(I)`.
2. **Exact toughness and connectivity (`combGraph_isTough`, `combGraph_cut_card_ge`,
   `combGraph_toothNbrSet_numComponents`, `combGraph_not_isTough_of_gt`):**
   For `u ≥ 1`, `k ≥ 1`, `dgap ≥ 1`, `k * dgap ≤ L`, `2 * u * L ≤ m`, and `∀ i, 4 * u ≤ bagSize i`,
   the graph has exact toughness `τ(G) = u` and exact connectivity `κ(G) = 2 * u`, with separating
   witness `Z = N_G(w_0)` of size `2 * u` leaving `2` connected components.
3. **Multi-path absorber lower bound (`combGraph_multiPathAbsorber_card_ge`,
   `combGraph_absorber_card_ge`):**
   For every tooth `w_a ∈ I`, every multi-path absorber `S` (and hence every simple absorber `S`)
   for `w_a` in `G` satisfies `dgap + 1 ≤ S.card`.
4. **Exact-order `n` instantiation (`combPathOfCliques_sharp`):**
   For integers `u ≥ 2`, `dgap ≥ 2`, and `n ≥ 32 * u ^ 2 * dgap`, setting
   `kcomb := n / (8 * u ^ 2 * dgap + 1)`, proves `n / (16 * u ^ 2 * dgap) ≤ kcomb`, `3 ≤ kcomb`,
   and constructs a graph `G : SimpleGraph (Fin n)` with an independent set `I` of size `kcomb`
   certifying `τ(G) = u`, `κ(G) = 2 * u`, and `dgap + 1 ≤ S.card` for every multi-path (and
   simple) absorber `S` of every `w ∈ I`.
-/

namespace SubSqrtToughness

open SimpleGraph Finset

/-! ## 1. Construction and Attachment Separation -/

section Construction

/-- Vertex type of the comb path-of-cliques graph: `Sum.inl a` is the `a`-th comb tooth in the
independent set `I`, and `Sum.inr ⟨i, s⟩` is slot `s` of clique bag `i` in the host `H₀`. -/
abbrev CombVert (k m : ℕ) (bagSize : Fin m → ℕ) :=
  Sum (Fin k) ((i : Fin m) × Fin (bagSize i))

/-- Equality of host vertices from equality of their bag and slot indices. -/
lemma combHostVert_eq_of_val_eq {m : ℕ} {bagSize : Fin m → ℕ}
    {x y : (i : Fin m) × Fin (bagSize i)}
    (h1 : x.1.val = y.1.val) (h2 : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨i₁, s₁⟩
  rcases y with ⟨i₂, s₂⟩
  have hi : i₁ = i₂ := Fin.ext h1
  subst hi
  have hs : s₁ = s₂ := Fin.ext h2
  subst hs
  rfl

/-- Zero-indexed attachment bag index `a * dgap + j * L` for tooth `a` and leg `j`. -/
def attachIdx (dgap L : ℕ) {k u : ℕ} (a : Fin k) (j : Fin (2 * u)) : ℕ :=
  a.val * dgap + j.val * L

/-- Every attachment bag index is strictly smaller than `m` when `1 ≤ dgap`, `k * dgap ≤ L`, and
`2 * u * L ≤ m`. -/
lemma attachIdx_lt {u k m dgap L : ℕ} (hd : 1 ≤ dgap) (hL : k * dgap ≤ L) (hm : 2 * u * L ≤ m)
    (a : Fin k) (j : Fin (2 * u)) :
    attachIdx dgap L a j < m := by
  dsimp only [attachIdx]
  have ha1 : (a.val + 1) * dgap ≤ k * dgap := Nat.mul_le_mul_right dgap a.isLt
  have ha_eq : a.val * dgap + dgap = (a.val + 1) * dgap := by ring
  have ha_lt : a.val * dgap < L := by omega
  have hj1 : (j.val + 1) * L ≤ 2 * u * L := Nat.mul_le_mul_right L j.isLt
  have hj_eq : j.val * L + L = (j.val + 1) * L := by ring
  omega

/-- Distinct attachment pairs `(a, j) ≠ (a', j')` have bag indices separated by at least `dgap`. -/
lemma attachIdx_sep {u k dgap L : ℕ} (hL : k * dgap ≤ L)
    {a a' : Fin k} {j j' : Fin (2 * u)} (hne : a ≠ a' ∨ j ≠ j') :
    attachIdx dgap L a j + dgap ≤ attachIdx dgap L a' j' ∨
      attachIdx dgap L a' j' + dgap ≤ attachIdx dgap L a j := by
  dsimp only [attachIdx]
  by_cases hj : j.val = j'.val
  · have ha_ne : a.val ≠ a'.val := by
      intro hval
      rcases hne with ha | hjn
      · exact ha (Fin.ext hval)
      · exact hjn (Fin.ext hj)
    rcases Nat.lt_or_gt_of_ne ha_ne with hlt | hgt
    · left
      have hmul : (a.val + 1) * dgap ≤ a'.val * dgap := Nat.mul_le_mul_right dgap hlt
      have heq : a.val * dgap + dgap = (a.val + 1) * dgap := by ring
      rw [hj]
      omega
    · right
      have hmul : (a'.val + 1) * dgap ≤ a.val * dgap := Nat.mul_le_mul_right dgap hgt
      have heq : a'.val * dgap + dgap = (a'.val + 1) * dgap := by ring
      rw [hj]
      omega
  · rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
    · left
      have ha1 : (a.val + 1) * dgap ≤ k * dgap := Nat.mul_le_mul_right dgap a.isLt
      have ha_eq : a.val * dgap + dgap = (a.val + 1) * dgap := by ring
      have hj1 : (j.val + 1) * L ≤ j'.val * L := Nat.mul_le_mul_right L hlt
      have hj_eq : j.val * L + L = (j.val + 1) * L := by ring
      omega
    · right
      have ha1 : (a'.val + 1) * dgap ≤ k * dgap := Nat.mul_le_mul_right dgap a'.isLt
      have ha_eq : a'.val * dgap + dgap = (a'.val + 1) * dgap := by ring
      have hj1 : (j'.val + 1) * L ≤ j.val * L := Nat.mul_le_mul_right L hgt
      have hj_eq : j'.val * L + L = (j'.val + 1) * L := by ring
      omega

/-- Attachment bag index map `(a, j) ↦ a * dgap + j * L` is injective when `1 ≤ dgap` and
`k * dgap ≤ L`. -/
lemma attachIdx_injective {u k dgap L : ℕ} (hd : 1 ≤ dgap) (hL : k * dgap ≤ L)
    {a a' : Fin k} {j j' : Fin (2 * u)}
    (hEq : attachIdx dgap L a j = attachIdx dgap L a' j') :
    a = a' ∧ j = j' := by
  by_contra h
  have hne : a ≠ a' ∨ j ≠ j' := by
    by_cases ha : a = a'
    · exact Or.inr (fun hj => h ⟨ha, hj⟩)
    · exact Or.inl ha
  rcases attachIdx_sep hL hne with h1 | h2 <;> omega

/-- Predicate characterizing host neighbors of tooth `a`: slot `0` in bag `a * dgap + j * L` for
some `j : Fin (2 * u)`. -/
def isToothNbr (u k dgap L : ℕ) {m : ℕ} {bagSize : Fin m → ℕ}
    (a : Fin k) (x : (i : Fin m) × Fin (bagSize i)) : Prop :=
  x.2.val = 0 ∧ ∃ j : Fin (2 * u), x.1.val = attachIdx dgap L a j

/-- Adjacency relation for the comb path-of-cliques graph. -/
def combAdj (u k dgap L : ℕ) {m : ℕ} {bagSize : Fin m → ℕ} :
    CombVert k m bagSize → CombVert k m bagSize → Prop
  | Sum.inl _, Sum.inl _ => False
  | Sum.inl a, Sum.inr x => isToothNbr u k dgap L a x
  | Sum.inr x, Sum.inl a => isToothNbr u k dgap L a x
  | Sum.inr x, Sum.inr y => x ≠ y ∧ x.1.val ≤ y.1.val + 1 ∧ y.1.val ≤ x.1.val + 1

/-- The comb path-of-cliques graph on `CombVert k m bagSize`:
- `Sum.inl a` (`a : Fin k`) form an independent set of comb teeth, each joined to slot `0` in
  bags `a * dgap + j * L` (`0 ≤ j < 2 * u`);
- `Sum.inr x` and `Sum.inr y` are adjacent iff they are distinct and their bag indices differ by
  at most `1`. -/
def combGraph (u k m dgap L : ℕ) (bagSize : Fin m → ℕ) :
    SimpleGraph (CombVert k m bagSize) where
  Adj := combAdj u k dgap L
  symm := ⟨by
    rintro (a | x) (b | y) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by
    rintro (a | x) h
    · exact h
    · exact h.1 rfl⟩

@[simp]
lemma combGraph_adj_inl_inl (u k m dgap L : ℕ) (bagSize : Fin m → ℕ) (a b : Fin k) :
    ¬ (combGraph u k m dgap L bagSize).Adj (Sum.inl a) (Sum.inl b) :=
  id

@[simp]
lemma combGraph_adj_inl_inr (u k m dgap L : ℕ) (bagSize : Fin m → ℕ)
    (a : Fin k) (x : (i : Fin m) × Fin (bagSize i)) :
    (combGraph u k m dgap L bagSize).Adj (Sum.inl a) (Sum.inr x) ↔ isToothNbr u k dgap L a x :=
  Iff.rfl

@[simp]
lemma combGraph_adj_inr_inl (u k m dgap L : ℕ) (bagSize : Fin m → ℕ)
    (x : (i : Fin m) × Fin (bagSize i)) (a : Fin k) :
    (combGraph u k m dgap L bagSize).Adj (Sum.inr x) (Sum.inl a) ↔ isToothNbr u k dgap L a x :=
  Iff.rfl

@[simp]
lemma combGraph_adj_inr_inr (u k m dgap L : ℕ) (bagSize : Fin m → ℕ)
    (x y : (i : Fin m) × Fin (bagSize i)) :
    (combGraph u k m dgap L bagSize).Adj (Sum.inr x) (Sum.inr y) ↔
      x ≠ y ∧ x.1.val ≤ y.1.val + 1 ∧ y.1.val ≤ x.1.val + 1 :=
  Iff.rfl

/-- The `j`-th attachment host vertex `x_{a, j}` of tooth `a`, located at slot `0` of bag
`attachIdx dgap L a j`. -/
def attachVert {u k m dgap L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hd : 1 ≤ dgap) (hL : k * dgap ≤ L) (hm : 2 * u * L ≤ m)
    (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i)
    (a : Fin k) (j : Fin (2 * u)) : (i : Fin m) × Fin (bagSize i) :=
  let idx : Fin m := ⟨attachIdx dgap L a j, attachIdx_lt hd hL hm a j⟩
  ⟨idx, ⟨0, by have := hbag idx; omega⟩⟩

lemma attachVert_eq_iff {u k m dgap L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hd : 1 ≤ dgap) (hL : k * dgap ≤ L) (hm : 2 * u * L ≤ m)
    (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i)
    {a₁ a₂ : Fin k} {j₁ j₂ : Fin (2 * u)}
    (hEq : attachVert hu hd hL hm hbag a₁ j₁ = attachVert hu hd hL hm hbag a₂ j₂) :
    a₁ = a₂ ∧ j₁ = j₂ := by
  have h1 : attachIdx dgap L a₁ j₁ = attachIdx dgap L a₂ j₂ :=
    congrArg (fun x => x.1.val) hEq
  exact attachIdx_injective hd hL h1

/-- The `2 * u`-element neighborhood `N_G(w_a)` of tooth `a` in `combGraph`. -/
def toothNbrSet {u k m dgap L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hd : 1 ≤ dgap) (hL : k * dgap ≤ L) (hm : 2 * u * L ≤ m)
    (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i)
    (a : Fin k) : Finset (CombVert k m bagSize) :=
  Finset.univ.image (fun j : Fin (2 * u) => Sum.inr (attachVert hu hd hL hm hbag a j))

lemma toothNbrSet_card {u k m dgap L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hd : 1 ≤ dgap) (hL : k * dgap ≤ L) (hm : 2 * u * L ≤ m)
    (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i) (a : Fin k) :
    (toothNbrSet hu hd hL hm hbag a).card = 2 * u := by
  dsimp only [toothNbrSet]
  rw [Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ hEq
    exact (attachVert_eq_iff hu hd hL hm hbag (Sum.inr.inj hEq)).2

lemma toothNbrSet_disjoint {u k m dgap L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hd : 1 ≤ dgap) (hL : k * dgap ≤ L) (hm : 2 * u * L ≤ m)
    (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i) {a₁ a₂ : Fin k} (hne : a₁ ≠ a₂) :
    Disjoint (toothNbrSet hu hd hL hm hbag a₁) (toothNbrSet hu hd hL hm hbag a₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rcases Finset.mem_image.mp hv₁ with ⟨j₁, _, rfl⟩
  rcases Finset.mem_image.mp hv₂ with ⟨j₂, _, hEq⟩
  exact hne (attachVert_eq_iff hu hd hL hm hbag (Sum.inr.inj hEq)).1.symm

lemma inl_notMem_toothNbrSet {u k m dgap L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hd : 1 ≤ dgap) (hL : k * dgap ≤ L) (hm : 2 * u * L ≤ m)
    (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i) (a b : Fin k) :
    Sum.inl b ∉ toothNbrSet hu hd hL hm hbag a := by
  simp [toothNbrSet]

lemma adj_inl_iff_mem_toothNbrSet {u k m dgap L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hd : 1 ≤ dgap) (hL : k * dgap ≤ L) (hm : 2 * u * L ≤ m)
    (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i) (a : Fin k) (v : CombVert k m bagSize) :
    (combGraph u k m dgap L bagSize).Adj (Sum.inl a) v ↔ v ∈ toothNbrSet hu hd hL hm hbag a := by
  cases v with
  | inl b =>
    simp [inl_notMem_toothNbrSet]
  | inr x =>
    simp only [combGraph_adj_inl_inr, isToothNbr, toothNbrSet, Finset.mem_image, Finset.mem_univ,
      true_and, Sum.inr.injEq]
    constructor
    · rintro ⟨hx0, j, hxj⟩
      refine ⟨j, combHostVert_eq_of_val_eq ?_ ?_⟩
      · exact hxj.symm
      · exact hx0.symm
    · rintro ⟨j, rfl⟩
      exact ⟨rfl, j, rfl⟩

lemma inr_slot_ne_zero_notMem_toothNbrSet {u k m dgap L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hd : 1 ≤ dgap) (hL : k * dgap ≤ L) (hm : 2 * u * L ≤ m)
    (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i) (a : Fin k)
    (i : Fin m) (s : Fin (bagSize i)) (hs : s.val ≠ 0) :
    Sum.inr ⟨i, s⟩ ∉ toothNbrSet hu hd hL hm hbag a := by
  intro hmem
  rw [← adj_inl_iff_mem_toothNbrSet hu hd hL hm hbag] at hmem
  exact hs hmem.1

/-- The `k`-element independent set `I` of comb teeth in `combGraph`. -/
def combIndepSet (k m : ℕ) (bagSize : Fin m → ℕ) : Finset (CombVert k m bagSize) :=
  Finset.univ.image Sum.inl

lemma combIndepSet_card (k m : ℕ) (bagSize : Fin m → ℕ) :
    (combIndepSet k m bagSize).card = k := by
  dsimp only [combIndepSet]
  rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]

lemma combIndepSet_isIndepSet (u k m dgap L : ℕ) (bagSize : Fin m → ℕ) :
    IsIndepSet (combGraph u k m dgap L bagSize) (combIndepSet k m bagSize) := by
  rw [isIndepSet_iff]
  intro x hx y hy
  rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
  exact combGraph_adj_inl_inl u k m dgap L bagSize a b

end Construction

/-! ## 2. Exact Toughness and Exact Connectivity -/

section ToughnessAndConnectivity

/-- Any two surviving host vertices in bags connected by an interval of occupied bags lie in the
same connected component of `deleteVerts (combGraph u k m dgap L bagSize) Z`. -/
lemma combGraph_reachable_of_interval {u k m dgap L : ℕ} {bagSize : Fin m → ℕ}
    (Z : Finset (CombVert k m bagSize))
    {a b : Fin m} (hab : a.val ≤ b.val)
    (hinter : ∀ t : Fin m, a.val ≤ t.val → t.val ≤ b.val →
      ∃ s : Fin (bagSize t), Sum.inr ⟨t, s⟩ ∉ Z)
    {sa : Fin (bagSize a)} {sb : Fin (bagSize b)}
    (ha : Sum.inr ⟨a, sa⟩ ∉ Z) (hb : Sum.inr ⟨b, sb⟩ ∉ Z) :
    (deleteVerts (combGraph u k m dgap L bagSize) Z).Reachable
      ⟨Sum.inr ⟨a, sa⟩, ha⟩ ⟨Sum.inr ⟨b, sb⟩, hb⟩ := by
  suffices h : ∀ d : ℕ, ∀ (b : Fin m) (sb : Fin (bagSize b)) (hb : Sum.inr ⟨b, sb⟩ ∉ Z),
      b.val = a.val + d →
      (∀ t : Fin m, a.val ≤ t.val → t.val ≤ b.val →
        ∃ s : Fin (bagSize t), Sum.inr ⟨t, s⟩ ∉ Z) →
      (deleteVerts (combGraph u k m dgap L bagSize) Z).Reachable
        ⟨Sum.inr ⟨a, sa⟩, ha⟩ ⟨Sum.inr ⟨b, sb⟩, hb⟩ by
    exact h (b.val - a.val) b sb hb (by omega) hinter
  intro d
  induction d with
  | zero =>
    intro b sb hb hval _
    have hab_eq : a = b := Fin.ext (by omega)
    subst hab_eq
    by_cases hs : sa = sb
    · subst hs
      exact Reachable.refl _
    · apply Adj.reachable
      show (combGraph u k m dgap L bagSize).Adj (Sum.inr ⟨a, sa⟩) (Sum.inr ⟨a, sb⟩)
      refine ⟨?_, Nat.le_succ _, Nat.le_succ _⟩
      intro hEq
      have h2 : sa.val = sb.val := congrArg (fun x => x.2.val) hEq
      exact hs (Fin.ext h2)
  | succ d ih =>
    intro b sb hb hval hinter'
    let b' : Fin m := ⟨a.val + d, by omega⟩
    have hb'_occ : ∃ s' : Fin (bagSize b'), Sum.inr ⟨b', s'⟩ ∉ Z :=
      hinter' b' (by dsimp [b']; omega) (by dsimp [b']; omega)
    rcases hb'_occ with ⟨sb', hsb'⟩
    have hreach1 := ih b' sb' hsb' rfl (fun t ht1 ht2 =>
      hinter' t ht1 (by dsimp [b'] at ht2; omega))
    have hadj : (deleteVerts (combGraph u k m dgap L bagSize) Z).Adj
        ⟨Sum.inr ⟨b', sb'⟩, hsb'⟩ ⟨Sum.inr ⟨b, sb⟩, hb⟩ := by
      show (combGraph u k m dgap L bagSize).Adj (Sum.inr ⟨b', sb'⟩) (Sum.inr ⟨b, sb⟩)
      refine ⟨?_, by dsimp [b']; omega, by dsimp [b']; omega⟩
      intro hEq
      have h1 : b'.val = b.val := congrArg (fun x => x.1.val) hEq
      dsimp [b'] at h1
      omega
    exact hreach1.trans hadj.reachable

/-- In the comb path-of-cliques graph, deleting any vertex cut `Z` satisfies
`u * c(G - Z) ≤ |Z|`. Thus `combGraph` is `u`-tough. -/
theorem combGraph_isTough {u k m dgap L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hk : 1 ≤ k) (hd : 1 ≤ dgap) (hL : k * dgap ≤ L) (hm : 2 * u * L ≤ m)
    (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i) :
    IsTough (combGraph u k m dgap L bagSize) (u : ℝ) := by
  classical
  let G := combGraph u k m dgap L bagSize
  intro Z h2
  change 2 ≤ numComponents (deleteVerts G Z) at h2
  suffices hnat : u * numComponents (deleteVerts G Z) ≤ Z.card by
    exact_mod_cast hnat
  have hm0 : 0 < m := by
    have hL1 : 1 ≤ L := le_trans (Nat.mul_pos hk hd) hL
    have : 1 ≤ 2 * u * L := Nat.mul_pos (by omega) hL1
    omega
  -- Empty (completely deleted) bags `E`.
  let E : Finset (Fin m) :=
    Finset.univ.filter (fun i : Fin m => ∀ s : Fin (bagSize i), Sum.inr ⟨i, s⟩ ∈ Z)
  have hnotE_iff : ∀ i : Fin m, i ∉ E ↔ ∃ s : Fin (bagSize i), Sum.inr ⟨i, s⟩ ∉ Z := by
    intro i
    simp [E]
  -- Host run starts `R`: occupied bags at index `0` or immediately following an empty bag.
  let R : Finset (Fin m) :=
    Finset.univ.filter (fun i : Fin m =>
      i ∉ E ∧ (i.val = 0 ∨ ∃ h : 0 < i.val, (⟨i.val - 1, by omega⟩ : Fin m) ∈ E))
  -- Surviving isolated teeth `Q`: teeth outside `Z` whose entire neighborhood lies in `Z`.
  let Q : Finset (Fin k) :=
    Finset.univ.filter (fun a : Fin k =>
      Sum.inl a ∉ Z ∧ toothNbrSet hu hd hL hm hbag a ⊆ Z)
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
  -- Component upper bound: `numComponents (deleteVerts G Z) ≤ R.card + Q.card`.
  have hrep_exists : ∀ r : {i : Fin m // i ∈ R},
      ∃ s : Fin (bagSize r.1), Sum.inr ⟨r.1, s⟩ ∉ Z := fun r =>
    (hnotE_iff r.1).mp (Finset.mem_filter.mp r.2).2.1
  let rep : {i : Fin m // i ∈ R} → {v : CombVert k m bagSize // v ∉ Z} :=
    fun r => ⟨Sum.inr ⟨r.1, Classical.choose (hrep_exists r)⟩,
      Classical.choose_spec (hrep_exists r)⟩
  let _ : Fintype (deleteVerts G Z).ConnectedComponent := Fintype.ofFinite _
  let φ : Sum {i : Fin m // i ∈ R} {a : Fin k // a ∈ Q} →
      (deleteVerts G Z).ConnectedComponent
    | Sum.inl r => (deleteVerts G Z).connectedComponentMk (rep r)
    | Sum.inr a => (deleteVerts G Z).connectedComponentMk
        ⟨Sum.inl a.1, (Finset.mem_filter.mp a.2).2.1⟩
  have hφ_surj : Function.Surjective φ := by
    intro c
    obtain ⟨⟨v, hvZ⟩, rfl⟩ := c.exists_rep
    cases v with
    | inr x =>
      have hxE : x.1 ∉ E := (hnotE_iff x.1).mpr ⟨x.2, hvZ⟩
      obtain ⟨r, hrR, hrle, hrun⟩ := hexists_run x.1 hxE
      refine ⟨Sum.inl ⟨r, hrR⟩, ?_⟩
      exact ConnectedComponent.sound (combGraph_reachable_of_interval Z hrle
        (fun t ht1 ht2 => (hnotE_iff t).mp (hrun t ht1 ht2))
        (Classical.choose_spec (hrep_exists ⟨r, hrR⟩)) hvZ)
    | inl a =>
      by_cases hsub : toothNbrSet hu hd hL hm hbag a ⊆ Z
      · have haQ : a ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hvZ, hsub⟩
        exact ⟨Sum.inr ⟨a, haQ⟩, rfl⟩
      · obtain ⟨y, hyN, hyZ⟩ := Finset.not_subset.mp hsub
        rcases Finset.mem_image.mp hyN with ⟨j, _, rfl⟩
        let x := attachVert hu hd hL hm hbag a j
        have hxE : x.1 ∉ E := (hnotE_iff x.1).mpr ⟨x.2, hyZ⟩
        obtain ⟨r, hrR, hrle, hrun⟩ := hexists_run x.1 hxE
        have hreach_x : (deleteVerts G Z).Reachable (rep ⟨r, hrR⟩) ⟨Sum.inr x, hyZ⟩ :=
          combGraph_reachable_of_interval Z hrle
            (fun t ht1 ht2 => (hnotE_iff t).mp (hrun t ht1 ht2))
            (Classical.choose_spec (hrep_exists ⟨r, hrR⟩)) hyZ
        have hadj_xa : (deleteVerts G Z).Adj ⟨Sum.inr x, hyZ⟩ ⟨Sum.inl a, hvZ⟩ := by
          exact ((adj_inl_iff_mem_toothNbrSet hu hd hL hm hbag a (Sum.inr x)).mpr hyN).symm
        exact ⟨Sum.inl ⟨r, hrR⟩, ConnectedComponent.sound (hreach_x.trans hadj_xa.reachable)⟩
  have hc_le : numComponents (deleteVerts G Z) ≤ R.card + Q.card := by
    rw [numComponents_eq_fintype_card]
    calc Fintype.card (deleteVerts G Z).ConnectedComponent
        ≤ Fintype.card (Sum {i : Fin m // i ∈ R} {a : Fin k // a ∈ Q}) :=
          Fintype.card_le_of_surjective φ hφ_surj
      _ = R.card + Q.card := by simp
  -- Run-start count vs empty bags: `R.card - 1 ≤ E.card`.
  let Rpos : Finset (Fin m) := R.filter (fun r => 0 < r.val)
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
    simpa using Fintype.card_le_of_injective f hf_inj
  have hR_minus_le_E : R.card - 1 ≤ E.card := by omega
  -- Disjoint charging inside `Z`:
  -- non-zero slots of empty bags (`≥ 4u - 1` per bag) and slot-`0` neighborhoods of `Q` (`2u` each).
  let nzBagVerts : Fin m → Finset (CombVert k m bagSize) := fun i =>
    (Finset.univ.filter (fun s : Fin (bagSize i) => s.val ≠ 0)).image (fun s => Sum.inr ⟨i, s⟩)
  have hnz_sub : E.biUnion nzBagVerts ⊆ Z := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨i, hiE, hvi⟩
    rcases Finset.mem_image.mp hvi with ⟨s, _, rfl⟩
    exact (Finset.mem_filter.mp hiE).2 s
  have hnz_disj : (E : Set (Fin m)).PairwiseDisjoint nzBagVerts := by
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨s₁, _, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨s₂, _, hEq⟩
    have h1 : i₂ = i₁ := congrArg (fun x => x.1) (Sum.inr.inj hEq)
    exact hne h1.symm
  have hnz_card : ∀ i : Fin m, 4 * u - 1 ≤ (nzBagVerts i).card := by
    intro i
    dsimp only [nzBagVerts]
    rw [Finset.card_image_of_injective]
    · have h0lt : 0 < bagSize i := by have := hbag i; omega
      have hfilt : Finset.univ.filter (fun s : Fin (bagSize i) => s.val ≠ 0) =
          Finset.univ.erase ⟨0, h0lt⟩ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact ⟨fun h heq => h (congrArg Fin.val heq), fun h hval => h (Fin.ext hval)⟩
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have := hbag i
      omega
    · intro s₁ s₂ hEq
      exact Fin.ext (congrArg (fun x => x.2.val) (Sum.inr.inj hEq))
  have hQ_sub : Q.biUnion (toothNbrSet hu hd hL hm hbag) ⊆ Z := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨a, haQ, hva⟩
    exact (Finset.mem_filter.mp haQ).2.2 hva
  have hQ_disj : (Q : Set (Fin k)).PairwiseDisjoint (toothNbrSet hu hd hL hm hbag) := by
    intro a₁ _ a₂ _ hne
    exact toothNbrSet_disjoint hu hd hL hm hbag hne
  have hEQ_disj : Disjoint (E.biUnion nzBagVerts) (Q.biUnion (toothNbrSet hu hd hL hm hbag)) := by
    rw [Finset.disjoint_left]
    intro v hvE hvQ
    rcases Finset.mem_biUnion.mp hvE with ⟨i, _, hvi⟩
    rcases Finset.mem_image.mp hvi with ⟨s, hs, rfl⟩
    rcases Finset.mem_biUnion.mp hvQ with ⟨a, _, hva⟩
    exact inr_slot_ne_zero_notMem_toothNbrSet hu hd hL hm hbag a i s
      (Finset.mem_filter.mp hs).2 hva
  have hcharge : (4 * u - 1) * E.card + 2 * u * Q.card ≤ Z.card := by
    have hE_sum : (4 * u - 1) * E.card ≤ (E.biUnion nzBagVerts).card := by
      rw [Finset.card_biUnion hnz_disj]
      calc (4 * u - 1) * E.card
          = ∑ _i ∈ E, (4 * u - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ E, (nzBagVerts i).card := Finset.sum_le_sum (fun i _ => hnz_card i)
    have hQ_sum : 2 * u * Q.card = (Q.biUnion (toothNbrSet hu hd hL hm hbag)).card := by
      rw [Finset.card_biUnion hQ_disj]
      calc 2 * u * Q.card
          = ∑ _a ∈ Q, 2 * u := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ a ∈ Q, (toothNbrSet hu hd hL hm hbag a).card :=
            Finset.sum_congr rfl (fun a _ => (toothNbrSet_card hu hd hL hm hbag a).symm)
    calc (4 * u - 1) * E.card + 2 * u * Q.card
        ≤ (E.biUnion nzBagVerts).card + (Q.biUnion (toothNbrSet hu hd hL hm hbag)).card :=
          Nat.add_le_add hE_sum (le_of_eq hQ_sum)
      _ = (E.biUnion nzBagVerts ∪ Q.biUnion (toothNbrSet hu hd hL hm hbag)).card :=
          (Finset.card_union_of_disjoint hEQ_disj).symm
      _ ≤ Z.card := Finset.card_le_card (Finset.union_subset hnz_sub hQ_sub)
  -- Finish by the three cases `R.card = 0`, `R.card = 1`, `R.card ≥ 2`.
  have hRQ_bound : u * (R.card + Q.card) ≤ (4 * u - 1) * E.card + 2 * u * Q.card := by
    by_cases hR0 : R.card = 0
    · rw [hR0, zero_add]
      have hQle : u * Q.card ≤ 2 * u * Q.card := by nlinarith
      omega
    · by_cases hR1 : R.card = 1
      · have hQ1 : 1 ≤ Q.card := by omega
        rw [hR1]
        have hstep : u * (1 + Q.card) ≤ 2 * u * Q.card := by nlinarith
        omega
      · have hR2 : 2 ≤ R.card := by omega
        have hRmul : u * R.card ≤ (4 * u - 1) * (R.card - 1) := by
          have h1 : (4 * u - 1) + 1 = 4 * u := by omega
          have h2 : (R.card - 1) + 1 = R.card := by omega
          nlinarith
        have hEstep : (4 * u - 1) * (R.card - 1) ≤ (4 * u - 1) * E.card :=
          Nat.mul_le_mul_left (4 * u - 1) hR_minus_le_E
        have hQstep : u * Q.card ≤ 2 * u * Q.card := by nlinarith
        nlinarith
  exact le_trans (Nat.mul_le_mul_left u hc_le) (le_trans hRQ_bound hcharge)

/-- Every vertex cut of `combGraph` has size at least `2 * u` (giving `κ(G) ≥ 2 * u`). -/
lemma combGraph_cut_card_ge {u k m dgap L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hk : 1 ≤ k) (hd : 1 ≤ dgap) (hL : k * dgap ≤ L) (hm : 2 * u * L ≤ m)
    (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i)
    {Z : Finset (CombVert k m bagSize)}
    (h2 : 2 ≤ numComponents (deleteVerts (combGraph u k m dgap L bagSize) Z)) :
    2 * u ≤ Z.card := by
  have ht := combGraph_isTough hu hk hd hL hm hbag Z h2
  have hc2 : (2 : ℝ) ≤ (numComponents (deleteVerts (combGraph u k m dgap L bagSize) Z) : ℝ) := by
    exact_mod_cast h2
  have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
  have hR : ((2 * u : ℕ) : ℝ) ≤ (Z.card : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast hR

/-- Deleting the `2 * u` neighbors of tooth `0` leaves exactly `2` connected components:
`{Sum.inl 0}` and the connected remainder (the host together with all other teeth). -/
lemma combGraph_toothNbrSet_numComponents {u k m dgap L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hk : 1 ≤ k) (hd : 1 ≤ dgap) (hL : k * dgap ≤ L) (hm : 2 * u * L ≤ m)
    (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i) :
    numComponents
      (deleteVerts (combGraph u k m dgap L bagSize)
        (toothNbrSet hu hd hL hm hbag ⟨0, hk⟩)) = 2 := by
  classical
  let G := combGraph u k m dgap L bagSize
  let a₀ : Fin k := ⟨0, hk⟩
  let Z := toothNbrSet hu hd hL hm hbag a₀
  have hm0 : 0 < m := by
    have hL1 : 1 ≤ L := le_trans (Nat.mul_pos hk hd) hL
    have : 1 ≤ 2 * u * L := Nat.mul_pos (by omega) hL1
    omega
  let i₀ : Fin m := ⟨0, hm0⟩
  have h1_lt : ∀ i : Fin m, 1 < bagSize i := fun i => by have := hbag i; omega
  have hsurv1 : ∀ i : Fin m, Sum.inr ⟨i, ⟨1, h1_lt i⟩⟩ ∉ Z := fun i =>
    inr_slot_ne_zero_notMem_toothNbrSet hu hd hL hm hbag a₀ i ⟨1, h1_lt i⟩ Nat.one_ne_zero
  have ha₀Z : Sum.inl a₀ ∉ Z := inl_notMem_toothNbrSet hu hd hL hm hbag a₀ a₀
  let w₀ : {v : CombVert k m bagSize // v ∉ Z} := ⟨Sum.inl a₀, ha₀Z⟩
  let v₀ : {v : CombVert k m bagSize // v ∉ Z} :=
    ⟨Sum.inr ⟨i₀, ⟨1, h1_lt i₀⟩⟩, hsurv1 i₀⟩
  have hhost_reach : ∀ (x : (i : Fin m) × Fin (bagSize i)) (hx : Sum.inr x ∉ Z),
      (deleteVerts G Z).Reachable v₀ ⟨Sum.inr x, hx⟩ := by
    intro x hx
    exact combGraph_reachable_of_interval Z (Nat.zero_le x.1.val)
      (fun t _ _ => ⟨⟨1, h1_lt t⟩, hsurv1 t⟩) (hsurv1 i₀) hx
  have hcomp_ne : (deleteVerts G Z).connectedComponentMk w₀ ≠
      (deleteVerts G Z).connectedComponentMk v₀ := by
    intro hEq
    have hreach : (deleteVerts G Z).Reachable w₀ v₀ := ConnectedComponent.exact hEq
    have hne : w₀ ≠ v₀ := by
      intro h
      have hval : (Sum.inl a₀ : CombVert k m bagSize) = Sum.inr ⟨i₀, ⟨1, h1_lt i₀⟩⟩ :=
        congrArg Subtype.val h
      cases hval
    obtain ⟨z, hz⟩ := hreach.nonempty_neighborSet_left hne
    have hzZ : z.1 ∈ Z := (adj_inl_iff_mem_toothNbrSet hu hd hL hm hbag a₀ z.1).mp hz
    exact z.2 hzZ
  let φ : Bool → (deleteVerts G Z).ConnectedComponent :=
    fun b => if b then (deleteVerts G Z).connectedComponentMk w₀
             else (deleteVerts G Z).connectedComponentMk v₀
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro b₁ b₂ hab
      cases b₁ <;> cases b₂
      · rfl
      · exact (hcomp_ne hab.symm).elim
      · exact (hcomp_ne hab).elim
      · rfl
    · intro c
      obtain ⟨⟨v, hvZ⟩, rfl⟩ := c.exists_rep
      cases v with
      | inr x =>
        exact ⟨false, ConnectedComponent.sound (hhost_reach x hvZ)⟩
      | inl a =>
        by_cases ha : a = a₀
        · subst ha
          exact ⟨true, rfl⟩
        · refine ⟨false, ?_⟩
          let j₀ : Fin (2 * u) := ⟨0, by omega⟩
          let x := attachVert hu hd hL hm hbag a j₀
          have hxN : Sum.inr x ∈ toothNbrSet hu hd hL hm hbag a :=
            Finset.mem_image.mpr ⟨j₀, Finset.mem_univ j₀, rfl⟩
          have hxZ : Sum.inr x ∉ Z :=
            Finset.disjoint_left.mp (toothNbrSet_disjoint hu hd hL hm hbag ha) hxN
          have hadj : (deleteVerts G Z).Adj ⟨Sum.inr x, hxZ⟩ ⟨Sum.inl a, hvZ⟩ :=
            ((adj_inl_iff_mem_toothNbrSet hu hd hL hm hbag a (Sum.inr x)).mpr hxN).symm
          exact ConnectedComponent.sound ((hhost_reach x hxZ).trans hadj.reachable)
  let e : Bool ≃ (deleteVerts G Z).ConnectedComponent := Equiv.ofBijective φ hφ_bij
  rw [numComponents, ← Nat.card_congr e]
  simp

/-- No toughness strictly greater than `u` holds for `combGraph`. -/
theorem combGraph_not_isTough_of_gt {u k m dgap L : ℕ} {bagSize : Fin m → ℕ}
    (hu : 1 ≤ u) (hk : 1 ≤ k) (hd : 1 ≤ dgap) (hL : k * dgap ≤ L) (hm : 2 * u * L ≤ m)
    (hbag : ∀ i : Fin m, 4 * u ≤ bagSize i)
    {t : ℝ} (ht : (u : ℝ) < t) :
    ¬ IsTough (combGraph u k m dgap L bagSize) t := by
  intro hT
  let Z := toothNbrSet hu hd hL hm hbag ⟨0, hk⟩
  have hc : numComponents (deleteVerts (combGraph u k m dgap L bagSize) Z) = 2 :=
    combGraph_toothNbrSet_numComponents hu hk hd hL hm hbag
  have hle := hT Z (by omega)
  rw [hc, toothNbrSet_card hu hd hL hm hbag] at hle
  push_cast at hle
  linarith

end ToughnessAndConnectivity

/-! ## 3. Multi-Path Absorber Lower Bound (`dgap + 1 ≤ S.card`) -/

section MultiPathAbsorberLowerBound

/-- Bag index of a vertex in `CombVert` (sending comb teeth to `0`). -/
def combBagIdx {k m : ℕ} {bagSize : Fin m → ℕ} : CombVert k m bagSize → ℕ
  | Sum.inl _ => 0
  | Sum.inr x => x.1.val

/-- Splitting a simple path at an internal vertex `w` yields distinct neighbors `x ≠ y` of `w`
together with subwalks from the path endpoints to `x` and `y` avoiding `w`. -/
lemma Walk.split_at_internal {V : Type*} {G : SimpleGraph V}
    {a b w : V} {p : G.Walk a b} (hp : p.IsPath)
    (hw : w ∈ p.support) (hwa : w ≠ a) (hwb : w ≠ b) :
    ∃ (x y : V) (q₁ : G.Walk a x) (q₂ : G.Walk y b),
      x ≠ y ∧ G.Adj w x ∧ G.Adj w y ∧
      w ∉ q₁.support ∧ (∀ z ∈ q₁.support, z ∈ p.support) ∧
      w ∉ q₂.support ∧ (∀ z ∈ q₂.support, z ∈ p.support) := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact (hwa hw).elim
  | @cons u v c huv r ih =>
    have hnodup := List.nodup_cons.mp hp.support_nodup
    have hr : r.IsPath := Walk.IsPath.mk' hnodup.2
    have hu_not_r : u ∉ r.support := hnodup.1
    have hwr : w ∈ r.support := by
      simp only [Walk.support_cons, List.mem_cons] at hw
      exact hw.resolve_left hwa
    by_cases hwv : w = v
    · subst hwv
      cases r with
      | nil => exact (hwb rfl).elim
      | @cons _ v' _ hwv' r' =>
        have hr'nodup := List.nodup_cons.mp hr.support_nodup
        refine ⟨u, v', Walk.nil, r', ?_, huv.symm, hwv', ?_, ?_, hr'nodup.1, ?_⟩
        · intro hEq
          subst hEq
          exact hu_not_r (List.mem_cons_of_mem w (Walk.start_mem_support r'))
        · simp [hwa]
        · intro z hz
          simp only [Walk.support_nil, List.mem_singleton] at hz
          subst hz
          exact List.mem_cons_self
        · intro z hz
          exact List.mem_cons_of_mem u (List.mem_cons_of_mem w hz)
    · obtain ⟨x, y, q₁, q₂, hxy, hwx, hwy, hq₁w, hq₁sub, hq₂w, hq₂sub⟩ :=
        ih hr hwr hwv hwb
      refine ⟨x, y, Walk.cons huv q₁, q₂, hxy, hwx, hwy, ?_, ?_, hq₂w, ?_⟩
      · simp [Walk.support_cons, hwa, hq₁w]
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz ⊢
        exact hz.imp_right (hq₁sub z)
      · intro z hz
        exact List.mem_cons_of_mem u (hq₂sub z hz)

/-- Predicate asserting that a vertex of `combGraph` lies in the host `H₀`. -/
def isCombHost {k m : ℕ} {bagSize : Fin m → ℕ} : CombVert k m bagSize → Prop
  | Sum.inl _ => False
  | Sum.inr _ => True

/-- Predicate asserting that a vertex of `combGraph` lies in `N_G(I)` (i.e., is adjacent to some
comb tooth). -/
def isCombHostNbr (u k m dgap L : ℕ) (bagSize : Fin m → ℕ)
    (v : CombVert k m bagSize) : Prop :=
  ∃ a : Fin k, (combGraph u k m dgap L bagSize).Adj (Sum.inl a) v

/-- Stopping a walk from a host vertex to a vertex in `N_G(I)` at the first vertex in `N_G(I)`
yields a prefix walk staying entirely inside the host `H₀`. -/
lemma combGraph_walk_prefix_until_hostNbr {u k m dgap L : ℕ} {bagSize : Fin m → ℕ}
    {v y : CombVert k m bagSize} (r : (combGraph u k m dgap L bagSize).Walk v y)
    (hv : isCombHost v) (hy : isCombHostNbr u k m dgap L bagSize y) :
    ∃ (z : CombVert k m bagSize) (q : (combGraph u k m dgap L bagSize).Walk v z),
      isCombHostNbr u k m dgap L bagSize z ∧
      (∀ t ∈ q.support, t ∈ r.support) ∧
      (∀ t ∈ q.support, isCombHost t) := by
  induction r with
  | @nil v =>
    refine ⟨v, Walk.nil, hy, fun _ ht => ht, ?_⟩
    intro t ht
    simp only [Walk.support_nil, List.mem_singleton] at ht
    exact ht ▸ hv
  | @cons v₁ v₂ c h12 r' ih =>
    by_cases hv₁ : isCombHostNbr u k m dgap L bagSize v₁
    · refine ⟨v₁, Walk.nil, hv₁, ?_, ?_⟩
      · intro t ht
        simp only [Walk.support_nil, List.mem_singleton] at ht
        exact ht ▸ List.mem_cons_self
      · intro t ht
        simp only [Walk.support_nil, List.mem_singleton] at ht
        exact ht ▸ hv
    · have hv₂ : isCombHost v₂ := by
        cases v₂ with
        | inr _ => trivial
        | inl a => exact (hv₁ ⟨a, h12.symm⟩).elim
      obtain ⟨z, q', hz, hq'sub, hq'host⟩ := ih hv₂ hy
      refine ⟨z, Walk.cons h12 q', hz, ?_, ?_⟩
      · intro t ht
        simp only [Walk.support_cons, List.mem_cons] at ht ⊢
        exact ht.imp_right (hq'sub t)
      · intro t ht
        simp only [Walk.support_cons, List.mem_cons] at ht
        rcases ht with rfl | ht'
        · exact hv
        · exact hq'host t ht'

/-- Discrete intermediate value theorem for host walks in `combGraph`: a walk staying inside the
host `H₀` visits every bag index between the bag indices of its endpoints. -/
lemma combGraph_walk_hits_between_ends {u k m dgap L : ℕ} {bagSize : Fin m → ℕ}
    {a b : CombVert k m bagSize} (p : (combGraph u k m dgap L bagSize).Walk a b)
    (hhost : ∀ t ∈ p.support, isCombHost t)
    {idx : ℕ} (hlo : min (combBagIdx a) (combBagIdx b) ≤ idx)
    (hhi : idx ≤ max (combBagIdx a) (combBagIdx b)) :
    ∃ t ∈ p.support, combBagIdx t = idx := by
  induction p with
  | @nil v =>
    refine ⟨v, by simp, ?_⟩
    simp only [min_self, max_self] at hlo hhi
    omega
  | @cons x y c hxy q ih =>
    have hx_host : isCombHost x := hhost x List.mem_cons_self
    have hq_host : ∀ t ∈ q.support, isCombHost t :=
      fun t ht => hhost t (List.mem_cons_of_mem x ht)
    have hy_host : isCombHost y := hq_host y (Walk.start_mem_support q)
    have hstep : combBagIdx x ≤ combBagIdx y + 1 ∧ combBagIdx y ≤ combBagIdx x + 1 := by
      cases x with
      | inl _ => exact hx_host.elim
      | inr x₀ =>
        cases y with
        | inl _ => exact hy_host.elim
        | inr y₀ => exact ⟨hxy.2.1, hxy.2.2⟩
    by_cases hkx : idx = combBagIdx x
    · exact ⟨x, List.mem_cons_self, hkx.symm⟩
    · have hlo' : min (combBagIdx y) (combBagIdx c) ≤ idx := by omega
      have hhi' : idx ≤ max (combBagIdx y) (combBagIdx c) := by omega
      obtain ⟨t, ht, hti⟩ := ih hq_host hlo' hhi'
      exact ⟨t, List.mem_cons_of_mem x ht, hti⟩

/-- Every multi-path absorber `S` for any comb tooth `w_a = Sum.inl a` in `combGraph` satisfies
`dgap + 1 ≤ S.card`. -/
theorem combGraph_multiPathAbsorber_card_ge {u k m dgap L : ℕ} {bagSize : Fin m → ℕ}
    (hd : 1 ≤ dgap) (hL : k * dgap ≤ L)
    (a : Fin k) {S : Finset (CombVert k m bagSize)}
    (hAbs : MultiPathAbsorber (combGraph u k m dgap L bagSize) (Sum.inl a) S) :
    dgap + 1 ≤ S.card := by
  classical
  let G := combGraph u k m dgap L bagSize
  rcases hAbs with ⟨hwaS, parts, _, _, hbase, habs⟩
  obtain ⟨p, hp, hwp⟩ := (habs (Sum.inl a)).mp (Or.inl rfl)
  have hsrcS : p.src ∈ S := (hbase p.src).mpr ⟨p, hp, p.base.start_mem_support⟩
  have hdstS : p.dst ∈ S := (hbase p.dst).mpr ⟨p, hp, p.base.end_mem_support⟩
  have hw_ne_src : Sum.inl a ≠ p.src := fun h => hwaS (h ▸ hsrcS)
  have hw_ne_dst : Sum.inl a ≠ p.dst := fun h => hwaS (h ▸ hdstS)
  obtain ⟨x, y, q₁, q₂, hxy, hwx, hwy, hq₁w, hq₁sub, hq₂w, hq₂sub⟩ :=
    Walk.split_at_internal p.abs_isPath hwp hw_ne_src hw_ne_dst
  -- Build a walk in `G[S]` joining the two distinct neighbors `x` and `y` of `Sum.inl a`.
  let walkXY : G.Walk x y := (q₁.reverse.append p.base).append q₂.reverse
  have hwalkXY_sub : ∀ t ∈ walkXY.support, t ∈ S := by
    intro t ht
    rw [Walk.mem_support_append_iff] at ht
    rcases ht with ht12 | ht3
    · rw [Walk.mem_support_append_iff] at ht12
      rcases ht12 with htq₁ | htb
      · rw [Walk.support_reverse, List.mem_reverse] at htq₁
        have htabs : t ∈ p.abs.support := hq₁sub t htq₁
        have hne : t ≠ Sum.inl a := fun h => hq₁w (h ▸ htq₁)
        exact ((habs t).mpr ⟨p, hp, htabs⟩).resolve_left hne
      · exact (hbase t).mpr ⟨p, hp, htb⟩
    · rw [Walk.support_reverse, List.mem_reverse] at ht3
      have htabs : t ∈ p.abs.support := hq₂sub t ht3
      have hne : t ≠ Sum.inl a := fun h => hq₂w (h ▸ ht3)
      exact ((habs t).mpr ⟨p, hp, htabs⟩).resolve_left hne
  -- Shorten `walkXY` to a simple path `Q` inside `G[S]`.
  let Q : G.Walk x y := walkXY.bypass
  have hQ_path : Q.IsPath := walkXY.bypass_isPath
  have hQ_sub : ∀ t ∈ Q.support, t ∈ S :=
    fun t ht => hwalkXY_sub t (Walk.support_bypass_subset_support walkXY ht)
  -- Peel off the first edge of `Q`; its second vertex must lie in `H₀`.
  cases hQeq : Q with
  | nil => exact (hxy rfl).elim
  | @cons _ v _ hxv r =>
    have hQnodup : (x :: r.support).Nodup := by
      have hnd := hQ_path.support_nodup
      rw [hQeq] at hnd
      exact hnd
    have hx_not_r : x ∉ r.support := (List.nodup_cons.mp hQnodup).1
    have hr_sub : ∀ t ∈ r.support, t ∈ S := by
      intro t ht
      apply hQ_sub t
      rw [hQeq]
      exact List.mem_cons_of_mem x ht
    have hx_host : isCombHost x := by
      cases x with
      | inl _ => exact hwx.elim
      | inr _ => trivial
    have hv_host : isCombHost v := by
      cases v with
      | inr _ => trivial
      | inl a' =>
        have hvS : Sum.inl a' ∈ S := hr_sub (Sum.inl a') (Walk.start_mem_support r)
        cases x with
        | inl _ => exact hwx.elim
        | inr x₀ =>
          rcases hwx with ⟨_, j, hxj⟩
          rcases hxv with ⟨_, j', hxj'⟩
          have ha_eq : a = a' := (attachIdx_injective hd hL (hxj.symm.trans hxj')).1
          exact (hwaS (ha_eq ▸ hvS)).elim
    -- Stop `r` at the first vertex `z ∈ N_G(I)`; then `q := Walk.cons hxv q'` stays in `H₀`.
    obtain ⟨z, q', hzNbr, hq'sub, hq'host⟩ :=
      combGraph_walk_prefix_until_hostNbr r hv_host ⟨a, hwy⟩
    let q : G.Walk x z := Walk.cons hxv q'
    have hq_sub : ∀ t ∈ q.support, t ∈ S := by
      intro t ht
      simp only [q, Walk.support_cons, List.mem_cons] at ht
      rcases ht with rfl | ht'
      · exact hQ_sub t (Walk.start_mem_support Q)
      · exact hr_sub t (hq'sub t ht')
    have hq_host : ∀ t ∈ q.support, isCombHost t := by
      intro t ht
      simp only [q, Walk.support_cons, List.mem_cons] at ht
      rcases ht with rfl | ht'
      · exact hx_host
      · exact hq'host t ht'
    have hxz : x ≠ z := by
      intro hEq
      exact hx_not_r (hEq ▸ hq'sub z (Walk.end_mem_support q'))
    -- `x` and `z` are distinct vertices of `N_G(I)`, so their bag indices differ by ≥ `dgap`.
    cases x with
    | inl _ => exact hwx.elim
    | inr x₀ =>
      rcases hzNbr with ⟨a', hzAdj⟩
      cases z with
      | inl _ => exact hzAdj.elim
      | inr z₀ =>
        rcases hwx with ⟨hx0, jx, hxj⟩
        rcases hzAdj with ⟨hz0, jz, hzj⟩
        have hne_pair : a ≠ a' ∨ jx ≠ jz := by
          by_contra h
          have ha_eq : a = a' := by
            by_contra hne
            exact h (Or.inl hne)
          have hj_eq : jx = jz := by
            by_contra hne
            exact h (Or.inr hne)
          subst ha_eq
          subst hj_eq
          exact hxz (congrArg Sum.inr (combHostVert_eq_of_val_eq
            (hxj.trans hzj.symm) (hx0.trans hz0.symm)))
        let lo := min x₀.1.val z₀.1.val
        let hi := max x₀.1.val z₀.1.val
        have hgap : lo + dgap ≤ hi := by
          dsimp only [lo, hi]
          rcases attachIdx_sep hL hne_pair with h1 | h2
          · rw [← hxj, ← hzj] at h1
            omega
          · rw [← hxj, ← hzj] at h2
            omega
        have hIcc_sub : Finset.Icc lo hi ⊆ S.image combBagIdx := by
          intro idx hidx
          rcases Finset.mem_Icc.mp hidx with ⟨h1, h2⟩
          obtain ⟨t, htq, hti⟩ := combGraph_walk_hits_between_ends q hq_host h1 h2
          exact Finset.mem_image.mpr ⟨t, hq_sub t htq, hti⟩
        calc dgap + 1 ≤ hi + 1 - lo := by omega
          _ = (Finset.Icc lo hi).card := (Nat.card_Icc lo hi).symm
          _ ≤ (S.image combBagIdx).card := Finset.card_le_card hIcc_sub
          _ ≤ S.card := Finset.card_image_le

/-- Corollary: every simple absorber `S` for any comb tooth `w_a` satisfies `dgap + 1 ≤ S.card`. -/
theorem combGraph_absorber_card_ge {u k m dgap L : ℕ} {bagSize : Fin m → ℕ}
    (hd : 1 ≤ dgap) (hL : k * dgap ≤ L)
    (a : Fin k) {S : Finset (CombVert k m bagSize)}
    (hAbs : Absorber (combGraph u k m dgap L bagSize) (Sum.inl a) S) :
    dgap + 1 ≤ S.card :=
  combGraph_multiPathAbsorber_card_ge hd hL a hAbs.toMultiPathAbsorber

end MultiPathAbsorberLowerBound

/-! ## 4. Exact-Order `n` Instantiation (Proposition 3.3) -/

section ExactOrder

/-- Bag-size profile achieving exact order `n` with `k` comb teeth: the first `m - 1` bags have
size `4 * u`, and the final bag absorbs the remainder `(n - k) - 4 * u * (m - 1)`. -/
def combBagSize (u k m n : ℕ) : Fin m → ℕ :=
  fun i => if i.val + 1 < m then 4 * u else (n - k) - 4 * u * (m - 1)

lemma combBagSize_ge {u k m n : ℕ} (hm1 : 1 ≤ m) (hmn : 4 * u * m ≤ n - k) :
    ∀ i : Fin m, 4 * u ≤ combBagSize u k m n i := by
  intro i
  dsimp only [combBagSize]
  split_ifs
  · exact le_rfl
  · have hmul : 4 * u * (m - 1) + 4 * u = 4 * u * m := by
      calc 4 * u * (m - 1) + 4 * u = 4 * u * ((m - 1) + 1) := by ring
        _ = 4 * u * m := by rw [Nat.sub_add_cancel hm1]
    omega

lemma combVert_card {u k m n : ℕ} (hm1 : 1 ≤ m) (hkn : k ≤ n) (hmn : 4 * u * m ≤ n - k) :
    Fintype.card (CombVert k m (combBagSize u k m n)) = n := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  let last : Fin m := ⟨m - 1, by omega⟩
  have hsplit : ∑ i : Fin m, combBagSize u k m n i =
      combBagSize u k m n last + ∑ i ∈ Finset.univ.erase last, combBagSize u k m n i :=
    (Finset.add_sum_erase Finset.univ (combBagSize u k m n) (Finset.mem_univ last)).symm
  have hlast : combBagSize u k m n last = (n - k) - 4 * u * (m - 1) := by
    dsimp only [combBagSize, last]
    rw [if_neg (by omega)]
  have hrest : ∀ i ∈ Finset.univ.erase last, combBagSize u k m n i = 4 * u := by
    intro i hi
    have hne : i ≠ last := (Finset.mem_erase.mp hi).1
    have hval_ne : i.val ≠ m - 1 := fun h => hne (Fin.ext h)
    dsimp only [combBagSize]
    rw [if_pos (by omega)]
  have hsum_rest : ∑ i ∈ Finset.univ.erase last, combBagSize u k m n i = 4 * u * (m - 1) := by
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hmul_le : 4 * u * (m - 1) ≤ n - k :=
    le_trans (Nat.mul_le_mul_left (4 * u) (Nat.sub_le m 1)) hmn
  rw [hsplit, hlast, hsum_rest]
  omega

/-- Transport a simple graph along a vertex equivalence. -/
def transportGraph {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) : SimpleGraph W where
  Adj x y := G.Adj (e.symm x) (e.symm y)
  symm := ⟨fun _ _ h => SimpleGraph.Adj.symm h⟩
  loopless := ⟨fun x h => G.loopless.irrefl (e.symm x) h⟩

/-- The canonical graph isomorphism between `G` and `transportGraph G e`. -/
def transportGraphIso {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g transportGraph G e where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
    simp

/-- A graph isomorphism induces a graph isomorphism between vertex-deleted subgraphs. -/
def deleteVertsIsoOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) (S : Finset V) :
    deleteVerts G S ≃g deleteVerts H (S.map iso.toEquiv.toEmbedding) where
  toEquiv :=
    { toFun := fun v => ⟨iso v.1, by
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨x, hx, hfx⟩
        exact v.2 (iso.injective hfx ▸ hx)⟩
      invFun := fun w => ⟨iso.symm w.1, by
        intro hmem
        exact w.2 (Finset.mem_map.mpr ⟨iso.symm w.1, hmem, iso.apply_symm_apply w.1⟩)⟩
      left_inv := fun v => Subtype.ext (iso.symm_apply_apply v.1)
      right_inv := fun w => Subtype.ext (iso.apply_symm_apply w.1) }
  map_rel_iff' := fun {_ _} => iso.map_rel_iff

/-- **Proposition 3.3 (Comb path-of-cliques sharpness):**
For integers `u ≥ 2`, `dgap ≥ 2`, and `n ≥ 32 * u ^ 2 * dgap`, setting
`kcomb := n / (8 * u ^ 2 * dgap + 1)`, we have `n / (16 * u ^ 2 * dgap) ≤ kcomb` and `3 ≤ kcomb`
(hence `1 ≤ kcomb`), and there exists a graph `G : SimpleGraph (Fin n)` containing an independent
set `I` of size `kcomb` such that:
1. `G` has exact toughness `τ(G) = u` (`IsTough G u`, `∀ t > u, ¬ IsTough G t`, witnessed by a cut
   `Z` of size `2 * u` leaving `2` connected components) and exact connectivity `κ(G) = 2 * u`
   (`G ≠ ⊤`, every cut has size `≥ 2 * u`, `IsKConnected G (2 * u)`, `¬ IsKConnected G (2 * u + 1)`);
2. for every `w ∈ I`, every multi-path absorber `S` (and in particular every simple absorber `S`)
   for `w` in `G` satisfies `dgap + 1 ≤ S.card`. -/
theorem combPathOfCliques_sharp {u dgap n : ℕ}
    (hu : 2 ≤ u) (hd : 2 ≤ dgap) (hn : 32 * u ^ 2 * dgap ≤ n) :
    let kcomb : ℕ := n / (8 * u ^ 2 * dgap + 1)
    (n : ℝ) / (16 * (u : ℝ) ^ 2 * (dgap : ℝ)) ≤ (kcomb : ℝ) ∧
    3 ≤ kcomb ∧
    ∃ (G : SimpleGraph (Fin n)) (I : Finset (Fin n)),
      IsIndepSet G I ∧
      I.card = kcomb ∧
      G ≠ ⊤ ∧
      IsTough G (u : ℝ) ∧
      (∀ t : ℝ, (u : ℝ) < t → ¬ IsTough G t) ∧
      (∃ Z : Finset (Fin n), Z.card = 2 * u ∧ numComponents (deleteVerts G Z) = 2) ∧
      (∀ Z : Finset (Fin n), 2 ≤ numComponents (deleteVerts G Z) → 2 * u ≤ Z.card) ∧
      IsKConnected G (2 * u) ∧
      ¬ IsKConnected G (2 * u + 1) ∧
      (∀ w ∈ I, ∀ S : Finset (Fin n), MultiPathAbsorber G w S → dgap + 1 ≤ S.card) ∧
      (∀ w ∈ I, ∀ S : Finset (Fin n), Absorber G w S → dgap + 1 ≤ S.card) := by
  intro kcomb
  have hu1 : 1 ≤ u := by omega
  have hd1 : 1 ≤ dgap := by omega
  have hu2d : 8 ≤ u ^ 2 * dgap := by
    have hsq : 4 ≤ u ^ 2 := by nlinarith
    nlinarith
  have hden_pos : 0 < 8 * u ^ 2 * dgap + 1 := by omega
  -- 1. Lower bounds on `kcomb`.
  have hk3 : 3 ≤ kcomb := by
    apply (Nat.le_div_iff_mul_le hden_pos).mpr
    nlinarith
  have hk1 : 1 ≤ kcomb := by omega
  have hk_real : (n : ℝ) / (16 * (u : ℝ) ^ 2 * (dgap : ℝ)) ≤ (kcomb : ℝ) := by
    have hdenom_pos : (0 : ℝ) < 16 * (u : ℝ) ^ 2 * (dgap : ℝ) := by
      have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
      have hdR : (0 : ℝ) < (dgap : ℝ) := by exact_mod_cast (by omega : 0 < dgap)
      positivity
    rw [div_le_iff₀ hdenom_pos]
    have hlt : n < (8 * u ^ 2 * dgap + 1) * (kcomb + 1) :=
      Nat.lt_mul_div_succ n hden_pos
    have hnat : n ≤ kcomb * (16 * u ^ 2 * dgap) := by
      set M := u ^ 2 * dgap
      have h1 : (8 * M + 1) * (kcomb + 1) ≤ kcomb * (16 * M) := by nlinarith
      have h2 : n < (8 * M + 1) * (kcomb + 1) := by simpa [M, mul_assoc] using hlt
      have h3 : kcomb * (16 * M) = kcomb * (16 * u ^ 2 * dgap) := by
        dsimp only [M]; ring
      omega
    exact_mod_cast hnat
  -- 2. Construct the comb path-of-cliques graph and transport it to `Fin n`.
  let mbag := (n - kcomb) / (4 * u)
  let L := mbag / (2 * u)
  have h4u_pos : 0 < 4 * u := by omega
  have h2u_pos : 0 < 2 * u := by omega
  have hmul_kcomb : (8 * u ^ 2 * dgap + 1) * kcomb ≤ n :=
    Nat.mul_div_le n (8 * u ^ 2 * dgap + 1)
  have hkn : kcomb ≤ n := by nlinarith
  have hrem_ge : 4 * u * (2 * u * (kcomb * dgap)) ≤ n - kcomb := by
    have hring : 4 * u * (2 * u * (kcomb * dgap)) + kcomb = (8 * u ^ 2 * dgap + 1) * kcomb := by
      ring
    omega
  have hmbag_ge : 2 * u * (kcomb * dgap) ≤ mbag := by
    apply (Nat.le_div_iff_mul_le h4u_pos).mpr
    linarith
  have hL_ge : kcomb * dgap ≤ L := by
    apply (Nat.le_div_iff_mul_le h2u_pos).mpr
    linarith
  have h4u_mbag : 4 * u * mbag ≤ n - kcomb := Nat.mul_div_le (n - kcomb) (4 * u)
  have h2u_L : 2 * u * L ≤ mbag := Nat.mul_div_le mbag (2 * u)
  have hmbag1 : 1 ≤ mbag := by
    have : 1 ≤ kcomb * dgap := Nat.mul_pos hk1 hd1
    have : 1 ≤ 2 * u * (kcomb * dgap) := Nat.mul_pos h2u_pos this
    omega
  let bagSize := combBagSize u kcomb mbag n
  have hbag : ∀ i : Fin mbag, 4 * u ≤ bagSize i := combBagSize_ge hmbag1 h4u_mbag
  let G₀ := combGraph u kcomb mbag dgap L bagSize
  have hcard : Fintype.card (CombVert kcomb mbag bagSize) = n :=
    combVert_card hmbag1 hkn h4u_mbag
  let e : CombVert kcomb mbag bagSize ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G : SimpleGraph (Fin n) := transportGraph G₀ e
  let iso : G₀ ≃g G := transportGraphIso G₀ e
  let I₀ : Finset (CombVert kcomb mbag bagSize) := combIndepSet kcomb mbag bagSize
  let I : Finset (Fin n) := I₀.map iso.toEquiv.toEmbedding
  -- Verify all properties of `(G, I)`.
  have hI_indep : IsIndepSet G I := by
    rw [isIndepSet_iff]
    intro x hx y hy
    rcases Finset.mem_map.mp hx with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y₀, hy₀, rfl⟩
    change ¬ G.Adj (iso x₀) (iso y₀)
    rw [iso.map_rel_iff]
    exact (isIndepSet_iff.mp (combIndepSet_isIndepSet u kcomb mbag dgap L bagSize)) x₀ hx₀ y₀ hy₀
  have hI_card : I.card = kcomb := by
    rw [Finset.card_map, combIndepSet_card]
  have hTough : IsTough G (u : ℝ) :=
    (combGraph_isTough hu1 hk1 hd1 hL_ge h2u_L hbag).of_iso iso
  have hNotTough : ∀ t : ℝ, (u : ℝ) < t → ¬ IsTough G t := by
    intro t ht hGt
    exact combGraph_not_isTough_of_gt hu1 hk1 hd1 hL_ge h2u_L hbag ht (hGt.of_iso iso.symm)
  let Z₀ : Finset (CombVert kcomb mbag bagSize) :=
    toothNbrSet hu1 hd1 hL_ge h2u_L hbag ⟨0, hk1⟩
  let Z : Finset (Fin n) := Z₀.map iso.toEquiv.toEmbedding
  have hZ_card : Z.card = 2 * u := by
    rw [Finset.card_map, toothNbrSet_card hu1 hd1 hL_ge h2u_L hbag]
  have hZ_comp : numComponents (deleteVerts G Z) = 2 := by
    rw [← numComponents_congr (deleteVertsIsoOfIso iso Z₀)]
    exact combGraph_toothNbrSet_numComponents hu1 hk1 hd1 hL_ge h2u_L hbag
  have hG_ne_top : G ≠ ⊤ := by
    intro htop
    have hnotpre : ¬ (deleteVerts G Z).Preconnected :=
      (two_le_numComponents_iff_not_preconnected _).mp (by omega)
    apply hnotpre
    intro x y
    by_cases hxy : x = y
    · subst hxy
      exact Reachable.refl _
    · apply Adj.reachable
      show G.Adj x.1 y.1
      rw [htop]
      exact fun h => hxy (Subtype.ext h)
  have hcut_ge : ∀ Z' : Finset (Fin n),
      2 ≤ numComponents (deleteVerts G Z') → 2 * u ≤ Z'.card := by
    intro Z' h2
    have hht := hTough Z' h2
    have hc2 : (2 : ℝ) ≤ (numComponents (deleteVerts G Z') : ℝ) := by exact_mod_cast h2
    have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
    have hR : ((2 * u : ℕ) : ℝ) ≤ (Z'.card : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast hR
  have hKConn : IsKConnected G (2 * u) := by
    refine ⟨?_, ?_⟩
    · rw [Nat.card_eq_fintype_card, Fintype.card_fin]
      nlinarith
    · intro S hS
      rw [← numComponents_eq_one_iff_connected]
      have hcard_lt : S.card < Fintype.card (Fin n) := by
        rw [Fintype.card_fin]
        nlinarith
      have hne_sub : Nonempty {v : Fin n // v ∉ S} := by
        apply Fintype.card_pos_iff.mp
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
        omega
      have hpos : 0 < numComponents (deleteVerts G S) := numComponents_pos _
      by_contra hne1
      have h2 : 2 ≤ numComponents (deleteVerts G S) := by omega
      have hge := hcut_ge S h2
      omega
  have hNotKConn : ¬ IsKConnected G (2 * u + 1) := by
    intro hK
    have hconn := hK.2 Z (by omega)
    have h1 := (numComponents_eq_one_iff_connected _).mpr hconn
    omega
  have hMPA : ∀ w ∈ I, ∀ S : Finset (Fin n), MultiPathAbsorber G w S → dgap + 1 ≤ S.card := by
    intro w hw S hAbs
    rcases Finset.mem_map.mp hw with ⟨w₀, hw₀, rfl⟩
    rcases Finset.mem_image.mp hw₀ with ⟨a, _, rfl⟩
    let f : G ↪g G₀ := iso.symm.toEmbedding
    have hAbs₀ := hAbs.map_embedding f
    have hfw : f (iso.toEquiv.toEmbedding (Sum.inl a)) = Sum.inl a :=
      iso.symm_apply_apply (Sum.inl a)
    rw [hfw] at hAbs₀
    have hle := combGraph_multiPathAbsorber_card_ge hd1 hL_ge a hAbs₀
    simpa [Finset.card_map] using hle
  have hAbs : ∀ w ∈ I, ∀ S : Finset (Fin n), Absorber G w S → dgap + 1 ≤ S.card :=
    fun w hw S hA => hMPA w hw S hA.toMultiPathAbsorber
  exact ⟨hk_real, hk3, G, I, hI_indep, hI_card, hG_ne_top, hTough, hNotTough,
    ⟨Z, hZ_card, hZ_comp⟩, hcut_ge, hKConn, hNotKConn, hMPA, hAbs⟩

end ExactOrder

end SubSqrtToughness
