import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.List.Chain
import SubSqrtToughness.Defs

/-!
# Deterministic Hamilton-Path Assembly, Exact Gallai Halving, and Varying-`j` Deletion

Deterministic closure engine for `SubSqrtToughness`, supporting both simple absorbers (`Absorber`)
and multi-path absorbers (`MultiPathAbsorber`).

## Contents
1. `AbsorberPathPair`, `MultiPathAbsorber`, and `Absorber.toMultiPathAbsorber`.
2. `exact_gallai_halving_of_one_tough`: exact `⌊|A| / 2⌋` packing of vertex-disjoint `A`-paths in
   any `1`-tough finite graph given `GallaiAPathHyp`.
3. Simple-path list calculus (`IsSimplePath`, `IsUndirSubpath`) and simultaneous replacement of
   disjoint multi-path absorber base paths (`replace_multiPathAbsorber`).
4. `minimal_linear_forest_endpoints` and `exists_endpoint_matching`: minimal spanning linear forest,
   independent-half endpoint property, and Hall matching into each reservoir layer.
5. `hamiltonPath_of_disjoint_multiPathAbsorbers` (and `_deletePair` / simple-absorber
   specializations): iterative Gallai halving, Menger closure, and simultaneous multi-path
   absorption yielding `IsHamiltonPath G u v`.
6. `jHamiltonConnected_of_tough_threshold`: varying-`j` deletion corollary for any monotone
   Hamilton-connectedness toughness threshold `τ₀`.
-/

namespace SubSqrtToughness

open SimpleGraph Finset

universe u

/-! ## 1. Multi-Path Absorbers -/

section MultiPathAbsorbers

/-- A single base/absorbing path pair in `G` with shared distinct endpoints `src ≠ dst`. -/
structure AbsorberPathPair {V : Type*} (G : SimpleGraph V) where
  src : V
  dst : V
  ne : src ≠ dst
  base : G.Walk src dst
  abs : G.Walk src dst
  base_isPath : base.IsPath
  abs_isPath : abs.IsPath

/-- A multi-path absorber for root `w` on support `S` in `G`: `w ∉ S`, and there exists a finite
list of simple path pairs `((a_j, b_j), P_j^base, P_j^abs)` (`a_j ≠ b_j`) whose base paths are
pairwise vertex-disjoint and partition `S`, and whose absorbing paths are pairwise vertex-disjoint
and partition `insert w S`. -/
def MultiPathAbsorber {V : Type*} (G : SimpleGraph V) (w : V) (S : Finset V) : Prop :=
  w ∉ S ∧
    ∃ parts : List (AbsorberPathPair G),
      parts.Pairwise (fun p q => ∀ x : V, x ∈ p.base.support → x ∉ q.base.support) ∧
      parts.Pairwise (fun p q => ∀ x : V, x ∈ p.abs.support → x ∉ q.abs.support) ∧
      (∀ x : V, x ∈ S ↔ ∃ p ∈ parts, x ∈ p.base.support) ∧
      (∀ x : V, x = w ∨ x ∈ S ↔ ∃ p ∈ parts, x ∈ p.abs.support)

/-- Every simple `Absorber` is a 1-path `MultiPathAbsorber`. -/
lemma Absorber.toMultiPathAbsorber {V : Type*} {G : SimpleGraph V} {w : V} {S : Finset V}
    (h : Absorber G w S) : MultiPathAbsorber G w S := by
  rcases h with ⟨hw, a, b, _, _, hab, ⟨P, hP, hPsupp⟩, ⟨Pw, hPw, hPwsupp⟩⟩
  refine ⟨hw, [⟨a, b, hab, P, Pw, hP, hPw⟩], List.pairwise_singleton _ _,
    List.pairwise_singleton _ _, ?_, ?_⟩
  · intro x
    simp [hPsupp x]
  · intro x
    simp [hPwsupp x]

lemma MultiPathAbsorber.two_le_card {V : Type*} {G : SimpleGraph V} {w : V} {S : Finset V}
    (h : MultiPathAbsorber G w S) : 2 ≤ S.card := by
  rcases h with ⟨_, parts, _, _, hbase, habs⟩
  obtain ⟨p, hp, _⟩ := (habs w).mp (Or.inl rfl)
  have hsrc : p.src ∈ S := (hbase p.src).mpr ⟨p, hp, p.base.start_mem_support⟩
  have hdst : p.dst ∈ S := (hbase p.dst).mpr ⟨p, hp, p.base.end_mem_support⟩
  exact Finset.one_lt_card.mpr ⟨p.src, hsrc, p.dst, hdst, p.ne⟩

lemma MultiPathAbsorber.map_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {w : V} {S : Finset V} (h : MultiPathAbsorber G w S) :
    MultiPathAbsorber H (f w) (S.map f.toEmbedding) := by
  rcases h with ⟨hw, parts, hbase_pw, habs_pw, hbase, habs⟩
  let mapPair : AbsorberPathPair G → AbsorberPathPair H := fun p =>
    { src := f p.src
      dst := f p.dst
      ne := f.injective.ne p.ne
      base := p.base.map f.toHom
      abs := p.abs.map f.toHom
      base_isPath := p.base_isPath.map f.injective
      abs_isPath := p.abs_isPath.map f.injective }
  refine ⟨?_, parts.map mapPair, ?_, ?_, ?_, ?_⟩
  · intro hmem
    rcases Finset.mem_map.mp hmem with ⟨x, hx, hfx⟩
    exact hw (f.injective hfx ▸ hx)
  · rw [List.pairwise_map]
    refine hbase_pw.imp fun {p q} hdisj y hy1 hy2 => ?_
    rw [Walk.support_map, List.mem_map] at hy1 hy2
    rcases hy1 with ⟨x1, hx1, rfl⟩
    rcases hy2 with ⟨x2, hx2, hxEq⟩
    exact hdisj x1 hx1 (f.injective hxEq ▸ hx2)
  · rw [List.pairwise_map]
    refine habs_pw.imp fun {p q} hdisj y hy1 hy2 => ?_
    rw [Walk.support_map, List.mem_map] at hy1 hy2
    rcases hy1 with ⟨x1, hx1, rfl⟩
    rcases hy2 with ⟨x2, hx2, hxEq⟩
    exact hdisj x1 hx1 (f.injective hxEq ▸ hx2)
  · intro y
    simp only [Finset.mem_map, List.mem_map, exists_exists_and_eq_and]
    constructor
    · rintro ⟨x, hxS, rfl⟩
      rcases (hbase x).mp hxS with ⟨p, hp, hxp⟩
      exact ⟨p, hp, by rw [Walk.support_map, List.mem_map]; exact ⟨x, hxp, rfl⟩⟩
    · rintro ⟨p, hp, hyp⟩
      rw [Walk.support_map, List.mem_map] at hyp
      rcases hyp with ⟨x, hxp, rfl⟩
      exact ⟨x, (hbase x).mpr ⟨p, hp, hxp⟩, rfl⟩
  · intro y
    simp only [Finset.mem_map, List.mem_map, exists_exists_and_eq_and]
    constructor
    · rintro (rfl | ⟨x, hxS, rfl⟩)
      · rcases (habs w).mp (Or.inl rfl) with ⟨p, hp, hwp⟩
        exact ⟨p, hp, by rw [Walk.support_map, List.mem_map]; exact ⟨w, hwp, rfl⟩⟩
      · rcases (habs x).mp (Or.inr hxS) with ⟨p, hp, hxp⟩
        exact ⟨p, hp, by rw [Walk.support_map, List.mem_map]; exact ⟨x, hxp, rfl⟩⟩
    · rintro ⟨p, hp, hyp⟩
      rw [Walk.support_map, List.mem_map] at hyp
      rcases hyp with ⟨x, hxp, rfl⟩
      rcases (habs x).mpr ⟨p, hp, hxp⟩ with rfl | hxS
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hxS, rfl⟩

end MultiPathAbsorbers

/-! ## 2. Exact Gallai Halving on 1-Tough Graphs -/

section ExactGallaiHalving

/-- In a `1`-tough finite graph `F`, Gallai's component-floor objective is always at least
`⌊|A| / 2⌋` for every separator `Z`. -/
lemma gallaiObjective_ge_half_of_one_tough {V : Type*} [Fintype V] {F : SimpleGraph V}
    (hF : IsTough F 1) (A Z : Finset V) :
    A.card / 2 ≤ gallaiObjective F A Z := by
  classical
  by_cases hA2 : A.card < 2
  · have : A.card / 2 = 0 := by omega
    omega
  · have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a₀, _⟩ := hAne
    have : Nonempty V := ⟨a₀⟩
    have hconn : F.Connected := hF.connected_of_pos (by norm_num)
    by_cases hZ : Z = ∅
    · subst hZ
      rw [gallaiObjective_empty_of_connected F hconn A]
    · have hZpos : 1 ≤ Z.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hZ)
      let _ : Fintype (deleteVerts F Z).ConnectedComponent := Fintype.ofFinite _
      let oddComps : Finset (deleteVerts F Z).ConnectedComponent :=
        Finset.univ.filter (fun C => compTerminalCard F A Z C % 2 = 1)
      have hterm :
          2 * (∑ C : (deleteVerts F Z).ConnectedComponent, compTerminalCard F A Z C / 2) +
            oddComps.card = (A \ Z).card := by
        rw [two_mul, ← Finset.sum_add_distrib, Finset.card_filter, ← Finset.sum_add_distrib,
          ← sum_compTerminalCard F A Z]
        refine Finset.sum_congr rfl fun C _ => ?_
        split_ifs with hodd <;> omega
      have hodd_le_comps : oddComps.card ≤ numComponents (deleteVerts F Z) := by
        rw [numComponents_eq_fintype_card]
        exact (Finset.card_le_univ oddComps)
      have hcomps_le_Z : numComponents (deleteVerts F Z) ≤ Z.card := by
        by_cases h2 : 2 ≤ numComponents (deleteVerts F Z)
        · have ht := hF Z h2
          rw [one_mul] at ht
          exact_mod_cast ht
        · omega
      have hodd_le_Z : oddComps.card ≤ Z.card := le_trans hodd_le_comps hcomps_le_Z
      have hA_le : A.card ≤ (A \ Z).card + Z.card := by
        have hsub : A ⊆ (A \ Z) ∪ Z := by
          intro x hx
          by_cases hxZ : x ∈ Z
          · exact Finset.mem_union_right _ hxZ
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxZ⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      rw [gallaiObjective_eq]
      omega

/-- **Exact Gallai Halving on `1`-Tough Graphs:**
Every `1`-tough finite graph `F` with terminal set `A` admits `⌊|A| / 2⌋` pairwise vertex-disjoint
`A`-paths (given `GallaiAPathHyp`). -/
theorem exact_gallai_halving_of_one_tough
    (hGallai : GallaiAPathHyp.{u})
    {V : Type u} [Fintype V] {F : SimpleGraph V}
    (hF : IsTough F 1) (A : Finset V) :
    ∃ paths : Fin (A.card / 2) → APath F A,
      Pairwise (fun i j => ∀ x : V, x ∈ (paths i).walk.support → x ∉ (paths j).walk.support) :=
  hGallai F A (A.card / 2) (gallaiObjective_ge_half_of_one_tough hF A)

end ExactGallaiHalving

/-! ## 3. Simple-Path Lists, Undirected Subpaths, and Simultaneous Replacement -/

section PathListCalculus

/-- A simple path in `G` represented as its nonempty duplicate-free adjacency chain. -/
def IsSimplePath {V : Type*} (G : SimpleGraph V) (l : List V) : Prop :=
  l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj

/-- `P` occurs as an undirected contiguous subpath of `Q` (in either forward or reverse order). -/
def IsUndirSubpath {V : Type*} (P Q : List V) : Prop :=
  P <:+: Q ∨ P.reverse <:+: Q

lemma IsSimplePath.of_walk {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) : IsSimplePath G p.support :=
  ⟨p.support_ne_nil, hp.support_nodup, p.isChain_adj_support⟩

lemma IsSimplePath.singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    IsSimplePath G [v] :=
  ⟨List.cons_ne_nil v [], List.nodup_singleton v, List.IsChain.singleton v⟩

lemma IsSimplePath.reverse {V : Type*} {G : SimpleGraph V} {l : List V}
    (hl : IsSimplePath G l) : IsSimplePath G l.reverse := by
  refine ⟨List.reverse_ne_nil_iff.mpr hl.1, List.nodup_reverse.mpr hl.2.1, ?_⟩
  rw [List.isChain_reverse]
  exact hl.2.2.imp fun _ _ hadj => hadj.symm

lemma IsSimplePath.append {V : Type*} {G : SimpleGraph V} {l₁ l₂ : List V}
    (h₁ : IsSimplePath G l₁) (h₂ : IsSimplePath G l₂)
    (hdisj : ∀ x ∈ l₁, x ∉ l₂)
    (hadj : ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, G.Adj x y) :
    IsSimplePath G (l₁ ++ l₂) := by
  refine ⟨List.append_ne_nil_of_left_ne_nil h₁.1 l₂, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨h₁.2.1, h₂.2.1, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩
  · exact List.isChain_append.mpr ⟨h₁.2.2, h₂.2.2, hadj⟩

lemma IsSimplePath.map_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {l : List V} (hl : IsSimplePath G l) :
    IsSimplePath H (l.map f) := by
  refine ⟨by simpa using hl.1, hl.2.1.map f.injective, ?_⟩
  rw [List.isChain_map]
  exact hl.2.2.imp fun _ _ h => f.map_rel_iff.mpr h

lemma IsSimplePath.head_ne_getLast {V : Type*} {G : SimpleGraph V} {l : List V}
    (hl : IsSimplePath G l) (hlen : 2 ≤ l.length) :
    l.head hl.1 ≠ l.getLast hl.1 := by
  cases l with
  | nil => exact (hl.1 rfl).elim
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b s =>
      have hnd := List.nodup_cons.mp hl.2.1
      intro heq
      have hmem : (b :: s).getLast (List.cons_ne_nil b s) ∈ b :: s := List.getLast_mem _
      have heq' : a = (b :: s).getLast (List.cons_ne_nil b s) := by simpa using heq
      exact hnd.1 (heq' ▸ hmem)

lemma IsSimplePath.to_walk {V : Type*} {G : SimpleGraph V} {l : List V}
    (hl : IsSimplePath G l) {u v : V}
    (hu : l.head? = some u) (hv : l.getLast? = some v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.support = l := by
  have hhead : l.head hl.1 = u := by
    rw [List.head?_eq_some_head hl.1] at hu
    exact Option.some.inj hu
  have hlast : l.getLast hl.1 = v := by
    rw [List.getLast?_eq_some_getLast hl.1] at hv
    exact Option.some.inj hv
  let res := walkOfChain l hl.1 hl.2.2
  let p : G.Walk u v := res.1.copy hhead hlast
  have hsupp : p.support = l := by
    rw [Walk.support_copy, res.2]
  exact ⟨p, Walk.IsPath.mk' (hsupp ▸ hl.2.1), hsupp⟩

lemma IsUndirSubpath.refl {V : Type*} (P : List V) : IsUndirSubpath P P :=
  Or.inl List.infix_rfl

lemma IsUndirSubpath.reverse_left {V : Type*} {P Q : List V} :
    IsUndirSubpath P.reverse Q ↔ IsUndirSubpath P Q := by
  simp [IsUndirSubpath, or_comm]

lemma IsUndirSubpath.reverse_right {V : Type*} {P Q : List V} :
    IsUndirSubpath P Q.reverse ↔ IsUndirSubpath P Q := by
  unfold IsUndirSubpath
  constructor
  · rintro (h | h)
    · exact Or.inr (by simpa using h.reverse)
    · exact Or.inl (by simpa using h.reverse)
  · rintro (h | h)
    · exact Or.inr h.reverse
    · exact Or.inl (by simpa using h.reverse)

lemma IsUndirSubpath.append_left {V : Type*} {P Q₁ Q₂ : List V}
    (h : IsUndirSubpath P Q₁) : IsUndirSubpath P (Q₁ ++ Q₂) :=
  h.elim (fun h1 => Or.inl (h1.trans (List.prefix_append Q₁ Q₂).isInfix))
    (fun h2 => Or.inr (h2.trans (List.prefix_append Q₁ Q₂).isInfix))

lemma IsUndirSubpath.append_right {V : Type*} {P Q₁ Q₂ : List V}
    (h : IsUndirSubpath P Q₂) : IsUndirSubpath P (Q₁ ++ Q₂) :=
  h.elim (fun h1 => Or.inl (h1.trans (List.suffix_append Q₁ Q₂).isInfix))
    (fun h2 => Or.inr (h2.trans (List.suffix_append Q₁ Q₂).isInfix))

lemma IsUndirSubpath.trans {V : Type*} {P Q R : List V}
    (h1 : IsUndirSubpath P Q) (h2 : IsUndirSubpath Q R) : IsUndirSubpath P R := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (h1.trans h2)
  · exact Or.inr (h1.reverse.trans h2)
  · exact Or.inr (h1.trans h2)
  · exact Or.inl (by simpa using h1.reverse.trans h2)

lemma pairwise_of_symm_getElem {α : Type*} {R : α → α → Prop}
    (hsym : ∀ {a b}, R a b → R b a) {l : List α} (h : l.Pairwise R)
    {i j : Fin l.length} (hij : i ≠ j) : R l[i] l[j] := by
  rw [List.pairwise_iff_getElem] at h
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact h i.1 j.1 i.2 j.2 hlt
  · exact hsym (h j.1 i.1 j.2 i.2 hgt)

lemma pairwise_of_symm_mem {α : Type*} {R : α → α → Prop}
    (hsym : ∀ {a b}, R a b → R b a) {l : List α} (h : l.Pairwise R)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b := by
  rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp hb with ⟨j, hj, rfl⟩
  exact pairwise_of_symm_getElem hsym h (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
    (fun heq => hab (by cases heq; rfl))

private lemma infix_of_disjoint_append {V : Type*} {L L' suf : List V}
    (hinf : L' <:+: L ++ suf) (hne : L' ≠ []) (hdisj : ∀ x ∈ L', x ∉ L) :
    L' <:+: suf := by
  rcases hinf with ⟨a, b, hab⟩
  have hle : L.length ≤ a.length := by
    by_contra hlt
    push Not at hlt
    have hidx : a.length < (a ++ L' ++ b).length := by
      have : 0 < L'.length := List.length_pos_of_ne_nil hne
      simp only [List.length_append]
      omega
    have heq := congrArg (fun l => l[a.length]?) hab
    have hL : (L ++ suf)[a.length]? = some L[a.length] := by
      rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    have hR : (a ++ L' ++ b)[a.length]? = some (L'.head hne) := by
      rw [List.append_assoc, List.getElem?_append_right (le_refl a.length), Nat.sub_self,
        List.getElem?_append_left (List.length_pos_of_ne_nil hne),
        List.getElem?_eq_getElem (List.length_pos_of_ne_nil hne), List.head_eq_getElem_zero]
    rw [hR, hL] at heq
    have hmemL : L'.head hne ∈ L := Option.some.inj heq ▸ List.getElem_mem hlt
    exact hdisj (L'.head hne) (List.head_mem hne) hmemL
  rw [List.append_assoc] at hab
  rcases List.append_eq_append_iff.mp hab.symm with ⟨c, hc1, hc2⟩ | ⟨c, hc1, hc2⟩
  · exact ⟨c, b, by simpa [List.append_assoc] using hc2.symm⟩
  · have hlen := congrArg List.length hc1
    simp only [List.length_append] at hlen
    have hc0 : c = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc0
    exact ⟨[], b, by simpa using hc2⟩

private lemma eq_append_of_infix_cons_mem {V : Type*} {x : V} {L rest : List V}
    (hinf : L <:+: x :: rest) (hxL : x ∈ L) (hnd : (x :: rest).Nodup) :
    ∃ suf : List V, x :: rest = L ++ suf := by
  rcases hinf with ⟨a, b, hab⟩
  cases a with
  | nil => exact ⟨b, by simpa using hab.symm⟩
  | cons y a' =>
    have hy : y = x ∧ a' ++ L ++ b = rest := by
      simpa [List.cons_append] using hab
    have hxrest : x ∈ rest := by
      rw [← hy.2]
      simp [hxL]
    exact ((List.nodup_cons.mp hnd).1 hxrest).elim

private lemma exists_token_decomp {V : Type*} :
    ∀ (n : ℕ) (Q : List V), Q.length ≤ n → Q.Nodup →
      ∀ (repls : List (List V × List V)),
        (∀ r ∈ repls, r.1 ≠ [] ∧ r.1 <:+: Q) →
        repls.Pairwise (fun r₁ r₂ => ∀ x, x ∈ r₁.1 → x ∉ r₂.1) →
        ∃ toks : List (List V × List V),
          (toks.map Prod.fst).flatten = Q ∧
          (∀ t ∈ toks, (∃ v ∈ Q, (∀ r ∈ repls, v ∉ r.1) ∧ t = ([v], [v])) ∨ t ∈ repls) ∧
          (∀ r ∈ repls, r ∈ toks) ∧
          toks.Pairwise (fun t₁ t₂ => ∀ x, x ∈ t₁.1 → x ∉ t₂.1) := by
  classical
  intro n
  induction n with
  | zero =>
    intro Q hlen _ repls hrepls _
    have hQ : Q = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hQ
    have hrepls_nil : repls = [] := by
      cases repls with
      | nil => rfl
      | cons r _ =>
        have hr := hrepls r List.mem_cons_self
        have : r.1 = [] := List.eq_nil_of_subset_nil hr.2.subset
        exact (hr.1 this).elim
    subst hrepls_nil
    exact ⟨[], by simp, by simp, by simp, List.Pairwise.nil⟩
  | succ n ih =>
    intro Q hlen hQnd repls hrepls hdisj
    cases Q with
    | nil =>
      have hrepls_nil : repls = [] := by
        cases repls with
        | nil => rfl
        | cons r _ =>
          have hr := hrepls r List.mem_cons_self
          have : r.1 = [] := List.eq_nil_of_subset_nil hr.2.subset
          exact (hr.1 this).elim
      subst hrepls_nil
      exact ⟨[], by simp, by simp, by simp, List.Pairwise.nil⟩
    | cons x rest =>
      have hnd_x : x ∉ rest := (List.nodup_cons.mp hQnd).1
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hQnd).2
      by_cases hex : ∃ r ∈ repls, x ∈ r.1
      · rcases hex with ⟨r, hr_mem, hxr⟩
        obtain ⟨suf, hsuf⟩ := eq_append_of_infix_cons_mem (hrepls r hr_mem).2 hxr hQnd
        have hQnd' : (r.1 ++ suf).Nodup := hsuf ▸ hQnd
        have hsuf_nd : suf.Nodup := (List.nodup_append.mp hQnd').2.1
        have hr_suf_disj : ∀ a ∈ r.1, ∀ b ∈ suf, a ≠ b := (List.nodup_append.mp hQnd').2.2
        have hsuf_len : suf.length ≤ n := by
          have h1 := congrArg List.length hsuf
          have hpos : 0 < r.1.length := List.length_pos_of_ne_nil (hrepls r hr_mem).1
          simp only [List.length_cons, List.length_append] at h1 hlen
          omega
        let repls' : List (List V × List V) := repls.filter (fun r' => decide (r' ≠ r))
        have hdisj_symm : ∀ a ∈ repls, ∀ b ∈ repls, a ≠ b → ∀ y, y ∈ a.1 → y ∉ b.1 :=
          fun a ha b hb hab => pairwise_of_symm_mem (fun h y hy1 hy2 => h y hy2 hy1) hdisj ha hb hab
        have hrepls' : ∀ r' ∈ repls', r'.1 ≠ [] ∧ r'.1 <:+: suf := by
          intro r' hr'
          have hmem' : r' ∈ repls ∧ r' ≠ r := by simpa [repls'] using hr'
          refine ⟨(hrepls r' hmem'.1).1, ?_⟩
          have hinf : r'.1 <:+: r.1 ++ suf := hsuf ▸ (hrepls r' hmem'.1).2
          exact infix_of_disjoint_append hinf (hrepls r' hmem'.1).1
            (hdisj_symm r' hmem'.1 r hr_mem hmem'.2)
        have hdisj' : repls'.Pairwise (fun r₁ r₂ => ∀ y, y ∈ r₁.1 → y ∉ r₂.1) :=
          hdisj.filter _
        obtain ⟨toks', hflat', htoks', hcov', hpw'⟩ :=
          ih suf hsuf_len hsuf_nd repls' hrepls' hdisj'
        refine ⟨r :: toks', ?_, ?_, ?_, ?_⟩
        · simp [hflat', hsuf]
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact Or.inr hr_mem
          · rcases htoks' t ht' with ⟨v, hvsuf, hvnot, rfl⟩ | htrepls'
            · left
              refine ⟨v, ?_, ?_, rfl⟩
              · rw [hsuf]; exact List.mem_append_right _ hvsuf
              · intro r' hr' hvr'
                by_cases heq : r' = r
                · subst heq
                  exact hr_suf_disj v hvr' v hvsuf rfl
                · exact hvnot r' (by simp [repls', hr', heq]) hvr'
            · exact Or.inr (List.mem_of_mem_filter htrepls')
        · intro r' hr'
          by_cases heq : r' = r
          · subst heq; exact List.mem_cons_self
          · exact List.mem_cons_of_mem r (hcov' r' (by simp [repls', hr', heq]))
        · rw [List.pairwise_cons]
          refine ⟨fun t ht y hyr hyt => ?_, hpw'⟩
          have hysuf : y ∈ suf := by
            rw [← hflat', List.mem_flatten]
            exact ⟨t.1, List.mem_map_of_mem ht, hyt⟩
          exact hr_suf_disj y hyr y hysuf rfl
      · push Not at hex
        have hrepls_rest : ∀ r ∈ repls, r.1 ≠ [] ∧ r.1 <:+: rest := by
          intro r hr
          refine ⟨(hrepls r hr).1, ?_⟩
          have hinf : r.1 <:+: [x] ++ rest := (hrepls r hr).2
          exact infix_of_disjoint_append hinf (hrepls r hr).1
            (fun y hy hmem => hex r hr (List.mem_singleton.mp hmem ▸ hy))
        have hrest_len : rest.length ≤ n := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨toks', hflat', htoks', hcov', hpw'⟩ :=
          ih rest hrest_len hnd_rest repls hrepls_rest hdisj
        refine ⟨([x], [x]) :: toks', ?_, ?_, ?_, ?_⟩
        · simp [hflat']
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact Or.inl ⟨x, List.mem_cons_self, hex, rfl⟩
          · rcases htoks' t ht' with ⟨v, hvrest, hvnot, rfl⟩ | htrepls
            · exact Or.inl ⟨v, List.mem_cons_of_mem x hvrest, hvnot, rfl⟩
            · exact Or.inr htrepls
        · intro r hr
          exact List.mem_cons_of_mem _ (hcov' r hr)
        · rw [List.pairwise_cons]
          refine ⟨fun t ht y hyx hyt => ?_, hpw'⟩
          have hy : y = x := List.mem_singleton.mp hyx
          rw [hy] at hyt
          have hxrest : x ∈ rest := by
            rw [← hflat', List.mem_flatten]
            exact ⟨t.1, List.mem_map_of_mem ht, hyt⟩
          exact hnd_x hxrest

private lemma head?_flatten_of_ne_nil {α : Type*} :
    ∀ (L : List (List α)), [] ∉ L → (hL : L ≠ []) → L.flatten.head? = (L.head hL).head?
  | [], _, hne => (hne rfl).elim
  | l :: L, hnot, _ => by
    have hl : l ≠ [] := fun h => hnot (h ▸ List.mem_cons_self)
    simp [List.head?_append_of_ne_nil _ hl]

private lemma getLast?_flatten_of_ne_nil {α : Type*} :
    ∀ (L : List (List α)), [] ∉ L → (hL : L ≠ []) → L.flatten.getLast? = (L.getLast hL).getLast?
  | [], _, hne => (hne rfl).elim
  | [l], _, _ => by simp
  | l₁ :: l₂ :: L, hnot, _ => by
    have hnot' : [] ∉ l₂ :: L := fun h => hnot (List.mem_cons_of_mem l₁ h)
    have hflat_ne : (l₂ :: L).flatten ≠ [] := by
      have hl₂ : l₂ ≠ [] := fun h => hnot' (h ▸ List.mem_cons_self)
      exact List.append_ne_nil_of_left_ne_nil hl₂ _
    rw [List.flatten_cons, List.getLast?_append_of_ne_nil _ hflat_ne,
      getLast?_flatten_of_ne_nil (l₂ :: L) hnot' (List.cons_ne_nil _ _)]
    rfl

private lemma prefix_flatten_preserved {V : Type*} :
    ∀ (toks : List (List V × List V)) (T : List V),
      (∀ t ∈ toks, t.1 ≠ []) →
      (∀ t ∈ toks, t.1 = t.2 ∨ ∀ x ∈ T, x ∉ t.1) →
      T <+: (toks.map Prod.fst).flatten →
      T <+: (toks.map Prod.snd).flatten
  | [], T, _, _, hpref => by simpa using hpref
  | t :: rest, [], _, _, _ => List.nil_prefix
  | t :: rest, y :: T', hne, htok, hpref => by
    rcases htok t List.mem_cons_self with heq | hdisj
    · rw [List.map_cons, List.flatten_cons] at hpref ⊢
      rw [← heq]
      have ht1_ne : t.1 ≠ [] := hne t List.mem_cons_self
      rcases hpref with ⟨s, hs⟩
      -- Either `y :: T'` ends within `t.1` or spans past `t.1`.
      rcases List.append_eq_append_iff.mp hs with ⟨c, hc1, hc2⟩ | ⟨c, hc1, hc2⟩
      · exact ⟨c ++ (rest.map Prod.snd).flatten, by rw [← List.append_assoc, hc1]⟩
      · have hpref' : c <+: (rest.map Prod.fst).flatten := ⟨s, hc2.symm⟩
        have htok' : ∀ t' ∈ rest, t'.1 = t'.2 ∨ ∀ x ∈ c, x ∉ t'.1 := by
          intro t' ht'
          rcases htok t' (List.mem_cons_of_mem t ht') with h1 | h2
          · exact Or.inl h1
          · refine Or.inr fun x hxc => h2 x ?_
            rw [hc1]
            exact List.mem_append_right _ hxc
        have hc_snd := prefix_flatten_preserved rest c
          (fun t' ht' => hne t' (List.mem_cons_of_mem t ht')) htok' hpref'
        rcases hc_snd with ⟨s', hs'⟩
        exact ⟨s', by rw [hc1, List.append_assoc, hs']⟩
    · exfalso
      have ht1_ne : t.1 ≠ [] := hne t List.mem_cons_self
      cases ht1 : t.1 with
      | nil => exact ht1_ne ht1
      | cons z zs =>
        rw [List.map_cons, List.flatten_cons, ht1, List.cons_append] at hpref
        rcases hpref with ⟨s, hs⟩
        have hyz : y = z := by simpa using congrArg List.head? hs
        exact hdisj y List.mem_cons_self (by rw [ht1, hyz]; exact List.mem_cons_self)

private lemma infix_flatten_preserved {V : Type*} :
    ∀ (toks : List (List V × List V)) (T : List V),
      (∀ t ∈ toks, t.1 ≠ []) →
      (∀ t ∈ toks, t.1 = t.2 ∨ ∀ x ∈ T, x ∉ t.1) →
      T <:+: (toks.map Prod.fst).flatten →
      T <:+: (toks.map Prod.snd).flatten
  | [], T, _, _, hinf => by simpa using hinf
  | t :: rest, [], _, _, _ => List.nil_infix
  | t :: rest, y :: T', hne, htok, hinf => by
    rw [List.map_cons, List.flatten_cons] at hinf ⊢
    rcases htok t List.mem_cons_self with heq | hdisj
    · rw [← heq]
      rcases hinf with ⟨a, b, hab⟩
      rcases List.append_eq_append_iff.mp (by simpa [List.append_assoc] using hab.symm) with
        ⟨c, hc1, hc2⟩ | ⟨c, hc1, hc2⟩
      · have hinf_rest : (y :: T') <:+: (rest.map Prod.fst).flatten :=
          ⟨c, b, by simpa [List.append_assoc] using hc2.symm⟩
        exact (infix_flatten_preserved rest (y :: T')
          (fun t' ht' => hne t' (List.mem_cons_of_mem t ht'))
          (fun t' ht' => htok t' (List.mem_cons_of_mem t ht')) hinf_rest).trans
            (List.suffix_append t.1 _).isInfix
      · have hc2' : (y :: T') ++ b = c ++ (rest.map Prod.fst).flatten := hc2
        rcases List.append_eq_append_iff.mp hc2' with ⟨d, hd1, hd2⟩ | ⟨d, hd1, hd2⟩
        · refine ⟨a, d ++ (rest.map Prod.snd).flatten, ?_⟩
          rw [← List.append_assoc, List.append_assoc a (y :: T') d, ← hd1, ← hc1]
        · have hd_pref : d <+: (rest.map Prod.fst).flatten := ⟨b, hd2.symm⟩
          have htok' : ∀ t' ∈ rest, t'.1 = t'.2 ∨ ∀ x ∈ d, x ∉ t'.1 := by
            intro t' ht'
            rcases htok t' (List.mem_cons_of_mem t ht') with h1 | h2
            · exact Or.inl h1
            · refine Or.inr fun x hxd => h2 x ?_
              rw [hd1]
              exact List.mem_append_right _ hxd
          obtain ⟨s', hs'⟩ := prefix_flatten_preserved rest d
            (fun t' ht' => hne t' (List.mem_cons_of_mem t ht')) htok' hd_pref
          refine ⟨a, s', ?_⟩
          rw [hd1, List.append_assoc, List.append_assoc, hs', ← List.append_assoc, hc1]
    · have hinf_rest : (y :: T') <:+: (rest.map Prod.fst).flatten :=
        infix_of_disjoint_append hinf (List.cons_ne_nil y T') hdisj
      exact (infix_flatten_preserved rest (y :: T')
        (fun t' ht' => hne t' (List.mem_cons_of_mem t ht'))
        (fun t' ht' => htok t' (List.mem_cons_of_mem t ht')) hinf_rest).trans
          (List.suffix_append t.2 _).isInfix

/-- **Single-root simultaneous multi-path replacement:**
Given a simple path `Q` avoiding `w` and a `MultiPathAbsorber G w S` whose base paths all occur as
undirected contiguous subpaths of `Q`, simultaneously replacing every base path by its absorbing
path yields a simple path `Q'` with the exact same endpoints, vertex set `insert w Q`, and
preserving every undirected contiguous subpath of `Q` disjoint from `S`. -/
lemma replace_multiPathAbsorber {V : Type*} {G : SimpleGraph V}
    {w : V} {S : Finset V} {Q : List V}
    (hQ : IsSimplePath G Q)
    (hwQ : w ∉ Q)
    (habs : MultiPathAbsorber G w S)
    (hsub : ∀ p ∈ habs.2.choose, IsUndirSubpath p.base.support Q) :
    ∃ Q' : List V,
      IsSimplePath G Q' ∧
      Q'.head? = Q.head? ∧
      Q'.getLast? = Q.getLast? ∧
      (∀ x : V, x ∈ Q' ↔ x = w ∨ x ∈ Q) ∧
      (∀ T : List V, IsUndirSubpath T Q → (∀ x ∈ T, x ∉ S) → IsUndirSubpath T Q') := by
  classical
  have hwS : w ∉ S := habs.1
  let parts : List (AbsorberPathPair G) := habs.2.choose
  have hparts := habs.2.choose_spec
  rcases hparts with ⟨hbase_pw, habs_pw, hbase_mem, habs_mem⟩
  let orient : AbsorberPathPair G → List V × List V := fun p =>
    if p.base.support <:+: Q then (p.base.support, p.abs.support)
    else (p.base.support.reverse, p.abs.support.reverse)
  let repls : List (List V × List V) := parts.map orient
  have horient_fst_mem : ∀ p : AbsorberPathPair G, ∀ x : V,
      x ∈ (orient p).1 ↔ x ∈ p.base.support := by
    intro p x
    dsimp only [orient]
    split_ifs <;> simp
  have horient_snd_mem : ∀ p : AbsorberPathPair G, ∀ x : V,
      x ∈ (orient p).2 ↔ x ∈ p.abs.support := by
    intro p x
    dsimp only [orient]
    split_ifs <;> simp
  have horient_inf : ∀ p ∈ parts, (orient p).1 ≠ [] ∧ (orient p).1 <:+: Q := by
    intro p hp
    dsimp only [orient]
    split_ifs with h
    · exact ⟨p.base.support_ne_nil, h⟩
    · refine ⟨List.reverse_ne_nil_iff.mpr p.base.support_ne_nil, ?_⟩
      exact (hsub p hp).resolve_left h
  have horient_ends : ∀ p : AbsorberPathPair G,
      (orient p).2 ≠ [] ∧
      (orient p).2.head? = (orient p).1.head? ∧
      (orient p).2.getLast? = (orient p).1.getLast? ∧
      IsSimplePath G (orient p).2 := by
    intro p
    have hbase_sp : IsSimplePath G p.base.support := IsSimplePath.of_walk p.base_isPath
    have habs_sp : IsSimplePath G p.abs.support := IsSimplePath.of_walk p.abs_isPath
    have hhd : p.abs.support.head? = p.base.support.head? := by
      rw [List.head?_eq_some_head p.abs.support_ne_nil,
        List.head?_eq_some_head p.base.support_ne_nil,
        Walk.head_support, Walk.head_support]
    have hlt : p.abs.support.getLast? = p.base.support.getLast? := by
      rw [List.getLast?_eq_some_getLast p.abs.support_ne_nil,
        List.getLast?_eq_some_getLast p.base.support_ne_nil,
        Walk.getLast_support, Walk.getLast_support]
    dsimp only [orient]
    split_ifs
    · exact ⟨habs_sp.1, hhd, hlt, habs_sp⟩
    · refine ⟨List.reverse_ne_nil_iff.mpr habs_sp.1, ?_, ?_, habs_sp.reverse⟩
      · rw [List.head?_reverse, List.head?_reverse, hlt]
      · rw [List.getLast?_reverse, List.getLast?_reverse, hhd]
  have hrepls_inf : ∀ r ∈ repls, r.1 ≠ [] ∧ r.1 <:+: Q := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
    exact horient_inf p hp
  have hrepls_disj1 : repls.Pairwise (fun r₁ r₂ => ∀ x, x ∈ r₁.1 → x ∉ r₂.1) := by
    rw [List.pairwise_map]
    refine hbase_pw.imp fun {p q} h x hx1 hx2 =>
      h x ((horient_fst_mem p x).mp hx1) ((horient_fst_mem q x).mp hx2)
  have hrepls_disj2 : repls.Pairwise (fun r₁ r₂ => ∀ x, x ∈ r₁.2 → x ∉ r₂.2) := by
    rw [List.pairwise_map]
    refine habs_pw.imp fun {p q} h x hx1 hx2 =>
      h x ((horient_snd_mem p x).mp hx1) ((horient_snd_mem q x).mp hx2)
  have hS_iff_repls1 : ∀ x : V, x ∈ S ↔ ∃ r ∈ repls, x ∈ r.1 := by
    intro x
    rw [hbase_mem x]
    simp only [repls, parts, List.mem_map, exists_exists_and_eq_and, horient_fst_mem]
  have hwS_iff_repls2 : ∀ x : V, x = w ∨ x ∈ S ↔ ∃ r ∈ repls, x ∈ r.2 := by
    intro x
    rw [habs_mem x]
    simp only [repls, parts, List.mem_map, exists_exists_and_eq_and, horient_snd_mem]
  obtain ⟨toks, hflat1, htoks_mem, htoks_cov, htoks_pw1⟩ :=
    exists_token_decomp Q.length Q (le_refl _) hQ.2.1 repls hrepls_inf hrepls_disj1
  let Q' : List V := (toks.map Prod.snd).flatten
  have htok_props : ∀ t ∈ toks,
      t.1 ≠ [] ∧ t.2 ≠ [] ∧ t.2.head? = t.1.head? ∧ t.2.getLast? = t.1.getLast? ∧
      IsSimplePath G t.2 := by
    intro t ht
    rcases htoks_mem t ht with ⟨v, _, _, rfl⟩ | htr
    · exact ⟨List.cons_ne_nil v [], List.cons_ne_nil v [], rfl, rfl, IsSimplePath.singleton G v⟩
    · rcases List.mem_map.mp htr with ⟨p, hp, rfl⟩
      have h1 := horient_inf p hp
      have h2 := horient_ends p
      exact ⟨h1.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
  have htoks_ne : toks ≠ [] := by
    intro hnil
    rw [hnil] at hflat1
    exact hQ.1 hflat1.symm
  have hnot_nil1 : [] ∉ toks.map Prod.fst := by
    rw [List.mem_map]
    rintro ⟨t, ht, ht1⟩
    exact (htok_props t ht).1 ht1
  have hnot_nil2 : [] ∉ toks.map Prod.snd := by
    rw [List.mem_map]
    rintro ⟨t, ht, ht2⟩
    exact (htok_props t ht).2.1 ht2
  have hQ'_ne : Q' ≠ [] := by
    cases h : toks with
    | nil => exact (htoks_ne h).elim
    | cons t rest =>
      have ht2 : t.2 ≠ [] := (htok_props t (h ▸ List.mem_cons_self)).2.1
      simpa [Q', h] using List.append_ne_nil_of_left_ne_nil ht2 (rest.map Prod.snd).flatten
  have hQ'_hd : Q'.head? = Q.head? := by
    have h1 := head?_flatten_of_ne_nil (toks.map Prod.fst) hnot_nil1 (by simpa using htoks_ne)
    have h2 := head?_flatten_of_ne_nil (toks.map Prod.snd) hnot_nil2 (by simpa using htoks_ne)
    rw [← hflat1, h1]
    dsimp only [Q']
    rw [h2, List.head_map, List.head_map]
    exact (htok_props (toks.head htoks_ne) (List.head_mem htoks_ne)).2.2.1
  have hQ'_lt : Q'.getLast? = Q.getLast? := by
    have h1 := getLast?_flatten_of_ne_nil (toks.map Prod.fst) hnot_nil1 (by simpa using htoks_ne)
    have h2 := getLast?_flatten_of_ne_nil (toks.map Prod.snd) hnot_nil2 (by simpa using htoks_ne)
    rw [← hflat1, h1]
    dsimp only [Q']
    rw [h2, List.getLast_map, List.getLast_map]
    exact (htok_props (toks.getLast htoks_ne) (List.getLast_mem htoks_ne)).2.2.2.1
  have hQ'_chain : Q'.IsChain G.Adj := by
    have hchain1 := (List.isChain_flatten hnot_nil1).mp (hflat1.symm ▸ hQ.2.2)
    refine (List.isChain_flatten hnot_nil2).mpr ⟨?_, ?_⟩
    · intro l hl
      rcases List.mem_map.mp hl with ⟨t, ht, rfl⟩
      exact (htok_props t ht).2.2.2.2.2.2
    · have hbridge1 : toks.IsChain (fun t₁ t₂ =>
          ∀ x ∈ t₁.1.getLast?, ∀ y ∈ t₂.1.head?, G.Adj x y) := by
        simpa [List.isChain_map] using hchain1.2
      rw [List.isChain_map]
      rw [List.isChain_iff_getElem] at hbridge1 ⊢
      intro i hi
      have ht₁ := htok_props toks[i] (List.getElem_mem (by omega))
      have ht₂ := htok_props toks[i + 1] (List.getElem_mem hi)
      intro x hx y hy
      rw [ht₁.2.2.2.1] at hx
      rw [ht₂.2.2.1] at hy
      exact hbridge1 i hi x hx y hy
  have hrepls_disj2_symm : ∀ a ∈ repls, ∀ b ∈ repls, a ≠ b → ∀ x, x ∈ a.2 → x ∉ b.2 :=
    fun a ha b hb hab => pairwise_of_symm_mem (fun h x hx1 hx2 => h x hx2 hx1) hrepls_disj2 ha hb hab
  have htoks_pw2 : toks.Pairwise (fun t₁ t₂ => List.Disjoint t₁.2 t₂.2) := by
    rw [List.pairwise_iff_getElem] at htoks_pw1 ⊢
    intro i j hi hj hij x hx1 hx2
    have hdisj1 := htoks_pw1 i j hi hj hij
    have ht1_mem := htoks_mem toks[i] (List.getElem_mem hi)
    have ht2_mem := htoks_mem toks[j] (List.getElem_mem hj)
    rcases ht1_mem with ⟨v1, hv1Q, hv1not, hv1eq⟩ | ht1r
    · rcases ht2_mem with ⟨v2, hv2Q, hv2not, hv2eq⟩ | ht2r
      · rw [hv1eq] at hx1 hdisj1
        rw [hv2eq] at hx2 hdisj1
        exact hdisj1 x hx1 hx2
      · rw [hv1eq] at hx1
        have hxv1 : x = v1 := List.mem_singleton.mp hx1
        subst hxv1
        rcases (hwS_iff_repls2 x).mpr ⟨toks[j], ht2r, hx2⟩ with rfl | hxS
        · exact hwQ hv1Q
        · rcases (hS_iff_repls1 x).mp hxS with ⟨r, hr, hxr⟩
          exact hv1not r hr hxr
    · rcases ht2_mem with ⟨v2, hv2Q, hv2not, hv2eq⟩ | ht2r
      · rw [hv2eq] at hx2
        have hxv2 : x = v2 := List.mem_singleton.mp hx2
        subst hxv2
        rcases (hwS_iff_repls2 x).mpr ⟨toks[i], ht1r, hx1⟩ with rfl | hxS
        · exact hwQ hv2Q
        · rcases (hS_iff_repls1 x).mp hxS with ⟨r, hr, hxr⟩
          exact hv2not r hr hxr
      · have hne : toks[i] ≠ toks[j] := by
          intro heq
          have hne1 : toks[i].1 ≠ [] := (htok_props toks[i] (List.getElem_mem hi)).1
          have hhd_mem := List.head_mem hne1
          exact hdisj1 _ hhd_mem (heq ▸ hhd_mem)
        exact hrepls_disj2_symm toks[i] ht1r toks[j] ht2r hne x hx1 hx2
  have hQ'_nd : Q'.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      rcases List.mem_map.mp hl with ⟨t, ht, rfl⟩
      exact (htok_props t ht).2.2.2.2.2.1
    · rw [List.pairwise_map]
      exact htoks_pw2
  have hS_sub_Q : ∀ x ∈ S, x ∈ Q := by
    intro x hxS
    rcases (hS_iff_repls1 x).mp hxS with ⟨r, hr, hxr⟩
    exact (hrepls_inf r hr).2.subset hxr
  have hQ'_mem : ∀ x : V, x ∈ Q' ↔ x = w ∨ x ∈ Q := by
    intro x
    simp only [Q', List.mem_flatten, List.mem_map, exists_exists_and_eq_and]
    constructor
    · rintro ⟨t, ht, hxt⟩
      rcases htoks_mem t ht with ⟨v, hvQ, _, rfl⟩ | htr
      · exact Or.inr (List.mem_singleton.mp hxt ▸ hvQ)
      · rcases (hwS_iff_repls2 x).mpr ⟨t, htr, hxt⟩ with rfl | hxS
        · exact Or.inl rfl
        · exact Or.inr (hS_sub_Q x hxS)
    · rintro (hxw | hxQ)
      · subst hxw
        rcases (hwS_iff_repls2 x).mp (Or.inl rfl) with ⟨r, hr, hwr⟩
        exact ⟨r, htoks_cov r hr, hwr⟩
      · by_cases hxS : x ∈ S
        · rcases (hwS_iff_repls2 x).mp (Or.inr hxS) with ⟨r, hr, hxr⟩
          exact ⟨r, htoks_cov r hr, hxr⟩
        · have hxflat : x ∈ (toks.map Prod.fst).flatten := hflat1.symm ▸ hxQ
          rw [List.mem_flatten] at hxflat
          rcases hxflat with ⟨l, hl, hxl⟩
          rcases List.mem_map.mp hl with ⟨t, ht, rfl⟩
          rcases htoks_mem t ht with ⟨v, _, _, rfl⟩ | htr
          · exact ⟨([v], [v]), ht, hxl⟩
          · exact (hxS ((hS_iff_repls1 x).mpr ⟨t, htr, hxl⟩)).elim
  have hQ'_pres : ∀ T : List V, IsUndirSubpath T Q → (∀ x ∈ T, x ∉ S) → IsUndirSubpath T Q' := by
    intro T hTQ hTdisj
    have hinf_pres : ∀ U : List V, U <:+: Q → (∀ x ∈ U, x ∉ S) → U <:+: Q' := by
      intro U hUQ hUdisj
      refine infix_flatten_preserved toks U
        (fun t ht => (htok_props t ht).1) ?_ (hflat1.symm ▸ hUQ)
      intro t ht
      rcases htoks_mem t ht with ⟨v, _, _, rfl⟩ | htr
      · exact Or.inl rfl
      · exact Or.inr fun x hxU hxt1 => hUdisj x hxU ((hS_iff_repls1 x).mpr ⟨t, htr, hxt1⟩)
    rcases hTQ with h1 | h2
    · exact Or.inl (hinf_pres T h1 hTdisj)
    · exact Or.inr (hinf_pres T.reverse h2 (fun x hx => hTdisj x (List.mem_reverse.mp hx)))
  exact ⟨Q', ⟨hQ'_ne, hQ'_nd, hQ'_chain⟩, hQ'_hd, hQ'_lt, hQ'_mem, hQ'_pres⟩

end PathListCalculus

/-! ## 4. Minimal Spanning Linear Forest & Hall Endpoint Matching -/

section LinearForestAndHall

/-- Endpoint finset of a path list `C` (empty for `[]`, singleton `{v}` for `[v]`, pair `{a, b}`
otherwise). -/
def pathEndpoints {W : Type*} [DecidableEq W] (C : List W) : Finset W :=
  C.head?.toFinset ∪ C.getLast?.toFinset

lemma mem_pathEndpoints {W : Type*} [DecidableEq W] {C : List W} {x : W} :
    x ∈ pathEndpoints C ↔ C.head? = some x ∨ C.getLast? = some x := by
  simp [pathEndpoints]

lemma card_pathEndpoints_le_two {W : Type*} [DecidableEq W] (C : List W) :
    (pathEndpoints C).card ≤ 2 := by
  have hopt : ∀ o : Option W, o.toFinset.card ≤ 1 := fun o => by cases o <;> simp
  calc (pathEndpoints C).card
      ≤ C.head?.toFinset.card + C.getLast?.toFinset.card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (hopt C.head?) (hopt C.getLast?)
    _ = 2 := rfl

lemma mem_of_mem_pathEndpoints {W : Type*} [DecidableEq W] {C : List W} {x : W}
    (hx : x ∈ pathEndpoints C) : x ∈ C := by
  rcases mem_pathEndpoints.mp hx with h | h
  · exact List.mem_of_head? h
  · exact List.mem_of_getLast? h

/-- The union of endpoints across all component paths of a linear forest `F`. -/
def forestEndpoints {W : Type*} [DecidableEq W] (F : List (List W)) : Finset W :=
  F.toFinset.biUnion pathEndpoints

lemma mem_forestEndpoints {W : Type*} [DecidableEq W] {F : List (List W)} {x : W} :
    x ∈ forestEndpoints F ↔ ∃ C ∈ F, x ∈ pathEndpoints C := by
  simp [forestEndpoints]

/-- `F` is a spanning linear forest of `V₀` in `H` containing every path of `P_all` as an
undirected contiguous subpath of some component path of `F`. -/
def IsSpanningLinearForest {W : Type*} (H : SimpleGraph W) (V₀ : Finset W)
    (P_all : List (List W)) (F : List (List W)) : Prop :=
  (∀ C ∈ F, IsSimplePath H C) ∧
  F.Pairwise (fun C₁ C₂ => ∀ x, x ∈ C₁ → x ∉ C₂) ∧
  (∀ x : W, x ∈ V₀ ↔ ∃ C ∈ F, x ∈ C) ∧
  (∀ P ∈ P_all, ∃ C ∈ F, IsUndirSubpath P C)

/-- **Minimal Spanning Linear Forest & Independent-Half Endpoint Property:**
Given pairwise vertex-disjoint simple paths `P_all` inside `V₀`, there exists a spanning linear
forest `F₀` of `V₀` containing `P_all` with minimum component count; its distinct component
endpoints are pairwise nonadjacent in `H`, and every `Y ⊆ forestEndpoints F₀` contains an
independent set `I ⊆ Y` with `Y.card ≤ 2 * I.card`. -/
theorem minimal_linear_forest_endpoints {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (V₀ : Finset W) (P_all : List (List W))
    (hP_sp : ∀ P ∈ P_all, IsSimplePath H P)
    (hP_sub : ∀ P ∈ P_all, ∀ x ∈ P, x ∈ V₀)
    (hP_disj : P_all.Pairwise (fun P₁ P₂ => ∀ x, x ∈ P₁ → x ∉ P₂)) :
    ∃ F₀ : List (List W),
      IsSpanningLinearForest H V₀ P_all F₀ ∧
      (∀ F' : List (List W), IsSpanningLinearForest H V₀ P_all F' → F₀.length ≤ F'.length) ∧
      F₀.length ≤ V₀.card ∧
      (∀ (i j : Fin F₀.length), i ≠ j →
        ∀ x ∈ pathEndpoints F₀[i], ∀ y ∈ pathEndpoints F₀[j], ¬ H.Adj x y) ∧
      (∀ Y : Finset W, Y ⊆ forestEndpoints F₀ →
        ∃ I : Finset W, I ⊆ Y ∧ IsIndepSet H I ∧ Y.card ≤ 2 * I.card) := by
  classical
  -- Step 1: Existence of an initial spanning linear forest by adding uncovered singletons.
  let covered : Finset W := V₀.filter (fun x => ∃ P ∈ P_all, x ∈ P)
  let uncov : List W := (V₀ \ covered).toList
  let F_init : List (List W) := P_all ++ uncov.map (fun x => [x])
  have hF_init : IsSpanningLinearForest H V₀ P_all F_init := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro C hC
      rcases List.mem_append.mp hC with hCP | hCU
      · exact hP_sp C hCP
      · rcases List.mem_map.mp hCU with ⟨x, _, rfl⟩
        exact IsSimplePath.singleton H x
    · rw [List.pairwise_append]
      refine ⟨hP_disj, ?_, ?_⟩
      · rw [List.pairwise_map]
        refine (Finset.nodup_toList (V₀ \ covered)).imp fun {x y} hne z hz1 hz2 => ?_
        exact hne ((List.mem_singleton.mp hz1).symm.trans (List.mem_singleton.mp hz2))
      · intro P hP C hC z hzP hzC
        rcases List.mem_map.mp hC with ⟨x, hx, rfl⟩
        have hzx : z = x := List.mem_singleton.mp hzC
        subst hzx
        have hx_diff : z ∈ V₀ \ covered := Finset.mem_toList.mp hx
        have hnotcov : z ∉ covered := (Finset.mem_sdiff.mp hx_diff).2
        exact hnotcov (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx_diff).1, P, hP, hzP⟩)
    · intro x
      constructor
      · intro hxV₀
        by_cases hxc : x ∈ covered
        · rcases (Finset.mem_filter.mp hxc).2 with ⟨P, hP, hxP⟩
          exact ⟨P, List.mem_append_left _ hP, hxP⟩
        · refine ⟨[x], List.mem_append_right _ ?_, List.mem_cons_self⟩
          exact List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hxV₀, hxc⟩))
      · rintro ⟨C, hC, hxC⟩
        rcases List.mem_append.mp hC with hCP | hCU
        · exact hP_sub C hCP x hxC
        · rcases List.mem_map.mp hCU with ⟨y, hy, rfl⟩
          have hxy : x = y := List.mem_singleton.mp hxC
          exact hxy ▸ (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1
    · intro P hP
      exact ⟨P, List.mem_append_left _ hP, IsUndirSubpath.refl P⟩
  -- Step 2: Choose a minimum-length spanning linear forest `F₀`.
  have hex_len : ∃ k : ℕ, ∃ F : List (List W), IsSpanningLinearForest H V₀ P_all F ∧ F.length = k :=
    ⟨F_init.length, F_init, hF_init, rfl⟩
  let kMin : ℕ := Nat.find hex_len
  obtain ⟨F₀, hF₀, hF₀_len⟩ := Nat.find_spec hex_len
  have hF₀_min : ∀ F' : List (List W), IsSpanningLinearForest H V₀ P_all F' → F₀.length ≤ F'.length := by
    intro F' hF'
    rw [hF₀_len]
    exact Nat.find_min' hex_len ⟨F', hF', rfl⟩
  have hF₀_pw_symm : ∀ (i j : Fin F₀.length), i ≠ j → ∀ z, z ∈ F₀[i] → z ∉ F₀[j] :=
    fun i j hij => pairwise_of_symm_getElem (fun h z hz1 hz2 => h z hz2 hz1) hF₀.2.1 hij
  -- Step 3: Component count is at most `V₀.card`.
  have hF₀_card : F₀.length ≤ V₀.card := by
    let headOf : Fin F₀.length → W := fun i => F₀[i].head (hF₀.1 F₀[i] (List.getElem_mem i.2)).1
    have hhead_mem : ∀ i : Fin F₀.length, headOf i ∈ V₀ := fun i =>
      (hF₀.2.2.1 _).mpr ⟨F₀[i], List.getElem_mem i.2, List.head_mem _⟩
    have hhead_inj : Function.Injective headOf := by
      intro i j hij
      by_contra hne
      have h1 : headOf i ∈ F₀[i] := List.head_mem _
      have h2 : headOf i ∈ F₀[j] := hij ▸ List.head_mem _
      exact hF₀_pw_symm i j hne (headOf i) h1 h2
    calc F₀.length = (Finset.univ : Finset (Fin F₀.length)).card := by simp
      _ = (Finset.univ.image headOf).card := (Finset.card_image_of_injective _ hhead_inj).symm
      _ ≤ V₀.card := Finset.card_le_card (by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
          exact hhead_mem i)
  -- Step 4: Distinct component endpoints are nonadjacent in `H`.
  have hF₀_nonadj : ∀ (i j : Fin F₀.length), i ≠ j →
      ∀ x ∈ pathEndpoints F₀[i], ∀ y ∈ pathEndpoints F₀[j], ¬ H.Adj x y := by
    intro i j hij x hx y hy hadj
    have hCi : IsSimplePath H F₀[i] := hF₀.1 F₀[i] (List.getElem_mem i.2)
    have hCj : IsSimplePath H F₀[j] := hF₀.1 F₀[j] (List.getElem_mem j.2)
    let C₁ : List W := if F₀[i].getLast? = some x then F₀[i] else F₀[i].reverse
    let C₂ : List W := if F₀[j].head? = some y then F₀[j] else F₀[j].reverse
    have hC₁_sp : IsSimplePath H C₁ := by
      dsimp only [C₁]; split_ifs <;> [exact hCi; exact hCi.reverse]
    have hC₂_sp : IsSimplePath H C₂ := by
      dsimp only [C₂]; split_ifs <;> [exact hCj; exact hCj.reverse]
    have hC₁_last : C₁.getLast? = some x := by
      dsimp only [C₁]
      split_ifs with h
      · exact h
      · rw [List.getLast?_reverse]
        exact (mem_pathEndpoints.mp hx).resolve_right h
    have hC₂_head : C₂.head? = some y := by
      dsimp only [C₂]
      split_ifs with h
      · exact h
      · rw [List.head?_reverse]
        exact (mem_pathEndpoints.mp hy).resolve_left h
    have hC₁_mem : ∀ z, z ∈ C₁ ↔ z ∈ F₀[i] := by
      intro z; dsimp only [C₁]; split_ifs <;> simp
    have hC₂_mem : ∀ z, z ∈ C₂ ↔ z ∈ F₀[j] := by
      intro z; dsimp only [C₂]; split_ifs <;> simp
    have hC₁C₂_disj : ∀ z ∈ C₁, z ∉ C₂ := fun z hz1 hz2 =>
      hF₀_pw_symm i j hij z ((hC₁_mem z).mp hz1) ((hC₂_mem z).mp hz2)
    let Cmerged : List W := C₁ ++ C₂
    have hCmerged_sp : IsSimplePath H Cmerged := by
      refine hC₁_sp.append hC₂_sp hC₁C₂_disj fun a ha b hb => ?_
      rw [hC₁_last] at ha
      rw [hC₂_head] at hb
      have ha' : a = x := (Option.mem_some_iff.mp ha).symm
      have hb' : b = y := (Option.mem_some_iff.mp hb).symm
      exact ha' ▸ hb' ▸ hadj
    let restIdxs : List (Fin F₀.length) := ((Finset.univ.erase i).erase j).toList
    have hrest_mem : ∀ k : Fin F₀.length, k ∈ restIdxs ↔ k ≠ i ∧ k ≠ j := by
      intro k
      simp [restIdxs, and_comm]
    let F' : List (List W) := Cmerged :: restIdxs.map (fun k => F₀[k])
    have hF'_valid : IsSpanningLinearForest H V₀ P_all F' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro C hC
        rcases List.mem_cons.mp hC with rfl | hCr
        · exact hCmerged_sp
        · rcases List.mem_map.mp hCr with ⟨k, _, rfl⟩
          exact hF₀.1 F₀[k] (List.getElem_mem k.2)
      · rw [List.pairwise_cons]
        refine ⟨?_, ?_⟩
        · intro C hC z hzM hzC
          rcases List.mem_map.mp hC with ⟨k, hk, rfl⟩
          have hki : k ≠ i := (hrest_mem k).mp hk |>.1
          have hkj : k ≠ j := (hrest_mem k).mp hk |>.2
          rcases List.mem_append.mp hzM with hz1 | hz2
          · exact hF₀_pw_symm i k hki.symm z ((hC₁_mem z).mp hz1) hzC
          · exact hF₀_pw_symm j k hkj.symm z ((hC₂_mem z).mp hz2) hzC
        · rw [List.pairwise_map]
          exact (Finset.nodup_toList _).imp fun {k₁ k₂} hne => hF₀_pw_symm k₁ k₂ hne
      · intro z
        rw [hF₀.2.2.1 z]
        constructor
        · rintro ⟨C, hC, hzC⟩
          rcases List.mem_iff_getElem.mp hC with ⟨idx, hidx, rfl⟩
          let k : Fin F₀.length := ⟨idx, hidx⟩
          by_cases hki : k = i
          · subst hki
            exact ⟨Cmerged, List.mem_cons_self, List.mem_append_left _ ((hC₁_mem z).mpr hzC)⟩
          · by_cases hkj : k = j
            · subst hkj
              exact ⟨Cmerged, List.mem_cons_self, List.mem_append_right _ ((hC₂_mem z).mpr hzC)⟩
            · exact ⟨F₀[k], List.mem_cons_of_mem _ (List.mem_map_of_mem ((hrest_mem k).mpr ⟨hki, hkj⟩)), hzC⟩
        · rintro ⟨C, hC, hzC⟩
          rcases List.mem_cons.mp hC with rfl | hCr
          · rcases List.mem_append.mp hzC with hz1 | hz2
            · exact ⟨F₀[i], List.getElem_mem i.2, (hC₁_mem z).mp hz1⟩
            · exact ⟨F₀[j], List.getElem_mem j.2, (hC₂_mem z).mp hz2⟩
          · rcases List.mem_map.mp hCr with ⟨k, _, rfl⟩
            exact ⟨F₀[k], List.getElem_mem k.2, hzC⟩
      · intro P hP
        rcases hF₀.2.2.2 P hP with ⟨C, hC, hPC⟩
        rcases List.mem_iff_getElem.mp hC with ⟨idx, hidx, rfl⟩
        let k : Fin F₀.length := ⟨idx, hidx⟩
        by_cases hki : k = i
        · subst hki
          have hPC₁ : IsUndirSubpath P C₁ := by
            dsimp only [C₁]
            split_ifs
            · exact hPC
            · exact IsUndirSubpath.reverse_right.mpr hPC
          exact ⟨Cmerged, List.mem_cons_self, hPC₁.append_left⟩
        · by_cases hkj : k = j
          · subst hkj
            have hPC₂ : IsUndirSubpath P C₂ := by
              dsimp only [C₂]
              split_ifs
              · exact hPC
              · exact IsUndirSubpath.reverse_right.mpr hPC
            exact ⟨Cmerged, List.mem_cons_self, hPC₂.append_right⟩
          · exact ⟨F₀[k], List.mem_cons_of_mem _ (List.mem_map_of_mem ((hrest_mem k).mpr ⟨hki, hkj⟩)), hPC⟩
    have hlen_lt : F'.length < F₀.length := by
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hcard_rest : restIdxs.length = F₀.length - 2 := by
        dsimp only [restIdxs]
        rw [Finset.length_toList, Finset.card_erase_of_mem hj_mem,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
      have hge2 : 2 ≤ F₀.length := by
        have h1 : i.1 < F₀.length := i.2
        have h2 : j.1 < F₀.length := j.2
        have h3 : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
        omega
      simp only [F', List.length_cons, List.length_map, hcard_rest]
      omega
    exact (not_lt_of_ge (hF₀_min F' hF'_valid)) hlen_lt
  -- Step 5: Independent-half property on `forestEndpoints F₀`.
  have hF₀_half : ∀ Y : Finset W, Y ⊆ forestEndpoints F₀ →
      ∃ I : Finset W, I ⊆ Y ∧ IsIndepSet H I ∧ Y.card ≤ 2 * I.card := by
    intro Y hY
    let rep : Finset (Fin F₀.length) :=
      Finset.univ.filter (fun i => (Y ∩ pathEndpoints F₀[i]).Nonempty)
    let pick : Fin F₀.length → W := fun i =>
      if h : (Y ∩ pathEndpoints F₀[i]).Nonempty then h.choose else F₀[i].head (hF₀.1 F₀[i] (List.getElem_mem i.2)).1
    have hpick_mem : ∀ i ∈ rep, pick i ∈ Y ∧ pick i ∈ pathEndpoints F₀[i] := by
      intro i hi
      have hne : (Y ∩ pathEndpoints F₀[i]).Nonempty := (Finset.mem_filter.mp hi).2
      have hspec := hne.choose_spec
      dsimp only [pick]
      rw [dif_pos hne]
      exact Finset.mem_inter.mp hspec
    let I : Finset W := rep.image pick
    have hpick_inj : Set.InjOn pick (rep : Set (Fin F₀.length)) := by
      intro i hi j hj hij
      by_contra hne
      have h1 : pick i ∈ F₀[i] := mem_of_mem_pathEndpoints (hpick_mem i hi).2
      have h2 : pick i ∈ F₀[j] := hij ▸ mem_of_mem_pathEndpoints (hpick_mem j hj).2
      exact hF₀_pw_symm i j hne (pick i) h1 h2
    refine ⟨I, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact (hpick_mem i hi).1
    · rw [isIndepSet_iff]
      intro u hu v hv hadj
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      by_cases hij : i = j
      · subst hij; exact H.loopless.irrefl _ hadj
      · exact hF₀_nonadj i j hij (pick i) (hpick_mem i hi).2 (pick j) (hpick_mem j hj).2 hadj
    · have hIcard : I.card = rep.card := Finset.card_image_of_injOn hpick_inj
      have hYsub : Y ⊆ rep.biUnion (fun i => pathEndpoints F₀[i]) := by
        intro y hy
        rcases mem_forestEndpoints.mp (hY hy) with ⟨C, hC, hyC⟩
        rcases List.mem_iff_getElem.mp hC with ⟨idx, hidx, rfl⟩
        let i : Fin F₀.length := ⟨idx, hidx⟩
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨y, Finset.mem_inter.mpr ⟨hy, hyC⟩⟩⟩, hyC⟩
      calc Y.card
          ≤ (rep.biUnion (fun i => pathEndpoints F₀[i])).card := Finset.card_le_card hYsub
        _ ≤ ∑ i ∈ rep, (pathEndpoints F₀[i]).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ rep, 2 := Finset.sum_le_sum fun i _ => card_pathEndpoints_le_two F₀[i]
        _ = 2 * rep.card := by simp [mul_comm]
        _ = 2 * I.card := by rw [hIcard]
  exact ⟨F₀, hF₀, hF₀_min, hF₀_card, hF₀_nonadj, hF₀_half⟩

/-- **Hall Matching of Forest Endpoints into a Reservoir Layer:**
Combining the independent-half property of `E₀` with the layer expansion
`2 * |I| ≤ |extNeighbors H I ∩ R_i|` via Hall's Marriage Theorem yields an injective matching
`M : E₀ ↪ R_i` with `H.Adj x (M x)` for all `x ∈ E₀`. -/
theorem exists_endpoint_matching {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (E₀ R_i : Finset W)
    (hHalf : ∀ Y : Finset W, Y ⊆ E₀ →
      ∃ I : Finset W, I ⊆ Y ∧ IsIndepSet H I ∧ Y.card ≤ 2 * I.card)
    (hExpand : ∀ I : Finset W, I ⊆ E₀ → IsIndepSet H I →
      2 * I.card ≤ (extNeighbors H I ∩ R_i).card) :
    ∃ M : {x : W // x ∈ E₀} ↪ {r : W // r ∈ R_i},
      ∀ x : {x : W // x ∈ E₀}, H.Adj x.1 (M x).1 := by
  classical
  let t : {x : W // x ∈ E₀} → Finset {r : W // r ∈ R_i} :=
    fun x => Finset.univ.filter (fun r => H.Adj x.1 r.1)
  have hHall : ∀ s : Finset {x : W // x ∈ E₀}, s.card ≤ (s.biUnion t).card := by
    intro s
    let Y : Finset W := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have hYsub : Y ⊆ E₀ := by
      intro w hw
      rcases Finset.mem_map.mp hw with ⟨x, _, rfl⟩
      exact x.2
    obtain ⟨I, hIY, hIind, hYcard⟩ := hHalf Y hYsub
    have hExp := hExpand I (hIY.trans hYsub) hIind
    have hsub : extNeighbors H I ∩ R_i ⊆ (s.biUnion t).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro r hr
      rcases Finset.mem_inter.mp hr with ⟨hrN, hrR⟩
      rcases (mem_extNeighbors.mp hrN).2 with ⟨x, hxI, hadj⟩
      rcases Finset.mem_map.mp (hIY hxI) with ⟨x', hx's, rfl⟩
      refine Finset.mem_map.mpr ⟨⟨r, hrR⟩, ?_, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨x', hx's, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
    calc s.card = Y.card := (Finset.card_map _).symm
      _ ≤ 2 * I.card := hYcard
      _ ≤ (extNeighbors H I ∩ R_i).card := hExp
      _ ≤ ((s.biUnion t).map ⟨Subtype.val, Subtype.val_injective⟩).card := Finset.card_le_card hsub
      _ = (s.biUnion t).card := Finset.card_map _
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  exact ⟨⟨f, hfinj⟩, fun x => (Finset.mem_filter.mp (hfmem x)).2⟩

end LinearForestAndHall

/-! ## 5. Iterative Gallai Halving, Menger Closure, & Simultaneous Multi-Path Absorption -/

section HamiltonAssembly

/-- One round of exact Gallai halving on a forest `F` using a fresh `1`-tough layer `R_i` and an
endpoint matching `M : E₀ ↪ R_i`. Reduces the component count from `m` to `⌈m / 2⌉ = (m + 1) / 2`
while keeping all endpoints in `E₀`, covering every previous vertex, and preserving every
undirected contiguous subpath of `F`. -/
private lemma gallai_halving_step
    (hGallai : GallaiAPathHyp.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (U E₀ R_i : Finset V)
    (hdisjUR : Disjoint U R_i)
    (hTough : IsTough (G.induce (R_i : Set V)) 1)
    (M : {x : V // x ∈ E₀} ↪ {r : V // r ∈ R_i})
    (hMadj : ∀ x : {x : V // x ∈ E₀}, G.Adj x.1 (M x).1)
    (F : List (List V))
    (hF_sp : ∀ C ∈ F, IsSimplePath G C)
    (hF_pw : F.Pairwise (fun C₁ C₂ => ∀ x, x ∈ C₁ → x ∉ C₂))
    (hF_sub : ∀ C ∈ F, ∀ x ∈ C, x ∈ U)
    (hF_ends : ∀ C ∈ F, ∀ x ∈ pathEndpoints C, x ∈ E₀) :
    ∃ F' : List (List V),
      F'.length = (F.length + 1) / 2 ∧
      (∀ C ∈ F', IsSimplePath G C) ∧
      F'.Pairwise (fun C₁ C₂ => ∀ x, x ∈ C₁ → x ∉ C₂) ∧
      (∀ C ∈ F', ∀ x ∈ C, x ∈ U ∪ R_i) ∧
      (∀ C ∈ F', ∀ x ∈ pathEndpoints C, x ∈ E₀) ∧
      (∀ C ∈ F, ∀ x ∈ C, ∃ C' ∈ F', x ∈ C') ∧
      (∀ P : List V, (∃ C ∈ F, IsUndirSubpath P C) → ∃ C' ∈ F', IsUndirSubpath P C') := by
  classical
  let m : ℕ := F.length
  let k : ℕ := m / 2
  have hF_pw_symm : ∀ (i j : Fin m), i ≠ j → ∀ z, z ∈ F[i] → z ∉ F[j] :=
    fun i j hij => pairwise_of_symm_getElem (fun h z hz1 hz2 => h z hz2 hz1) hF_pw hij
  let headIdx : Fin m → V := fun i => F[i].head (hF_sp F[i] (List.getElem_mem i.2)).1
  have hhead_end : ∀ i : Fin m, headIdx i ∈ pathEndpoints F[i] := fun i =>
    mem_pathEndpoints.mpr (Or.inl (List.head?_eq_some_head _))
  have hhead_E₀ : ∀ i : Fin m, headIdx i ∈ E₀ := fun i =>
    hF_ends F[i] (List.getElem_mem i.2) (headIdx i) (hhead_end i)
  let φ : Fin m → {r : V // r ∈ R_i} := fun i => M ⟨headIdx i, hhead_E₀ i⟩
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    have hhead_eq : headIdx i = headIdx j :=
      congrArg Subtype.val (M.injective hij)
    by_contra hne
    exact hF_pw_symm i j hne (headIdx i) (List.head_mem _) (hhead_eq ▸ List.head_mem _)
  let A : Finset {r : V // r ∈ R_i} := Finset.univ.image φ
  have hA_card : A.card = m := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨paths0, hpaths0_pw⟩ := exact_gallai_halving_of_one_tough hGallai hTough A
  let paths : Fin k → APath (G.induce (R_i : Set V)) A :=
    fun r => paths0 ⟨r.1, by rw [hA_card]; exact r.2⟩
  have hpaths_pw : Pairwise (fun r₁ r₂ : Fin k =>
      ∀ x, x ∈ (paths r₁).walk.support → x ∉ (paths r₂).walk.support) := by
    intro r₁ r₂ hne
    exact hpaths0_pw (fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq)))
  have hsrc_ex : ∀ r : Fin k, ∃ i : Fin m, φ i = (paths r).src := fun r => by
    rcases Finset.mem_image.mp (paths r).src_mem with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  have hdst_ex : ∀ r : Fin k, ∃ i : Fin m, φ i = (paths r).dst := fun r => by
    rcases Finset.mem_image.mp (paths r).dst_mem with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  let a : Fin k → Fin m := fun r => (hsrc_ex r).choose
  let b : Fin k → Fin m := fun r => (hdst_ex r).choose
  have ha_spec : ∀ r : Fin k, φ (a r) = (paths r).src := fun r => (hsrc_ex r).choose_spec
  have hb_spec : ∀ r : Fin k, φ (b r) = (paths r).dst := fun r => (hdst_ex r).choose_spec
  have hab_ne : ∀ r₁ r₂ : Fin k, a r₁ ≠ b r₂ := by
    intro r₁ r₂ heq
    have hφeq : (paths r₁).src = (paths r₂).dst := (ha_spec r₁).symm.trans (by rw [heq, hb_spec])
    by_cases hr : r₁ = r₂
    · subst hr; exact (paths r₁).ne hφeq
    · refine hpaths_pw hr (paths r₁).src (paths r₁).walk.start_mem_support ?_
      rw [hφeq]
      exact (paths r₂).walk.end_mem_support
  have ha_inj : Function.Injective a := by
    intro r₁ r₂ heq
    by_contra hne
    have hφeq : (paths r₁).src = (paths r₂).src := (ha_spec r₁).symm.trans (by rw [heq, ha_spec])
    refine hpaths_pw hne (paths r₁).src (paths r₁).walk.start_mem_support ?_
    rw [hφeq]
    exact (paths r₂).walk.start_mem_support
  have hb_inj : Function.Injective b := by
    intro r₁ r₂ heq
    by_contra hne
    have hφeq : (paths r₁).dst = (paths r₂).dst := (hb_spec r₁).symm.trans (by rw [heq, hb_spec])
    refine hpaths_pw hne (paths r₁).dst (paths r₁).walk.end_mem_support ?_
    rw [hφeq]
    exact (paths r₂).walk.end_mem_support
  let emb : G.induce (R_i : Set V) ↪g G := Embedding.induce _
  let γ : Fin k → List V := fun r => (paths r).walk.support.map emb
  have hγ_sp : ∀ r : Fin k, IsSimplePath G (γ r) := fun r =>
    (IsSimplePath.of_walk (paths r).isPath).map_embedding emb
  have hγ_sub : ∀ r : Fin k, ∀ x ∈ γ r, x ∈ R_i := by
    intro r x hx
    rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
    exact y.2
  have hγ_hd : ∀ r : Fin k, (γ r).head? = some (φ (a r)).1 := by
    intro r
    rw [List.head?_eq_some_head (hγ_sp r).1, List.head_map, Walk.head_support, ← ha_spec r]
    rfl
  have hγ_lt : ∀ r : Fin k, (γ r).getLast? = some (φ (b r)).1 := by
    intro r
    rw [List.getLast?_eq_some_getLast (hγ_sp r).1, List.getLast_map, Walk.getLast_support, ← hb_spec r]
    rfl
  have hγ_disj : Pairwise (fun r₁ r₂ : Fin k => ∀ x, x ∈ γ r₁ → x ∉ γ r₂) := by
    intro r₁ r₂ hne x hx1 hx2
    rcases List.mem_map.mp hx1 with ⟨y₁, hy₁, rfl⟩
    rcases List.mem_map.mp hx2 with ⟨y₂, hy₂, hyEq⟩
    exact hpaths_pw hne y₁ hy₁ (emb.injective hyEq ▸ hy₂)
  let merge : Fin k → List V := fun r => F[a r].reverse ++ γ r ++ F[b r]
  have hmerge_sp : ∀ r : Fin k, IsSimplePath G (merge r) := by
    intro r
    have hFa := hF_sp F[a r] (List.getElem_mem (a r).2)
    have hFb := hF_sp F[b r] (List.getElem_mem (b r).2)
    have hdisj1 : ∀ x ∈ F[a r].reverse, x ∉ γ r := fun x hx1 hx2 =>
      Finset.disjoint_left.mp hdisjUR
        (hF_sub F[a r] (List.getElem_mem (a r).2) x (List.mem_reverse.mp hx1))
        (hγ_sub r x hx2)
    have hadj1 : ∀ x ∈ F[a r].reverse.getLast?, ∀ y ∈ (γ r).head?, G.Adj x y := by
      intro x hx y hy
      rw [List.getLast?_reverse, List.head?_eq_some_head hFa.1] at hx
      rw [hγ_hd r] at hy
      have hx' : x = headIdx (a r) := (Option.mem_some_iff.mp hx).symm
      have hy' : y = (φ (a r)).1 := (Option.mem_some_iff.mp hy).symm
      exact hx' ▸ hy' ▸ hMadj ⟨headIdx (a r), hhead_E₀ (a r)⟩
    have hleft : IsSimplePath G (F[a r].reverse ++ γ r) :=
      hFa.reverse.append (hγ_sp r) hdisj1 hadj1
    have hdisj2 : ∀ x ∈ F[a r].reverse ++ γ r, x ∉ F[b r] := by
      intro x hx1 hx2
      rcases List.mem_append.mp hx1 with hxa | hxγ
      · exact hF_pw_symm (a r) (b r) (hab_ne r r) x (List.mem_reverse.mp hxa) hx2
      · exact Finset.disjoint_left.mp hdisjUR
          (hF_sub F[b r] (List.getElem_mem (b r).2) x hx2) (hγ_sub r x hxγ)
    have hadj2 : ∀ x ∈ (F[a r].reverse ++ γ r).getLast?, ∀ y ∈ F[b r].head?, G.Adj x y := by
      intro x hx y hy
      rw [List.getLast?_append_of_ne_nil _ (hγ_sp r).1, hγ_lt r] at hx
      rw [List.head?_eq_some_head hFb.1] at hy
      have hx' : x = (φ (b r)).1 := (Option.mem_some_iff.mp hx).symm
      have hy' : y = headIdx (b r) := (Option.mem_some_iff.mp hy).symm
      exact hx' ▸ hy' ▸ (hMadj ⟨headIdx (b r), hhead_E₀ (b r)⟩).symm
    exact hleft.append hFb hdisj2 hadj2
  have hmerge_sub : ∀ r : Fin k, ∀ x ∈ merge r, x ∈ U ∪ R_i := by
    intro r x hx
    rcases List.mem_append.mp hx with hx1 | hxb
    · rcases List.mem_append.mp hx1 with hxa | hxγ
      · exact Finset.mem_union_left _ (hF_sub F[a r] (List.getElem_mem (a r).2) x (List.mem_reverse.mp hxa))
      · exact Finset.mem_union_right _ (hγ_sub r x hxγ)
    · exact Finset.mem_union_left _ (hF_sub F[b r] (List.getElem_mem (b r).2) x hxb)
  have hmerge_ends : ∀ r : Fin k, ∀ x ∈ pathEndpoints (merge r), x ∈ E₀ := by
    intro r x hx
    have hFa := hF_sp F[a r] (List.getElem_mem (a r).2)
    have hFb := hF_sp F[b r] (List.getElem_mem (b r).2)
    rcases mem_pathEndpoints.mp hx with hhd | hlt
    · have hne1 : F[a r].reverse ≠ [] := List.reverse_ne_nil_iff.mpr hFa.1
      dsimp only [merge] at hhd
      rw [List.append_assoc, List.head?_append_of_ne_nil _ hne1, List.head?_reverse] at hhd
      exact hF_ends F[a r] (List.getElem_mem (a r).2) x (mem_pathEndpoints.mpr (Or.inr hhd))
    · dsimp only [merge] at hlt
      rw [List.getLast?_append_of_ne_nil _ hFb.1] at hlt
      exact hF_ends F[b r] (List.getElem_mem (b r).2) x (mem_pathEndpoints.mpr (Or.inr hlt))
  let used : Finset (Fin m) := (Finset.univ.image a) ∪ (Finset.univ.image b)
  have hused_card : used.card = 2 * k := by
    have hdisj_ab : Disjoint (Finset.univ.image a) (Finset.univ.image b) := by
      rw [Finset.disjoint_left]
      intro idx h1 h2
      rcases Finset.mem_image.mp h1 with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨r₂, _, heq⟩
      exact hab_ne r₁ r₂ heq.symm
    rw [Finset.card_union_of_disjoint hdisj_ab,
      Finset.card_image_of_injective _ ha_inj,
      Finset.card_image_of_injective _ hb_inj,
      Finset.card_univ, Fintype.card_fin]
    omega
  let leftoverIdxs : List (Fin m) := (Finset.univ \ used).toList
  have hleft_len : leftoverIdxs.length = m - 2 * k := by
    dsimp only [leftoverIdxs]
    rw [Finset.length_toList, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, hused_card]
  let mergedList : List (List V) := (List.finRange k).map merge
  let leftoverList : List (List V) := leftoverIdxs.map (fun i => F[i])
  let F' : List (List V) := mergedList ++ leftoverList
  refine ⟨F', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [F', mergedList, leftoverList, List.length_append, List.length_map,
      List.length_finRange, hleft_len]
    omega
  · intro C hC
    rcases List.mem_append.mp hC with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨r, _, rfl⟩
      exact hmerge_sp r
    · rcases List.mem_map.mp h2 with ⟨i, _, rfl⟩
      exact hF_sp F[i] (List.getElem_mem i.2)
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine (List.nodup_finRange k).imp fun {r₁ r₂} hne x hx1 hx2 => ?_
      rcases List.mem_append.mp hx1 with hx1l | hx1b <;>
        rcases List.mem_append.mp hx2 with hx2l | hx2b
      · rcases List.mem_append.mp hx1l with hx1a | hx1γ <;>
          rcases List.mem_append.mp hx2l with hx2a | hx2γ
        · exact hF_pw_symm (a r₁) (a r₂) (ha_inj.ne hne) x
            (List.mem_reverse.mp hx1a) (List.mem_reverse.mp hx2a)
        · exact Finset.disjoint_left.mp hdisjUR
            (hF_sub F[a r₁] (List.getElem_mem (a r₁).2) x (List.mem_reverse.mp hx1a))
            (hγ_sub r₂ x hx2γ)
        · exact Finset.disjoint_left.mp hdisjUR
            (hF_sub F[a r₂] (List.getElem_mem (a r₂).2) x (List.mem_reverse.mp hx2a))
            (hγ_sub r₁ x hx1γ)
        · exact hγ_disj hne x hx1γ hx2γ
      · rcases List.mem_append.mp hx1l with hx1a | hx1γ
        · exact hF_pw_symm (a r₁) (b r₂) (hab_ne r₁ r₂) x (List.mem_reverse.mp hx1a) hx2b
        · exact Finset.disjoint_left.mp hdisjUR
            (hF_sub F[b r₂] (List.getElem_mem (b r₂).2) x hx2b) (hγ_sub r₁ x hx1γ)
      · rcases List.mem_append.mp hx2l with hx2a | hx2γ
        · exact hF_pw_symm (b r₁) (a r₂) (hab_ne r₂ r₁).symm x hx1b (List.mem_reverse.mp hx2a)
        · exact Finset.disjoint_left.mp hdisjUR
            (hF_sub F[b r₁] (List.getElem_mem (b r₁).2) x hx1b) (hγ_sub r₂ x hx2γ)
      · exact hF_pw_symm (b r₁) (b r₂) (hb_inj.ne hne) x hx1b hx2b
    · rw [List.pairwise_map]
      exact (Finset.nodup_toList _).imp fun {i j} hne => hF_pw_symm i j hne
    · intro C₁ hC₁ C₂ hC₂ x hx1 hx2
      rcases List.mem_map.mp hC₁ with ⟨r, _, rfl⟩
      rcases List.mem_map.mp hC₂ with ⟨i, hi, rfl⟩
      have hi_not : i ∉ used := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hi)).2
      have hia : a r ≠ i := fun heq => hi_not (Finset.mem_union_left _ (heq ▸ Finset.mem_image_of_mem a (Finset.mem_univ r)))
      have hib : b r ≠ i := fun heq => hi_not (Finset.mem_union_right _ (heq ▸ Finset.mem_image_of_mem b (Finset.mem_univ r)))
      rcases List.mem_append.mp hx1 with hx1l | hx1b
      · rcases List.mem_append.mp hx1l with hx1a | hx1γ
        · exact hF_pw_symm (a r) i hia x (List.mem_reverse.mp hx1a) hx2
        · exact Finset.disjoint_left.mp hdisjUR
            (hF_sub F[i] (List.getElem_mem i.2) x hx2) (hγ_sub r x hx1γ)
      · exact hF_pw_symm (b r) i hib x hx1b hx2
  · intro C hC x hx
    rcases List.mem_append.mp hC with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨r, _, rfl⟩
      exact hmerge_sub r x hx
    · rcases List.mem_map.mp h2 with ⟨i, _, rfl⟩
      exact Finset.mem_union_left _ (hF_sub F[i] (List.getElem_mem i.2) x hx)
  · intro C hC x hx
    rcases List.mem_append.mp hC with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨r, _, rfl⟩
      exact hmerge_ends r x hx
    · rcases List.mem_map.mp h2 with ⟨i, _, rfl⟩
      exact hF_ends F[i] (List.getElem_mem i.2) x hx
  · intro C hC x hx
    rcases List.mem_iff_getElem.mp hC with ⟨idx, hidx, rfl⟩
    let i : Fin m := ⟨idx, hidx⟩
    by_cases hi : i ∈ used
    · rcases Finset.mem_union.mp hi with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨r, _, har⟩
        have hFi : F[a r] = F[idx] := congrArg (fun j : Fin m => F[j]) har
        refine ⟨merge r, List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange r)), ?_⟩
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.mpr (hFi.symm ▸ hx)))
      · rcases Finset.mem_image.mp h2 with ⟨r, _, hbr⟩
        have hFi : F[b r] = F[idx] := congrArg (fun j : Fin m => F[j]) hbr
        refine ⟨merge r, List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange r)), ?_⟩
        exact List.mem_append_right _ (hFi.symm ▸ hx)
    · refine ⟨F[i], List.mem_append_right _ (List.mem_map_of_mem ?_), hx⟩
      exact Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
  · rintro P ⟨C, hC, hPC⟩
    rcases List.mem_iff_getElem.mp hC with ⟨idx, hidx, rfl⟩
    let i : Fin m := ⟨idx, hidx⟩
    by_cases hi : i ∈ used
    · rcases Finset.mem_union.mp hi with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨r, _, har⟩
        have hFi : F[a r] = F[idx] := congrArg (fun j : Fin m => F[j]) har
        refine ⟨merge r, List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange r)), ?_⟩
        exact ((IsUndirSubpath.reverse_right.mpr (hFi.symm ▸ hPC)).append_left).append_left
      · rcases Finset.mem_image.mp h2 with ⟨r, _, hbr⟩
        have hFi : F[b r] = F[idx] := congrArg (fun j : Fin m => F[j]) hbr
        refine ⟨merge r, List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange r)), ?_⟩
        exact (hFi.symm ▸ hPC).append_right
    · refine ⟨F[i], List.mem_append_right _ (List.mem_map_of_mem ?_), hPC⟩
      exact Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Iterating exact Gallai halving over a duplicate-free list of disjoint `1`-tough reservoir
layers collapses any forest with `1 ≤ F.length ≤ 2 ^ layers.length` into a single simple path `Q`. -/
private lemma gallai_halving_iterate
    (hGallai : GallaiAPathHyp.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {q : ℕ} (R : Fin q → Finset V) (V₀ E₀ : Finset V)
    (hR_disj : Pairwise (fun i j => Disjoint (R i) (R j)))
    (hV₀_disj : ∀ i : Fin q, Disjoint V₀ (R i))
    (hR_tough : ∀ i : Fin q, IsTough (G.induce (R i : Set V)) 1)
    (M : ∀ i : Fin q, {x : V // x ∈ E₀} ↪ {r : V // r ∈ R i})
    (hMadj : ∀ i : Fin q, ∀ x : {x : V // x ∈ E₀}, G.Adj x.1 (M i x).1) :
    ∀ (layers : List (Fin q)) (usedLayers : Finset (Fin q)) (F : List (List V)),
      layers.Nodup →
      (∀ i ∈ layers, i ∉ usedLayers) →
      1 ≤ F.length →
      F.length ≤ 2 ^ layers.length →
      (∀ C ∈ F, IsSimplePath G C) →
      F.Pairwise (fun C₁ C₂ => ∀ x, x ∈ C₁ → x ∉ C₂) →
      (∀ C ∈ F, ∀ x ∈ C, x ∈ V₀ ∪ usedLayers.biUnion R) →
      (∀ C ∈ F, ∀ x ∈ pathEndpoints C, x ∈ E₀) →
      ∃ Q : List V,
        IsSimplePath G Q ∧
        (∀ x ∈ Q, x ∈ V₀ ∪ (usedLayers ∪ layers.toFinset).biUnion R) ∧
        (∀ x ∈ pathEndpoints Q, x ∈ E₀) ∧
        (∀ C ∈ F, ∀ x ∈ C, x ∈ Q) ∧
        (∀ P : List V, (∃ C ∈ F, IsUndirSubpath P C) → IsUndirSubpath P Q) := by
  classical
  intro layers
  induction layers with
  | nil =>
    intro usedLayers F _ _ hFpos hFle hFsp _ hFsub hFends
    have hlen1 : F.length = 1 := by
      simp only [List.length_nil, pow_zero] at hFle
      omega
    cases F with
    | nil => simp at hlen1
    | cons Q rest =>
      have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
      subst hrest
      refine ⟨Q, hFsp Q List.mem_cons_self, ?_, hFends Q List.mem_cons_self, ?_, ?_⟩
      · intro x hx
        simpa using hFsub Q List.mem_cons_self x hx
      · intro C hC x hx
        exact (List.mem_singleton.mp hC) ▸ hx
      · rintro P ⟨C, hC, hPC⟩
        exact (List.mem_singleton.mp hC) ▸ hPC
  | cons i rest ih =>
    intro usedLayers F hnd hnotused hFpos hFle hFsp hFpw hFsub hFends
    have hi_not_rest : i ∉ rest := (List.nodup_cons.mp hnd).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hi_not_used : i ∉ usedLayers := hnotused i List.mem_cons_self
    let U : Finset V := V₀ ∪ usedLayers.biUnion R
    have hdisjUR : Disjoint U (R i) := by
      rw [Finset.disjoint_union_left]
      refine ⟨hV₀_disj i, ?_⟩
      rw [Finset.disjoint_left]
      intro x hxU hxRi
      rcases Finset.mem_biUnion.mp hxU with ⟨j, hj, hxRj⟩
      have hji : j ≠ i := fun heq => hi_not_used (heq ▸ hj)
      exact Finset.disjoint_left.mp (hR_disj hji) hxRj hxRi
    obtain ⟨F', hF'_len, hF'_sp, hF'_pw, hF'_sub, hF'_ends, hF'_cov, hF'_subp⟩ :=
      gallai_halving_step hGallai G U E₀ (R i) hdisjUR (hR_tough i) (M i) (hMadj i)
        F hFsp hFpw hFsub hFends
    have hU_eq : U ∪ R i = V₀ ∪ (insert i usedLayers).biUnion R := by
      ext x
      simp [U, or_comm]
    have hF'_sub' : ∀ C ∈ F', ∀ x ∈ C, x ∈ V₀ ∪ (insert i usedLayers).biUnion R := by
      intro C hC x hx
      rw [← hU_eq]
      exact hF'_sub C hC x hx
    have hF'_pos : 1 ≤ F'.length := by omega
    have hF'_le : F'.length ≤ 2 ^ rest.length := by
      simp only [List.length_cons, pow_succ] at hFle
      omega
    have hrest_not_used : ∀ j ∈ rest, j ∉ insert i usedLayers := by
      intro j hj hmem
      rcases Finset.mem_insert.mp hmem with rfl | hjused
      · exact hi_not_rest hj
      · exact hnotused j (List.mem_cons_of_mem i hj) hjused
    obtain ⟨Q, hQsp, hQsub, hQends, hQcov, hQsubp⟩ :=
      ih (insert i usedLayers) F' hrest_nd hrest_not_used hF'_pos hF'_le hF'_sp hF'_pw hF'_sub' hF'_ends
    have hunion_eq : insert i usedLayers ∪ rest.toFinset = usedLayers ∪ (i :: rest).toFinset := by
      ext j
      simp
    refine ⟨Q, hQsp, ?_, hQends, ?_, ?_⟩
    · intro x hx
      rw [← hunion_eq]
      exact hQsub x hx
    · intro C hC x hx
      rcases hF'_cov C hC x hx with ⟨C', hC', hxC'⟩
      exact hQcov C' hC' x hxC'
    · intro P hP
      exact hQsubp P (hF'_subp P hP)

/-- Close a single simple path `Q` (of length `≥ 2`, endpoints in `E₀`, disjoint from `{u, v}` and
`R_last`) into a simple `u`-`v` path `P*` using a `1`-tough closing layer `R_last`, a Hall matching
`M_last : E₀ ↪ R_last`, four closing neighbors of each of `u, v`, and `MengerTwoDisjointHyp`. -/
private lemma close_path_with_menger
    (hMenger : MengerTwoDisjointHyp.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (E₀ R_last : Finset V)
    (huR : u ∉ R_last) (hvR : v ∉ R_last)
    (hTough : IsTough (G.induce (R_last : Set V)) 1)
    (M_last : {x : V // x ∈ E₀} ↪ {r : V // r ∈ R_last})
    (hMadj : ∀ x : {x : V // x ∈ E₀}, G.Adj x.1 (M_last x).1)
    (hu_close : 4 ≤ (extNeighbors G {u} ∩ R_last).card)
    (hv_close : 4 ≤ (extNeighbors G {v} ∩ R_last).card)
    (Q : List V)
    (hQ_sp : IsSimplePath G Q)
    (hQ_len : 2 ≤ Q.length)
    (hQu : u ∉ Q) (hQv : v ∉ Q)
    (hQR : ∀ x ∈ Q, x ∉ R_last)
    (hQ_ends : ∀ x ∈ pathEndpoints Q, x ∈ E₀) :
    ∃ P : List V,
      IsSimplePath G P ∧
      P.head? = some u ∧
      P.getLast? = some v ∧
      (∀ x ∈ Q, x ∈ P) ∧
      IsUndirSubpath Q P := by
  classical
  let q₁ : V := Q.head hQ_sp.1
  let q₂ : V := Q.getLast hQ_sp.1
  have hq₁₂ : q₁ ≠ q₂ := hQ_sp.head_ne_getLast hQ_len
  have hq₁_E₀ : q₁ ∈ E₀ := hQ_ends q₁ (mem_pathEndpoints.mpr (Or.inl (List.head?_eq_some_head hQ_sp.1)))
  have hq₂_E₀ : q₂ ∈ E₀ := hQ_ends q₂ (mem_pathEndpoints.mpr (Or.inr (List.getLast?_eq_some_getLast hQ_sp.1)))
  let a₁ : {r : V // r ∈ R_last} := M_last ⟨q₁, hq₁_E₀⟩
  let a₂ : {r : V // r ∈ R_last} := M_last ⟨q₂, hq₂_E₀⟩
  have ha₁₂ : a₁ ≠ a₂ := fun heq => hq₁₂ (congrArg Subtype.val (M_last.injective heq))
  have : Nontrivial {r : V // r ∈ R_last} := ⟨⟨a₁, a₂, ha₁₂⟩⟩
  -- Pick `b_u ∈ (N_G(u) ∩ R_last) \ {a₁.1, a₂.1}` and `b_v ∈ (N_G(v) ∩ R_last) \ {a₁.1, a₂.1, b_u}`.
  let Nu : Finset V := (extNeighbors G {u} ∩ R_last) \ {a₁.1, a₂.1}
  have hNu_pos : 0 < Nu.card := by
    have h1 : ({a₁.1, a₂.1} : Finset V).card ≤ 2 := Finset.card_le_two
    have h2 : (extNeighbors G {u} ∩ R_last).card ≤ Nu.card + ({a₁.1, a₂.1} : Finset V).card := by
      have hsub : extNeighbors G {u} ∩ R_last ⊆ Nu ∪ {a₁.1, a₂.1} := by
        intro x hx
        by_cases hxa : x ∈ ({a₁.1, a₂.1} : Finset V)
        · exact Finset.mem_union_right _ hxa
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxa⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  obtain ⟨bu, hbu⟩ := Finset.card_pos.mp hNu_pos
  have hbu_mem : bu ∈ extNeighbors G {u} ∩ R_last := (Finset.mem_sdiff.mp hbu).1
  have hbu_ne : bu ≠ a₁.1 ∧ bu ≠ a₂.1 := by
    have hnot := (Finset.mem_sdiff.mp hbu).2
    simpa [not_or] using hnot
  have hbu_R : bu ∈ R_last := (Finset.mem_inter.mp hbu_mem).2
  have hbu_adj : G.Adj u bu := by
    rcases (mem_extNeighbors.mp (Finset.mem_inter.mp hbu_mem).1).2 with ⟨x, hx, hadj⟩
    exact (Finset.mem_singleton.mp hx) ▸ hadj
  let Nv : Finset V := (extNeighbors G {v} ∩ R_last) \ {a₁.1, a₂.1, bu}
  have hNv_pos : 0 < Nv.card := by
    have h1 : ({a₁.1, a₂.1, bu} : Finset V).card ≤ 3 := by
      calc ({a₁.1, a₂.1, bu} : Finset V).card
          ≤ ({a₂.1, bu} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        _ = 3 := rfl
    have h2 : (extNeighbors G {v} ∩ R_last).card ≤ Nv.card + ({a₁.1, a₂.1, bu} : Finset V).card := by
      have hsub : extNeighbors G {v} ∩ R_last ⊆ Nv ∪ {a₁.1, a₂.1, bu} := by
        intro x hx
        by_cases hxa : x ∈ ({a₁.1, a₂.1, bu} : Finset V)
        · exact Finset.mem_union_right _ hxa
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxa⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  obtain ⟨bv, hbv⟩ := Finset.card_pos.mp hNv_pos
  have hbv_mem : bv ∈ extNeighbors G {v} ∩ R_last := (Finset.mem_sdiff.mp hbv).1
  have hbv_ne : bv ≠ a₁.1 ∧ bv ≠ a₂.1 ∧ bv ≠ bu := by
    have hnot := (Finset.mem_sdiff.mp hbv).2
    simpa [not_or] using hnot
  have hbv_R : bv ∈ R_last := (Finset.mem_inter.mp hbv_mem).2
  have hbv_adj : G.Adj bv v := by
    rcases (mem_extNeighbors.mp (Finset.mem_inter.mp hbv_mem).1).2 with ⟨x, hx, hadj⟩
    exact ((Finset.mem_singleton.mp hx) ▸ hadj).symm
  let b₁ : {r : V // r ∈ R_last} := ⟨bu, hbu_R⟩
  let b₂ : {r : V // r ∈ R_last} := ⟨bv, hbv_R⟩
  have h2conn : ∀ z : {r : V // r ∈ R_last},
      (deleteVerts (G.induce (R_last : Set V)) {z}).Connected :=
    fun z => hTough.deleteOne_connected_of_half_lt (by norm_num) z
  have hmenger := hMenger (G.induce (R_last : Set V)) a₁ a₂ b₁ b₂
    ha₁₂
    (fun heq => hbv_ne.2.2 (congrArg Subtype.val heq).symm)
    (fun heq => hbu_ne.1 (congrArg Subtype.val heq).symm)
    (fun heq => hbv_ne.1 (congrArg Subtype.val heq).symm)
    (fun heq => hbu_ne.2 (congrArg Subtype.val heq).symm)
    (fun heq => hbv_ne.2.1 (congrArg Subtype.val heq).symm)
    h2conn
  let emb : G.induce (R_last : Set V) ↪g G := Embedding.induce _
  -- Helper that stitches `[u] ++ L_left ++ Q_mid ++ L_right ++ [v]` given two disjoint paths in `R_last`.
  have stitch : ∀ (Qmid Lleft Lright : List V),
      IsSimplePath G Qmid →
      (∀ x ∈ Qmid, x ∈ Q) →
      (∀ x ∈ Q, x ∈ Qmid) →
      IsUndirSubpath Q Qmid →
      IsSimplePath G Lleft →
      IsSimplePath G Lright →
      (∀ x ∈ Lleft, x ∈ R_last) →
      (∀ x ∈ Lright, x ∈ R_last) →
      (∀ x ∈ Lleft, x ∉ Lright) →
      Lleft.head? = some bu →
      Lright.getLast? = some bv →
      (∀ x ∈ Lleft.getLast?, ∀ y ∈ Qmid.head?, G.Adj x y) →
      (∀ x ∈ Qmid.getLast?, ∀ y ∈ Lright.head?, G.Adj x y) →
      ∃ P : List V,
        IsSimplePath G P ∧
        P.head? = some u ∧
        P.getLast? = some v ∧
        (∀ x ∈ Q, x ∈ P) ∧
        IsUndirSubpath Q P := by
    intro Qmid Lleft Lright hQmid hQmid_sub hQ_sub_mid hQ_subp hLl hLr hLlR hLrR hLdisj
      hLl_hd hLr_lt hadjL hadjR
    have h1 : IsSimplePath G ([u] ++ Lleft) := by
      refine (IsSimplePath.singleton G u).append hLl
        (fun x hx1 hx2 => huR (List.mem_singleton.mp hx1 ▸ hLlR x hx2)) fun x hx y hy => ?_
      have hx' : x = u := (Option.mem_some_iff.mp (by simpa using hx)).symm
      rw [hLl_hd] at hy
      have hy' : y = bu := (Option.mem_some_iff.mp hy).symm
      exact hx' ▸ hy' ▸ hbu_adj
    have h2 : IsSimplePath G ([u] ++ Lleft ++ Qmid) := by
      refine h1.append hQmid ?_ ?_
      · intro x hx1 hx2
        rcases List.mem_append.mp hx1 with hxu | hxL
        · exact hQu (List.mem_singleton.mp hxu ▸ hQmid_sub x hx2)
        · exact hQR x (hQmid_sub x hx2) (hLlR x hxL)
      · intro x hx y hy
        rw [List.getLast?_append_of_ne_nil _ hLl.1] at hx
        exact hadjL x hx y hy
    have h3 : IsSimplePath G ([u] ++ Lleft ++ Qmid ++ Lright) := by
      refine h2.append hLr ?_ ?_
      · intro x hx1 hx2
        rcases List.mem_append.mp hx1 with hx1l | hxQ
        · rcases List.mem_append.mp hx1l with hxu | hxL
          · exact huR (List.mem_singleton.mp hxu ▸ hLrR x hx2)
          · exact hLdisj x hxL hx2
        · exact hQR x (hQmid_sub x hxQ) (hLrR x hx2)
      · intro x hx y hy
        rw [List.getLast?_append_of_ne_nil _ hQmid.1] at hx
        exact hadjR x hx y hy
    have h4 : IsSimplePath G ([u] ++ Lleft ++ Qmid ++ Lright ++ [v]) := by
      refine h3.append (IsSimplePath.singleton G v) ?_ ?_
      · intro x hx1 hx2
        have hxv : x = v := List.mem_singleton.mp hx2
        subst x
        rcases List.mem_append.mp hx1 with hx1l | hxR
        · rcases List.mem_append.mp hx1l with hx1ll | hxQ
          · rcases List.mem_append.mp hx1ll with hxu | hxL
            · exact huv (List.mem_singleton.mp hxu).symm
            · exact hvR (hLlR v hxL)
          · exact hQv (hQmid_sub v hxQ)
        · exact hvR (hLrR v hxR)
      · intro x hx y hy
        rw [List.getLast?_append_of_ne_nil _ hLr.1, hLr_lt] at hx
        have hx' : x = bv := (Option.mem_some_iff.mp hx).symm
        have hy' : y = v := (Option.mem_some_iff.mp (by simpa using hy)).symm
        exact hx' ▸ hy' ▸ hbv_adj
    refine ⟨[u] ++ Lleft ++ Qmid ++ Lright ++ [v], h4, ?_, ?_, ?_, ?_⟩
    · simp
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v [])]; rfl
    · intro x hx
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (hQ_sub_mid x hx)))
    · exact ((hQ_subp.append_right).append_left).append_left
  rcases hmenger with ⟨p₁, p₂, hp₁, hp₂, hpdisj⟩ | ⟨p₁, p₂, hp₁, hp₂, hpdisj⟩
  · -- Pairing `(a₁ ↔ b₁, a₂ ↔ b₂)`: keep `Q` forward.
    let Lleft : List V := (p₁.support.map emb).reverse
    let Lright : List V := p₂.support.map emb
    have hLl_sp : IsSimplePath G Lleft := ((IsSimplePath.of_walk hp₁).map_embedding emb).reverse
    have hLr_sp : IsSimplePath G Lright := (IsSimplePath.of_walk hp₂).map_embedding emb
    refine stitch Q Lleft Lright hQ_sp (fun _ h => h) (fun _ h => h) (IsUndirSubpath.refl Q)
      hLl_sp hLr_sp ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rcases List.mem_map.mp (List.mem_reverse.mp hx) with ⟨y, _, rfl⟩
      exact y.2
    · intro x hx
      rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.2
    · intro x hx1 hx2
      rcases List.mem_map.mp (List.mem_reverse.mp hx1) with ⟨y₁, hy₁, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨y₂, hy₂, hyEq⟩
      exact hpdisj y₁ hy₁ (emb.injective hyEq ▸ hy₂)
    · dsimp only [Lleft]
      rw [List.head?_reverse, List.getLast?_eq_some_getLast (by simp),
        List.getLast_map, Walk.getLast_support]
      rfl
    · dsimp only [Lright]
      rw [List.getLast?_eq_some_getLast (by simp),
        List.getLast_map, Walk.getLast_support]
      rfl
    · intro x hx y hy
      dsimp only [Lleft] at hx
      rw [List.getLast?_reverse, List.head?_eq_some_head (by simp),
        List.head_map, Walk.head_support] at hx
      rw [List.head?_eq_some_head hQ_sp.1] at hy
      have hx' : x = a₁.1 := (Option.mem_some_iff.mp hx).symm
      have hy' : y = q₁ := (Option.mem_some_iff.mp hy).symm
      exact hx' ▸ hy' ▸ (hMadj ⟨q₁, hq₁_E₀⟩).symm
    · intro x hx y hy
      dsimp only [Lright] at hy
      rw [List.getLast?_eq_some_getLast hQ_sp.1] at hx
      rw [List.head?_eq_some_head (by simp),
        List.head_map, Walk.head_support] at hy
      have hx' : x = q₂ := (Option.mem_some_iff.mp hx).symm
      have hy' : y = a₂.1 := (Option.mem_some_iff.mp hy).symm
      exact hx' ▸ hy' ▸ hMadj ⟨q₂, hq₂_E₀⟩
  · -- Pairing `(a₁ ↔ b₂, a₂ ↔ b₁)`: reverse `Q`.
    let Lleft : List V := (p₂.support.map emb).reverse
    let Lright : List V := p₁.support.map emb
    have hLl_sp : IsSimplePath G Lleft := ((IsSimplePath.of_walk hp₂).map_embedding emb).reverse
    have hLr_sp : IsSimplePath G Lright := (IsSimplePath.of_walk hp₁).map_embedding emb
    refine stitch Q.reverse Lleft Lright hQ_sp.reverse
      (fun _ h => List.mem_reverse.mp h) (fun _ h => List.mem_reverse.mpr h)
      (IsUndirSubpath.reverse_right.mpr (IsUndirSubpath.refl Q))
      hLl_sp hLr_sp ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rcases List.mem_map.mp (List.mem_reverse.mp hx) with ⟨y, _, rfl⟩
      exact y.2
    · intro x hx
      rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.2
    · intro x hx1 hx2
      rcases List.mem_map.mp (List.mem_reverse.mp hx1) with ⟨y₂, hy₂, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨y₁, hy₁, hyEq⟩
      exact hpdisj y₁ hy₁ (emb.injective hyEq.symm ▸ hy₂)
    · dsimp only [Lleft]
      rw [List.head?_reverse, List.getLast?_eq_some_getLast (by simp),
        List.getLast_map, Walk.getLast_support]
      rfl
    · dsimp only [Lright]
      rw [List.getLast?_eq_some_getLast (by simp),
        List.getLast_map, Walk.getLast_support]
      rfl
    · intro x hx y hy
      dsimp only [Lleft] at hx
      rw [List.getLast?_reverse, List.head?_eq_some_head (by simp),
        List.head_map, Walk.head_support] at hx
      rw [List.head?_reverse, List.getLast?_eq_some_getLast hQ_sp.1] at hy
      have hx' : x = a₂.1 := (Option.mem_some_iff.mp hx).symm
      have hy' : y = q₂ := (Option.mem_some_iff.mp hy).symm
      exact hx' ▸ hy' ▸ (hMadj ⟨q₂, hq₂_E₀⟩).symm
    · intro x hx y hy
      dsimp only [Lright] at hy
      rw [List.getLast?_reverse, List.head?_eq_some_head hQ_sp.1] at hx
      rw [List.head?_eq_some_head (by simp),
        List.head_map, Walk.head_support] at hy
      have hx' : x = q₁ := (Option.mem_some_iff.mp hx).symm
      have hy' : y = a₁.1 := (Option.mem_some_iff.mp hy).symm
      exact hx' ▸ hy' ▸ hMadj ⟨q₁, hq₁_E₀⟩

/-- Absorb a duplicate-free list `rem` of omitted roots (all inside `Rall` with pairwise disjoint
multi-path absorbers whose base paths occur as undirected contiguous subpaths of `P_cur`). -/
private lemma absorb_omitted_roots {V : Type*} (G : SimpleGraph V)
    (Rall : Finset V) (S : V → Finset V)
    (hS_disj : ∀ w₁ ∈ Rall, ∀ w₂ ∈ Rall, w₁ ≠ w₂ → Disjoint (S w₁) (S w₂))
    (hS_abs : ∀ w ∈ Rall, MultiPathAbsorber G w (S w))
    (u v : V) :
    ∀ (rem : List V) (P_cur : List V),
      rem.Nodup →
      (∀ w ∈ rem, w ∈ Rall ∧ w ∉ P_cur) →
      IsSimplePath G P_cur →
      P_cur.head? = some u →
      P_cur.getLast? = some v →
      (∀ x : V, x ∈ P_cur ∨ x ∈ rem) →
      (∀ w (hw : w ∈ Rall), w ∈ rem →
        ∀ p ∈ (hS_abs w hw).2.choose, IsUndirSubpath p.base.support P_cur) →
      ∃ P_fin : List V,
        IsSimplePath G P_fin ∧
        P_fin.head? = some u ∧
        P_fin.getLast? = some v ∧
        ∀ x : V, x ∈ P_fin := by
  intro rem
  induction rem with
  | nil =>
    intro P_cur _ _ hsp hhd hlt hcov _
    refine ⟨P_cur, hsp, hhd, hlt, fun x => ?_⟩
    exact (hcov x).resolve_right (List.not_mem_nil)
  | cons w rest ih =>
    intro P_cur hnd hrem hsp hhd hlt hcov hsub
    have hw_not_rest : w ∉ rest := (List.nodup_cons.mp hnd).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hwR : w ∈ Rall := (hrem w List.mem_cons_self).1
    have hwP : w ∉ P_cur := (hrem w List.mem_cons_self).2
    obtain ⟨P_next, hnext_sp, hnext_hd, hnext_lt, hnext_mem, hnext_pres⟩ :=
      replace_multiPathAbsorber hsp hwP (hS_abs w hwR)
        (hsub w hwR List.mem_cons_self)
    refine ih P_next hrest_nd ?_ hnext_sp (hnext_hd.trans hhd) (hnext_lt.trans hlt) ?_ ?_
    · intro w' hw'
      have hw'info := hrem w' (List.mem_cons_of_mem w hw')
      refine ⟨hw'info.1, ?_⟩
      intro hmem
      rcases (hnext_mem w').mp hmem with rfl | hw'P
      · exact hw_not_rest hw'
      · exact hw'info.2 hw'P
    · intro x
      rcases hcov x with hxP | hxrem
      · exact Or.inl ((hnext_mem x).mpr (Or.inr hxP))
      · rcases List.mem_cons.mp hxrem with rfl | hxrest
        · exact Or.inl ((hnext_mem x).mpr (Or.inl rfl))
        · exact Or.inr hxrest
    · intro w' hw'R hw'rest p hp
      have hne : w' ≠ w := fun heq => hw_not_rest (heq ▸ hw'rest)
      have hdisjS : Disjoint (S w') (S w) := hS_disj w' hw'R w hwR hne
      have hp_sub_Sw' : ∀ x ∈ p.base.support, x ∈ S w' := fun x hx =>
        ((hS_abs w' hw'R).2.choose_spec.2.2.1 x).mpr ⟨p, hp, hx⟩
      refine hnext_pres p.base.support
        (hsub w' hw'R (List.mem_cons_of_mem w hw'rest) p hp) ?_
      intro x hx hxSw
      exact Finset.disjoint_left.mp hdisjS (hp_sub_Sw' x hx) hxSw

/-- **Deterministic Hamilton-Path Assembly with Multi-Path Absorbers (ambient vertex-set form):**
Given disjoint `1`-tough reservoir layers `R : Fin q → Finset V` inside `V \ {u, v}` with
`V₀ = (V \ {u, v}) \ ⋃ R_i`, `2 ≤ |V₀| ≤ 2^(q - 1)`, layer expansion `2|I| ≤ |N_G(I) ∩ R_i|` for
independent `I ⊆ V₀`, at least `4` neighbors of each of `u, v` in a designated closing layer
`R iLast`, and pairwise disjoint `MultiPathAbsorber`s `{S w ⊆ V₀ : w ∈ ⋃ R_i}`, `G` admits a
Hamiltonian `u`-`v` path (`IsHamiltonPath G u v`). -/
theorem hamiltonPath_of_disjoint_multiPathAbsorbers
    (hGallai : GallaiAPathHyp.{u})
    (hMenger : MengerTwoDisjointHyp.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    {q : ℕ} (R : Fin q → Finset V) (iLast : Fin q)
    (hR_uv : ∀ i : Fin q, u ∉ R i ∧ v ∉ R i)
    (hR_disj : Pairwise (fun i j => Disjoint (R i) (R j)))
    (hV₀_card : 2 ≤ ((Finset.univ \ {u, v}) \ Finset.univ.biUnion R).card)
    (hq_pow : ((Finset.univ \ {u, v}) \ Finset.univ.biUnion R).card ≤ 2 ^ (q - 1))
    (hR_tough : ∀ i : Fin q, IsTough (G.induce (R i : Set V)) 1)
    (hR_expand : ∀ i : Fin q, ∀ I : Finset V,
      I ⊆ (Finset.univ \ {u, v}) \ Finset.univ.biUnion R →
      IsIndepSet G I → 2 * I.card ≤ (extNeighbors G I ∩ R i).card)
    (hu_close : 4 ≤ (extNeighbors G {u} ∩ R iLast).card)
    (hv_close : 4 ≤ (extNeighbors G {v} ∩ R iLast).card)
    (S : V → Finset V)
    (hS_sub : ∀ w ∈ Finset.univ.biUnion R, S w ⊆ (Finset.univ \ {u, v}) \ Finset.univ.biUnion R)
    (hS_disj : ∀ w₁ ∈ Finset.univ.biUnion R, ∀ w₂ ∈ Finset.univ.biUnion R,
      w₁ ≠ w₂ → Disjoint (S w₁) (S w₂))
    (hS_abs : ∀ w ∈ Finset.univ.biUnion R, MultiPathAbsorber G w (S w)) :
    IsHamiltonPath G u v := by
  classical
  let Rall : Finset V := Finset.univ.biUnion R
  let V₀ : Finset V := (Finset.univ \ {u, v}) \ Rall
  have hV₀_uv : u ∉ V₀ ∧ v ∉ V₀ := by
    simp [V₀]
  have hV₀_disj : ∀ i : Fin q, Disjoint V₀ (R i) := by
    intro i
    rw [Finset.disjoint_left]
    intro x hxV₀ hxRi
    exact (Finset.mem_sdiff.mp hxV₀).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxRi⟩)
  -- Collect all base paths across all `w ∈ Rall`.
  let Rlist : List V := Rall.toList
  have hRlist_nd : Rlist.Nodup := Finset.nodup_toList Rall
  let partsOf : V → List (AbsorberPathPair G) := fun w =>
    if hw : w ∈ Rall then (hS_abs w hw).2.choose else []
  have hpartsOf_eq : ∀ w (hw : w ∈ Rall), partsOf w = (hS_abs w hw).2.choose := fun w hw => by
    simp [partsOf, hw]
  let P_all : List (List V) := Rlist.flatMap (fun w => (partsOf w).map (fun p => p.base.support))
  have hP_all_sp : ∀ P ∈ P_all, IsSimplePath G P := by
    intro P hP
    rcases List.mem_flatMap.mp hP with ⟨w, _, hPw⟩
    rcases List.mem_map.mp hPw with ⟨p, _, rfl⟩
    exact IsSimplePath.of_walk p.base_isPath
  have hP_all_sub : ∀ P ∈ P_all, ∀ x ∈ P, x ∈ V₀ := by
    intro P hP x hx
    rcases List.mem_flatMap.mp hP with ⟨w, hw, hPw⟩
    have hwR : w ∈ Rall := Finset.mem_toList.mp hw
    rw [hpartsOf_eq w hwR] at hPw
    rcases List.mem_map.mp hPw with ⟨p, hp, rfl⟩
    have hxSw : x ∈ S w := ((hS_abs w hwR).2.choose_spec.2.2.1 x).mpr ⟨p, hp, hx⟩
    exact hS_sub w hwR hxSw
  have hP_all_disj : P_all.Pairwise (fun P₁ P₂ => ∀ x, x ∈ P₁ → x ∉ P₂) := by
    dsimp only [P_all]
    rw [List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro w hw
      have hwR : w ∈ Rall := Finset.mem_toList.mp hw
      rw [hpartsOf_eq w hwR, List.pairwise_map]
      exact (hS_abs w hwR).2.choose_spec.1
    · refine hRlist_nd.imp_of_mem fun {w₁ w₂} hw₁ hw₂ hne P₁ hP₁ P₂ hP₂ x hx1 hx2 => ?_
      have hw₁R : w₁ ∈ Rall := Finset.mem_toList.mp hw₁
      have hw₂R : w₂ ∈ Rall := Finset.mem_toList.mp hw₂
      rw [hpartsOf_eq w₁ hw₁R] at hP₁
      rw [hpartsOf_eq w₂ hw₂R] at hP₂
      rcases List.mem_map.mp hP₁ with ⟨p₁, hp₁, rfl⟩
      rcases List.mem_map.mp hP₂ with ⟨p₂, hp₂, rfl⟩
      have hx1S : x ∈ S w₁ := ((hS_abs w₁ hw₁R).2.choose_spec.2.2.1 x).mpr ⟨p₁, hp₁, hx1⟩
      have hx2S : x ∈ S w₂ := ((hS_abs w₂ hw₂R).2.choose_spec.2.2.1 x).mpr ⟨p₂, hp₂, hx2⟩
      exact Finset.disjoint_left.mp (hS_disj w₁ hw₁R w₂ hw₂R hne) hx1S hx2S
  -- Step 1: Minimal spanning linear forest `F₀` of `V₀` containing `P_all`.
  obtain ⟨F₀, hF₀, _, hF₀_card, _, hF₀_half⟩ :=
    minimal_linear_forest_endpoints G V₀ P_all hP_all_sp hP_all_sub hP_all_disj
  let E₀ : Finset V := forestEndpoints F₀
  have hE₀_sub : E₀ ⊆ V₀ := by
    intro x hx
    rcases mem_forestEndpoints.mp hx with ⟨C, hC, hxC⟩
    exact (hF₀.2.2.1 x).mpr ⟨C, hC, mem_of_mem_pathEndpoints hxC⟩
  -- Step 2: Hall endpoint matching into every reservoir layer `R i`.
  have hMatchEx : ∀ i : Fin q,
      ∃ M : {x : V // x ∈ E₀} ↪ {r : V // r ∈ R i},
        ∀ x : {x : V // x ∈ E₀}, G.Adj x.1 (M x).1 := fun i =>
    exists_endpoint_matching G E₀ (R i) hF₀_half
      (fun I hI => hR_expand i I (hI.trans hE₀_sub))
  let M : ∀ i : Fin q, {x : V // x ∈ E₀} ↪ {r : V // r ∈ R i} := fun i => (hMatchEx i).choose
  have hMadj : ∀ i : Fin q, ∀ x : {x : V // x ∈ E₀}, G.Adj x.1 (M i x).1 :=
    fun i => (hMatchEx i).choose_spec
  -- Step 3: Iterative Gallai halving over the `q - 1` layers `Finset.univ.erase iLast`.
  let halvingLayers : List (Fin q) := (Finset.univ.erase iLast).toList
  have hhalv_nd : halvingLayers.Nodup := Finset.nodup_toList _
  have hhalv_len : halvingLayers.length = q - 1 := by
    dsimp only [halvingLayers]
    rw [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ iLast),
      Finset.card_univ, Fintype.card_fin]
  have hF₀_pos : 1 ≤ F₀.length := by
    have hV₀_pos : 0 < V₀.card := lt_of_lt_of_le (by norm_num) hV₀_card
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hV₀_pos
    rcases (hF₀.2.2.1 v₀).mp hv₀ with ⟨C, hC, _⟩
    exact List.length_pos_of_mem hC
  have hF₀_le_pow : F₀.length ≤ 2 ^ halvingLayers.length := by
    rw [hhalv_len]
    exact le_trans hF₀_card hq_pow
  obtain ⟨Q, hQ_sp, hQ_sub, hQ_ends, hQ_cov, hQ_subp⟩ :=
    gallai_halving_iterate hGallai G R V₀ E₀ hR_disj hV₀_disj hR_tough M hMadj
      halvingLayers ∅ F₀ hhalv_nd (fun _ _ => Finset.notMem_empty _) hF₀_pos hF₀_le_pow
      hF₀.1 hF₀.2.1
      (fun C hC x hx => Finset.mem_union_left _ ((hF₀.2.2.1 x).mpr ⟨C, hC, hx⟩))
      (fun C hC x hx => mem_forestEndpoints.mpr ⟨C, hC, hx⟩)
  -- Check properties of `Q` for Menger closing.
  have hV₀_in_Q : ∀ x ∈ V₀, x ∈ Q := by
    intro x hx
    rcases (hF₀.2.2.1 x).mp hx with ⟨C, hC, hxC⟩
    exact hQ_cov C hC x hxC
  have hQ_len : 2 ≤ Q.length := by
    have hsub_toFinset : V₀ ⊆ Q.toFinset := fun x hx => List.mem_toFinset.mpr (hV₀_in_Q x hx)
    calc 2 ≤ V₀.card := hV₀_card
      _ ≤ Q.toFinset.card := Finset.card_le_card hsub_toFinset
      _ ≤ Q.length := List.toFinset_card_le Q
  have hQ_not_uv : u ∉ Q ∧ v ∉ Q := by
    constructor <;> intro hmem
    · rcases Finset.mem_union.mp (hQ_sub _ hmem) with h1 | h2
      · exact hV₀_uv.1 h1
      · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩
        exact (hR_uv i).1 hi
    · rcases Finset.mem_union.mp (hQ_sub _ hmem) with h1 | h2
      · exact hV₀_uv.2 h1
      · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩
        exact (hR_uv i).2 hi
  have hQ_not_Rlast : ∀ x ∈ Q, x ∉ R iLast := by
    intro x hxQ hxLast
    rcases Finset.mem_union.mp (hQ_sub x hxQ) with hxV₀ | hxBi
    · exact Finset.disjoint_left.mp (hV₀_disj iLast) hxV₀ hxLast
    · rcases Finset.mem_biUnion.mp hxBi with ⟨i, hi, hxRi⟩
      have hi_mem : i ∈ halvingLayers := by simpa using hi
      have hne : i ≠ iLast := (Finset.mem_erase.mp (Finset.mem_toList.mp hi_mem)).1
      exact Finset.disjoint_left.mp (hR_disj hne) hxRi hxLast
  -- Step 4: Menger closing on `R iLast`.
  obtain ⟨Pstar, hPstar_sp, hPstar_hd, hPstar_lt, hPstar_covQ, hPstar_subQ⟩ :=
    close_path_with_menger hMenger G huv E₀ (R iLast) (hR_uv iLast).1 (hR_uv iLast).2
      (hR_tough iLast) (M iLast) (hMadj iLast) hu_close hv_close
      Q hQ_sp hQ_len hQ_not_uv.1 hQ_not_uv.2 hQ_not_Rlast hQ_ends
  -- Step 5: Simultaneous multi-path absorption of all omitted roots `Rall \ Pstar`.
  let omitted : Finset V := Finset.univ.filter (fun x => x ∉ Pstar)
  have homitted_sub_Rall : ∀ w ∈ omitted, w ∈ Rall ∧ w ∉ Pstar := by
    intro w hw
    have hwP : w ∉ Pstar := (Finset.mem_filter.mp hw).2
    refine ⟨?_, hwP⟩
    by_contra hwNotR
    by_cases hwu : w = u
    · exact hwP (hwu ▸ List.mem_of_head? hPstar_hd)
    · by_cases hwv : w = v
      · exact hwP (hwv ▸ List.mem_of_getLast? hPstar_lt)
      · have hwV₀ : w ∈ V₀ := by
          simp [V₀, hwu, hwv, hwNotR]
        exact hwP (hPstar_covQ w (hV₀_in_Q w hwV₀))
  obtain ⟨Pfin, hPfin_sp, hPfin_hd, hPfin_lt, hPfin_all⟩ :=
    absorb_omitted_roots G Rall S hS_disj hS_abs u v omitted.toList Pstar
      (Finset.nodup_toList omitted)
      (fun w hw => homitted_sub_Rall w (Finset.mem_toList.mp hw))
      hPstar_sp hPstar_hd hPstar_lt
      (fun x => by
        by_cases hx : x ∈ Pstar
        · exact Or.inl hx
        · exact Or.inr (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)))
      (fun w hwR _ p hp => by
        have hp_in_Pall : p.base.support ∈ P_all := by
          refine List.mem_flatMap.mpr ⟨w, Finset.mem_toList.mpr hwR, ?_⟩
          rw [hpartsOf_eq w hwR]
          exact List.mem_map_of_mem hp
        exact (hQ_subp p.base.support (hF₀.2.2.2 p.base.support hp_in_Pall)).trans hPstar_subQ)
  obtain ⟨walk, hwalk_path, hwalk_supp⟩ := hPfin_sp.to_walk hPfin_hd hPfin_lt
  exact ⟨walk, hwalk_path, fun x => hwalk_supp ▸ hPfin_all x⟩

/-- **Deterministic Hamilton-Path Assembly with Simple `Absorber`s (ambient vertex-set form):**
Immediate specialization of `hamiltonPath_of_disjoint_multiPathAbsorbers` via
`Absorber.toMultiPathAbsorber`. -/
theorem hamiltonPath_of_disjoint_absorbers
    (hGallai : GallaiAPathHyp.{u})
    (hMenger : MengerTwoDisjointHyp.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    {q : ℕ} (R : Fin q → Finset V) (iLast : Fin q)
    (hR_uv : ∀ i : Fin q, u ∉ R i ∧ v ∉ R i)
    (hR_disj : Pairwise (fun i j => Disjoint (R i) (R j)))
    (hV₀_card : 2 ≤ ((Finset.univ \ {u, v}) \ Finset.univ.biUnion R).card)
    (hq_pow : ((Finset.univ \ {u, v}) \ Finset.univ.biUnion R).card ≤ 2 ^ (q - 1))
    (hR_tough : ∀ i : Fin q, IsTough (G.induce (R i : Set V)) 1)
    (hR_expand : ∀ i : Fin q, ∀ I : Finset V,
      I ⊆ (Finset.univ \ {u, v}) \ Finset.univ.biUnion R →
      IsIndepSet G I → 2 * I.card ≤ (extNeighbors G I ∩ R i).card)
    (hu_close : 4 ≤ (extNeighbors G {u} ∩ R iLast).card)
    (hv_close : 4 ≤ (extNeighbors G {v} ∩ R iLast).card)
    (S : V → Finset V)
    (hS_sub : ∀ w ∈ Finset.univ.biUnion R, S w ⊆ (Finset.univ \ {u, v}) \ Finset.univ.biUnion R)
    (hS_disj : ∀ w₁ ∈ Finset.univ.biUnion R, ∀ w₂ ∈ Finset.univ.biUnion R,
      w₁ ≠ w₂ → Disjoint (S w₁) (S w₂))
    (hS_abs : ∀ w ∈ Finset.univ.biUnion R, Absorber G w (S w)) :
    IsHamiltonPath G u v :=
  hamiltonPath_of_disjoint_multiPathAbsorbers hGallai hMenger G huv R iLast
    hR_uv hR_disj hV₀_card hq_pow hR_tough hR_expand hu_close hv_close S
    hS_sub hS_disj (fun w hw => (hS_abs w hw).toMultiPathAbsorber)

/-- **Deterministic Hamilton-Path Assembly with Multi-Path Absorbers (`H = deleteVerts G {u, v}` form):**
Direct interface where reservoir layers `R : Fin q → Finset {x : V // x ∉ ({u, v} : Finset V)}`
live inside `H := deleteVerts G {u, v}`. -/
theorem hamiltonPath_of_disjoint_multiPathAbsorbers_deletePair
    (hGallai : GallaiAPathHyp.{u})
    (hMenger : MengerTwoDisjointHyp.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    {q : ℕ} (R : Fin q → Finset {x : V // x ∉ ({u, v} : Finset V)}) (iLast : Fin q)
    (hR_disj : Pairwise (fun i j => Disjoint (R i) (R j)))
    (hV₀_card : 2 ≤ (Finset.univ \ Finset.univ.biUnion R).card)
    (hq_pow : (Finset.univ \ Finset.univ.biUnion R).card ≤ 2 ^ (q - 1))
    (hR_tough : ∀ i : Fin q,
      IsTough ((deleteVerts G {u, v}).induce (R i : Set {x : V // x ∉ ({u, v} : Finset V)})) 1)
    (hR_expand : ∀ i : Fin q, ∀ I : Finset {x : V // x ∉ ({u, v} : Finset V)},
      IsIndepSet (deleteVerts G {u, v}) I →
      2 * I.card ≤ (extNeighbors (deleteVerts G {u, v}) I ∩ R i).card)
    (hu_close : 4 ≤ (extNeighbors G {u} ∩ (R iLast).map ⟨Subtype.val, Subtype.val_injective⟩).card)
    (hv_close : 4 ≤ (extNeighbors G {v} ∩ (R iLast).map ⟨Subtype.val, Subtype.val_injective⟩).card)
    (S : V → Finset V)
    (hS_sub : ∀ w ∈ Finset.univ.biUnion R,
      S w.1 ⊆ (Finset.univ \ Finset.univ.biUnion R).map ⟨Subtype.val, Subtype.val_injective⟩)
    (hS_disj : ∀ w₁ ∈ Finset.univ.biUnion R, ∀ w₂ ∈ Finset.univ.biUnion R,
      w₁ ≠ w₂ → Disjoint (S w₁.1) (S w₂.1))
    (hS_abs : ∀ w ∈ Finset.univ.biUnion R, MultiPathAbsorber G w.1 (S w.1)) :
    IsHamiltonPath G u v := by
  classical
  let valEmb : {x : V // x ∉ ({u, v} : Finset V)} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let RV : Fin q → Finset V := fun i => (R i).map valEmb
  have hRV_uv : ∀ i : Fin q, u ∉ RV i ∧ v ∉ RV i := by
    intro i
    constructor <;> intro hmem <;> rcases Finset.mem_map.mp hmem with ⟨x, _, hxeq⟩
    · change x.1 = u at hxeq
      exact x.2 (by simp [hxeq])
    · change x.1 = v at hxeq
      exact x.2 (by simp [hxeq])
  have hRV_disj : Pairwise (fun i j => Disjoint (RV i) (RV j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨b, hb, hba⟩
    have hab : b = a := valEmb.injective hba
    exact Finset.disjoint_left.mp (hR_disj hij) ha (hab ▸ hb)
  have hbiUnion_eq : Finset.univ.biUnion RV = (Finset.univ.biUnion R).map valEmb := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, RV]
    constructor
    · rintro ⟨i, y, hy, rfl⟩
      exact ⟨y, ⟨i, hy⟩, rfl⟩
    · rintro ⟨y, ⟨i, hy⟩, rfl⟩
      exact ⟨i, y, hy, rfl⟩
  have hV₀_eq : (Finset.univ \ {u, v}) \ Finset.univ.biUnion RV =
      (Finset.univ \ Finset.univ.biUnion R).map valEmb := by
    ext x
    rw [hbiUnion_eq]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map, valEmb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hxuv, hxnot⟩
      refine ⟨⟨x, hxuv⟩, fun hmem => hxnot ⟨⟨x, hxuv⟩, hmem, rfl⟩, rfl⟩
    · rintro ⟨y, hynot, rfl⟩
      refine ⟨y.2, ?_⟩
      rintro ⟨z, hz, hzy⟩
      exact hynot (Subtype.ext hzy ▸ hz)
  have hV₀_card_eq : ((Finset.univ \ {u, v}) \ Finset.univ.biUnion RV).card =
      (Finset.univ \ Finset.univ.biUnion R).card := by
    rw [hV₀_eq, Finset.card_map]
  have hRV_tough : ∀ i : Fin q, IsTough (G.induce (RV i : Set V)) 1 := by
    intro i
    let e : {x : {y : V // y ∉ ({u, v} : Finset V)} // x ∈ R i} ≃ {z : V // z ∈ RV i} :=
      { toFun := fun x => ⟨x.1.1, Finset.mem_map_of_mem valEmb x.2⟩
        invFun := fun z =>
          have hz : ∃ x ∈ R i, x.1 = z.1 := by
            rcases Finset.mem_map.mp z.2 with ⟨x, hx, hxz⟩
            exact ⟨x, hx, hxz⟩
          ⟨hz.choose, hz.choose_spec.1⟩
        left_inv := fun x => by
          apply Subtype.ext
          apply Subtype.ext
          have hz : ∃ y ∈ R i, y.1 = x.1.1 := ⟨x.1, x.2, rfl⟩
          exact hz.choose_spec.2
        right_inv := fun z => by
          apply Subtype.ext
          have hz : ∃ x ∈ R i, x.1 = z.1 := by
            rcases Finset.mem_map.mp z.2 with ⟨x, hx, hxz⟩
            exact ⟨x, hx, hxz⟩
          exact hz.choose_spec.2 }
    let iso : (deleteVerts G {u, v}).induce (R i : Set {x : V // x ∉ ({u, v} : Finset V)}) ≃g
        G.induce (RV i : Set V) :=
      { toEquiv := e
        map_rel_iff' := fun {_ _} => Iff.rfl }
    exact (hR_tough i).of_iso iso
  have hRV_expand : ∀ i : Fin q, ∀ I : Finset V,
      I ⊆ (Finset.univ \ {u, v}) \ Finset.univ.biUnion RV →
      IsIndepSet G I → 2 * I.card ≤ (extNeighbors G I ∩ RV i).card := by
    intro i I hIsub hIind
    let IH : Finset {x : V // x ∉ ({u, v} : Finset V)} := Finset.univ.filter (fun x => x.1 ∈ I)
    have hIH_card : IH.card = I.card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro y hy
        have hyuv : y ∉ ({u, v} : Finset V) := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hIsub hy)).1).2
        exact ⟨⟨y, hyuv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
    have hIH_ind : IsIndepSet (deleteVerts G {u, v}) IH := by
      rw [isIndepSet_iff] at hIind ⊢
      intro x hx y hy
      exact hIind x.1 (Finset.mem_filter.mp hx).2 y.1 (Finset.mem_filter.mp hy).2
    have hExp := hR_expand i IH hIH_ind
    have hsub : (extNeighbors (deleteVerts G {u, v}) IH ∩ R i).map valEmb ⊆
        extNeighbors G I ∩ RV i := by
      intro z hz
      rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
      rcases Finset.mem_inter.mp hy with ⟨hyN, hyR⟩
      rcases mem_extNeighbors.mp hyN with ⟨hyNotIH, x, hxIH, hadj⟩
      refine Finset.mem_inter.mpr ⟨mem_extNeighbors.mpr ⟨?_, x.1, (Finset.mem_filter.mp hxIH).2, hadj⟩,
        Finset.mem_map_of_mem valEmb hyR⟩
      intro hyI
      exact hyNotIH (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyI⟩)
    calc 2 * I.card = 2 * IH.card := by rw [hIH_card]
      _ ≤ (extNeighbors (deleteVerts G {u, v}) IH ∩ R i).card := hExp
      _ = ((extNeighbors (deleteVerts G {u, v}) IH ∩ R i).map valEmb).card := (Finset.card_map _).symm
      _ ≤ (extNeighbors G I ∩ RV i).card := Finset.card_le_card hsub
  refine hamiltonPath_of_disjoint_multiPathAbsorbers hGallai hMenger G huv RV iLast
    hRV_uv hRV_disj (hV₀_card_eq.symm ▸ hV₀_card) (hV₀_card_eq.symm ▸ hq_pow)
    hRV_tough hRV_expand hu_close hv_close S ?_ ?_ ?_
  · intro w hw
    rw [hbiUnion_eq] at hw
    rw [hV₀_eq]
    rcases Finset.mem_map.mp hw with ⟨w', hw', rfl⟩
    exact hS_sub w' hw'
  · intro w₁ hw₁ w₂ hw₂ hne
    rw [hbiUnion_eq] at hw₁ hw₂
    rcases Finset.mem_map.mp hw₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hw₂ with ⟨b, hb, rfl⟩
    exact hS_disj a ha b hb (fun heq => hne (congrArg Subtype.val heq))
  · intro w hw
    rw [hbiUnion_eq] at hw
    rcases Finset.mem_map.mp hw with ⟨w', hw', rfl⟩
    exact hS_abs w' hw'

/-- **Deterministic Hamilton-Path Assembly with Simple `Absorber`s (`H = deleteVerts G {u, v}` form):**
Immediate specialization of `hamiltonPath_of_disjoint_multiPathAbsorbers_deletePair`. -/
theorem hamiltonPath_of_disjoint_absorbers_deletePair
    (hGallai : GallaiAPathHyp.{u})
    (hMenger : MengerTwoDisjointHyp.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    {q : ℕ} (R : Fin q → Finset {x : V // x ∉ ({u, v} : Finset V)}) (iLast : Fin q)
    (hR_disj : Pairwise (fun i j => Disjoint (R i) (R j)))
    (hV₀_card : 2 ≤ (Finset.univ \ Finset.univ.biUnion R).card)
    (hq_pow : (Finset.univ \ Finset.univ.biUnion R).card ≤ 2 ^ (q - 1))
    (hR_tough : ∀ i : Fin q,
      IsTough ((deleteVerts G {u, v}).induce (R i : Set {x : V // x ∉ ({u, v} : Finset V)})) 1)
    (hR_expand : ∀ i : Fin q, ∀ I : Finset {x : V // x ∉ ({u, v} : Finset V)},
      IsIndepSet (deleteVerts G {u, v}) I →
      2 * I.card ≤ (extNeighbors (deleteVerts G {u, v}) I ∩ R i).card)
    (hu_close : 4 ≤ (extNeighbors G {u} ∩ (R iLast).map ⟨Subtype.val, Subtype.val_injective⟩).card)
    (hv_close : 4 ≤ (extNeighbors G {v} ∩ (R iLast).map ⟨Subtype.val, Subtype.val_injective⟩).card)
    (S : V → Finset V)
    (hS_sub : ∀ w ∈ Finset.univ.biUnion R,
      S w.1 ⊆ (Finset.univ \ Finset.univ.biUnion R).map ⟨Subtype.val, Subtype.val_injective⟩)
    (hS_disj : ∀ w₁ ∈ Finset.univ.biUnion R, ∀ w₂ ∈ Finset.univ.biUnion R,
      w₁ ≠ w₂ → Disjoint (S w₁.1) (S w₂.1))
    (hS_abs : ∀ w ∈ Finset.univ.biUnion R, Absorber G w.1 (S w.1)) :
    IsHamiltonPath G u v :=
  hamiltonPath_of_disjoint_multiPathAbsorbers_deletePair hGallai hMenger G huv R iLast
    hR_disj hV₀_card hq_pow hR_tough hR_expand hu_close hv_close S
    hS_sub hS_disj (fun w hw => (hS_abs w hw).toMultiPathAbsorber)

end HamiltonAssembly

/-! ## 6. Varying-`j` Deletion Corollary -/

section DeletionCorollary

/-- Deleting any vertex set from a complete graph leaves a complete graph. -/
lemma deleteVerts_top {V : Type*} (S : Finset V) :
    deleteVerts (⊤ : SimpleGraph V) S = ⊤ := by
  ext x y
  simp [Subtype.ext_iff]

/-- **Varying-`j` Deletion Corollary:**
Given any monotone threshold `τ₀ : ℕ → ℝ` and base order `N₀ : ℕ` such that every graph on
`m ≥ N₀` vertices with `IsTough H (τ₀ m)` is Hamilton-connected, every `n`-vertex graph `G` with
`IsTough G (τ₀ n + j / 2)` is `j`-Hamilton-connected provided either `N₀ ≤ n - j` or
`(N₀ : ℝ) ≤ 2 * τ₀ n + 2` (which holds automatically for large `n` and arbitrary varying `j`
whenever `G` is noncomplete, since noncompleteness forces `2 * τ₀ n + 2 ≤ n - j`). -/
theorem jHamiltonConnected_of_tough_threshold
    {V : Type u} [Fintype V] {G : SimpleGraph V}
    {τ₀ : ℕ → ℝ} {N₀ j : ℕ}
    (hmono : Monotone τ₀)
    (hThresh : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      N₀ ≤ Fintype.card W → IsTough H (τ₀ (Fintype.card W)) → IsHamiltonConnected H)
    (hOrder : N₀ ≤ Fintype.card V - j ∨ (N₀ : ℝ) ≤ 2 * τ₀ (Fintype.card V) + 2)
    (hTough : IsTough G (τ₀ (Fintype.card V) + (j : ℝ) / 2)) :
    IsJHamiltonConnected G j := by
  classical
  intro S hSj
  by_cases htop : G = ⊤
  · subst htop
    exact complete_hamiltonConnected (deleteVerts_top S)
  · have hScard_le : S.card ≤ Fintype.card V := Finset.card_le_univ S
    have hcard_del : Fintype.card {v : V // v ∉ S} = Fintype.card V - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hm_le_n : Fintype.card {v : V // v ∉ S} ≤ Fintype.card V := by
      rw [hcard_del]; omega
    have hN₀_le : N₀ ≤ Fintype.card {v : V // v ∉ S} := by
      rw [hcard_del]
      rcases hOrder with h1 | h2
      · omega
      · have hnon := hTough.noncomplete_card_ge htop
        have hsumR : (N₀ : ℝ) + (j : ℝ) ≤ (Fintype.card V : ℝ) := by linarith
        have hsumN : N₀ + j ≤ Fintype.card V := by exact_mod_cast hsumR
        omega
    have hTough_del : IsTough (deleteVerts G S) (τ₀ (Fintype.card {v : V // v ∉ S})) := by
      have h1 : IsTough (deleteVerts G S) (τ₀ (Fintype.card V)) := by
        refine (hTough.of_deleteVerts_le hSj).mono ?_
        linarith
      exact h1.mono (hmono hm_le_n)
    exact hThresh (deleteVerts G S) hN₀_le hTough_del

end DeletionCorollary

end SubSqrtToughness
