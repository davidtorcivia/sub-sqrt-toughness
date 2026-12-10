import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.List.Chain
import SubSqrtToughness.Defs

/-!
# Deterministic Closure, Decoupled Linked Routing, and Theorem 1.1 Assembly

Complete zero-escape-hatch formalization of all deterministic theorems in Section 5 and
Corollary 1.2 of the `1 + n^{2/9} (ln n)^{18}` toughness paper:

## Contents
1. **Lemma 5.1 (`exact_gallai_halving_of_one_tough`):** Exact `⌊|A| / 2⌋` packing of pairwise
   vertex-disjoint `A`-paths in any `1`-tough finite graph given `GallaiAPathHyp`.
2. **Simple-path list calculus & simultaneous multi-path replacement:** `IsSimplePath`,
   `IsUndirSubpath`, and `replace_multiPathAbsorber`.
3. **Minimal spanning linear forest & Hall endpoint matching:** `minimal_linear_forest_endpoints`
   and `exists_endpoint_matching`.
4. **Lemma 5.2 (`hamiltonPath_of_disjoint_multiPathAbsorbers` and `_deletePair`):** Deterministic
   multi-path closure via iterative Gallai halving, Menger closing, and simultaneous multi-path
   absorption.
5. **Lemma 5.3 (`exists_linked_multipath_absorbers`):** Decoupled linked routing via
   `(10 * q)`-connected cut decomposition, Hall neighborhood reservation, `ThomasWollanLinkedHyp`,
   and nested multi-path absorber composition.
6. **Theorem 1.1 deterministic assembly:**
   - `pack_multiPath_by_haxell` (combined Haxell bounded-rank packing handling empty-projection
     roots and globally disjoint middle parts, covering both Claim 1 and Claim 2 of Theorem 1.1),
   - `haxell_margin_good_of_paper_bounds` / `haxell_margin_bad_of_paper_bounds` (deriving the
     finite Haxell arithmetic margins directly from S6–S9),
   - `SamplingWitness`, `SamplingWitness.ofPaperMargins`, and `hamiltonPath_of_sampling_witness`,
   - `hamiltonConnected_of_tough_and_sampling_oracle` / `hamiltonConnected_of_sampling_witness`
     (combining complete-`G`, complete-`H`, and noncomplete-`H` branches),
   - `twoNinthsThreshold` (`1 + n^{2/9} (ln n)^{18}`) and `theorem_1_1_of_sampling_oracle`.
7. **Corollary 1.2 (`jHamiltonConnected_of_tough_threshold`, `corollary_1_2_of_theorem_1_1`):**
   Varying-`j` deletion reduction.
-/

namespace SubSqrtToughness

open SimpleGraph Finset

universe u

/-! ## 1. Lemma 5.1: Exact Gallai Halving on 1-Tough Graphs -/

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

/-- **Lemma 5.1 (Exact Gallai Halving on `1`-Tough Graphs):**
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

/-! ## 2. Simple-Path Lists, Undirected Subpaths, and Simultaneous Replacement -/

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
      rcases hpref with ⟨s, hs⟩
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

/-! ## 3. Minimal Spanning Linear Forest & Hall Endpoint Matching -/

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
  have hex_len : ∃ k : ℕ, ∃ F : List (List W), IsSpanningLinearForest H V₀ P_all F ∧ F.length = k :=
    ⟨F_init.length, F_init, hF_init, rfl⟩
  obtain ⟨F₀, hF₀, hF₀_len⟩ := Nat.find_spec hex_len
  have hF₀_min : ∀ F' : List (List W), IsSpanningLinearForest H V₀ P_all F' → F₀.length ≤ F'.length := by
    intro F' hF'
    rw [hF₀_len]
    exact Nat.find_min' hex_len ⟨F', hF', rfl⟩
  have hF₀_pw_symm : ∀ (i j : Fin F₀.length), i ≠ j → ∀ z, z ∈ F₀[i] → z ∉ F₀[j] :=
    fun i j hij => pairwise_of_symm_getElem (fun h z hz1 hz2 => h z hz2 hz1) hF₀.2.1 hij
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

/-! ## 4. Lemma 5.2: Deterministic Multi-Path Closure -/

section HamiltonClosure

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
  · let Lleft : List V := (p₁.support.map emb).reverse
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
  · let Lleft : List V := (p₂.support.map emb).reverse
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
    exact (hcov x).resolve_right List.not_mem_nil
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

/-- **Lemma 5.2 (Deterministic Multi-Path Closure, ambient vertex-set form):**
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
  obtain ⟨F₀, hF₀, _, hF₀_card, _, hF₀_half⟩ :=
    minimal_linear_forest_endpoints G V₀ P_all hP_all_sp hP_all_sub hP_all_disj
  let E₀ : Finset V := forestEndpoints F₀
  have hE₀_sub : E₀ ⊆ V₀ := by
    intro x hx
    rcases mem_forestEndpoints.mp hx with ⟨C, hC, hxC⟩
    exact (hF₀.2.2.1 x).mpr ⟨C, hC, mem_of_mem_pathEndpoints hxC⟩
  have hMatchEx : ∀ i : Fin q,
      ∃ M : {x : V // x ∈ E₀} ↪ {r : V // r ∈ R i},
        ∀ x : {x : V // x ∈ E₀}, G.Adj x.1 (M x).1 := fun i =>
    exists_endpoint_matching G E₀ (R i) hF₀_half
      (fun I hI => hR_expand i I (hI.trans hE₀_sub))
  let M : ∀ i : Fin q, {x : V // x ∈ E₀} ↪ {r : V // r ∈ R i} := fun i => (hMatchEx i).choose
  have hMadj : ∀ i : Fin q, ∀ x : {x : V // x ∈ E₀}, G.Adj x.1 (M i x).1 :=
    fun i => (hMatchEx i).choose_spec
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
  obtain ⟨Pstar, hPstar_sp, hPstar_hd, hPstar_lt, hPstar_covQ, hPstar_subQ⟩ :=
    close_path_with_menger hMenger G huv E₀ (R iLast) (hR_uv iLast).1 (hR_uv iLast).2
      (hR_tough iLast) (M iLast) (hMadj iLast) hu_close hv_close
      Q hQ_sp hQ_len hQ_not_uv.1 hQ_not_uv.2 hQ_not_Rlast hQ_ends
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

/-- **Lemma 5.2 (Deterministic Multi-Path Closure, `H = deleteVerts G {u, v}` form):**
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

end HamiltonClosure

/-! ## 5. Lemma 5.3: Decoupled Linked Routing -/

section LinkedRouting

/-- Hall's theorem with multiplicity `k`: if every `U ⊆ R` has at least `k * |U|` neighbors in `W`,
then each `w ∈ R` can be assigned a private neighborhood subset `X w ⊆ W` of size `k` such that
the sets `{X w : w ∈ R}` are pairwise disjoint. -/
private lemma exists_disjoint_neighbors_finset {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (R W : Finset V) (k : ℕ)
    (hExpand : ∀ U : Finset V, U ⊆ R →
      k * U.card ≤ (W.filter (fun y => ∃ w ∈ U, H.Adj w y)).card) :
    ∃ X : V → Finset V,
      (∀ w ∈ R, X w ⊆ W) ∧
      (∀ w ∈ R, (X w).card = k) ∧
      (∀ w ∈ R, ∀ y ∈ X w, H.Adj w y) ∧
      (∀ w₁ ∈ R, ∀ w₂ ∈ R, w₁ ≠ w₂ → Disjoint (X w₁) (X w₂)) := by
  classical
  let t : ({w : V // w ∈ R} × Fin k) → Finset V :=
    fun p => W.filter (fun y => H.Adj p.1.1 y)
  have hHall : ∀ s : Finset ({w : V // w ∈ R} × Fin k), s.card ≤ (s.biUnion t).card := by
    intro s
    let U : Finset V := s.image (fun p => p.1.1)
    have hUsub : U ⊆ R := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨p, _, rfl⟩
      exact p.1.2
    let Usub : Finset {w : V // w ∈ R} := Finset.univ.filter (fun w => w.1 ∈ U)
    have hUsub_card : Usub.card = U.card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw; exact (Finset.mem_filter.mp hw).2
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro w hw
        exact ⟨⟨w, hUsub hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
    have hs_le : s.card ≤ k * U.card := by
      have hs_sub : s ⊆ Usub ×ˢ (Finset.univ : Finset (Fin k)) := by
        intro p hp
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
      calc s.card
          ≤ (Usub ×ˢ (Finset.univ : Finset (Fin k))).card := Finset.card_le_card hs_sub
        _ = Usub.card * (Finset.univ : Finset (Fin k)).card := Finset.card_product _ _
        _ = U.card * k := by rw [hUsub_card, Finset.card_univ, Fintype.card_fin]
        _ = k * U.card := mul_comm _ _
    have hN_sub : W.filter (fun y => ∃ w ∈ U, H.Adj w y) ⊆ s.biUnion t := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyW, w, hwU, hadj⟩
      rcases Finset.mem_image.mp hwU with ⟨p, hp, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hyW, hadj⟩⟩
    exact le_trans hs_le (le_trans (hExpand U hUsub) (Finset.card_le_card hN_sub))
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  let X : V → Finset V := fun w =>
    if hw : w ∈ R then (Finset.univ : Finset (Fin k)).image (fun i => f (⟨w, hw⟩, i)) else ∅
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · intro w hw y hy
    dsimp only [X] at hy
    rw [dif_pos hw] at hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact (Finset.mem_filter.mp (hfmem (⟨w, hw⟩, i))).1
  · intro w hw
    dsimp only [X]
    rw [dif_pos hw, Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have hpair := hfinj hij
      exact congrArg Prod.snd hpair
  · intro w hw y hy
    dsimp only [X] at hy
    rw [dif_pos hw] at hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact (Finset.mem_filter.mp (hfmem (⟨w, hw⟩, i))).2
  · intro w₁ hw₁ w₂ hw₂ hne
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    dsimp only [X] at hy1 hy2
    rw [dif_pos hw₁] at hy1
    rw [dif_pos hw₂] at hy2
    rcases Finset.mem_image.mp hy1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨j, _, hfeq⟩
    have hpair := hfinj hfeq
    exact hne (congrArg (fun p => p.1.1) hpair).symm

/-- Lift a walk in `G` whose support stays inside `P` to a walk in `G.induce P`. -/
private def liftWalkInduce {V : Type*} {G : SimpleGraph V} (P : Set V) :
    ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ P) (hb : b ∈ P),
      (∀ x ∈ p.support, x ∈ P) →
      (G.induce P).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, Walk.nil, _, _, _ => Walk.nil
  | a, _, Walk.cons (v := b) h p, ha, hc, hmem =>
    have hb : b ∈ P := hmem b (List.mem_cons_of_mem a p.start_mem_support)
    have h' : (G.induce P).Adj ⟨a, ha⟩ ⟨b, hb⟩ := h
    Walk.cons h' (liftWalkInduce P p hb hc (fun x hx => hmem x (List.mem_cons_of_mem a hx)))

/-- Induced subgraph on a single connected component `C` of `deleteVerts F Z`. -/
private abbrev compSubgraph {W : Type*} (F : SimpleGraph W) (Z : Finset W)
    (C : (deleteVerts F Z).ConnectedComponent) :
    SimpleGraph {v : {x : W // x ∉ Z} // (deleteVerts F Z).connectedComponentMk v = C} :=
  (deleteVerts F Z).induce {v : {x : W // x ∉ Z} | (deleteVerts F Z).connectedComponentMk v = C}

/-- Every connected component induces a connected subgraph. -/
private lemma compSubgraph_connected {W : Type*} (F : SimpleGraph W) (Z : Finset W)
    (C : (deleteVerts F Z).ConnectedComponent) :
    (compSubgraph F Z C).Connected := by
  obtain ⟨v₀, hv₀⟩ := C.exists_rep
  refine @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨v₀, hv₀⟩⟩
  intro a b
  have hreach : (deleteVerts F Z).Reachable a.1 b.1 :=
    ConnectedComponent.exact (a.2.trans b.2.symm)
  obtain ⟨p⟩ := hreach
  have hp_mem : ∀ x ∈ p.support, (deleteVerts F Z).connectedComponentMk x = C := by
    intro x hx
    have hrx : (deleteVerts F Z).Reachable a.1 x := by
      have aux : ∀ {u w : {y : W // y ∉ Z}} (q : (deleteVerts F Z).Walk u w),
          ∀ z ∈ q.support, (deleteVerts F Z).Reachable u z := by
        intro u w q
        induction q with
        | nil =>
          intro z hz
          have : z = _ := List.mem_singleton.mp hz
          subst this
          exact Reachable.refl _
        | cons h q' ih =>
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact Reachable.refl _
          · exact (Adj.reachable h).trans (ih z hz')
      exact aux p x hx
    exact (ConnectedComponent.sound hrx).symm.trans a.2
  exact ⟨liftWalkInduce _ p a.2 b.2 hp_mem⟩

/-- Any noncomplete finite graph that is not `k`-connected admits a cut `S` of size `< k` leaving
at least `2` connected components. -/
private lemma exists_small_separating_cut {W : Type*} [Fintype W] [DecidableEq W]
    {K : SimpleGraph W} {k : ℕ}
    (hnon : K ≠ ⊤) (hnotk : ¬ IsKConnected K k) :
    ∃ S : Finset W, S.card < k ∧ 2 ≤ numComponents (deleteVerts K S) := by
  classical
  by_cases hcard : k + 1 ≤ Nat.card W
  · unfold IsKConnected at hnotk
    push Not at hnotk
    obtain ⟨S, hSk, hnotconn⟩ := hnotk hcard
    have hcardW : Fintype.card W = Nat.card W := Nat.card_eq_fintype_card.symm
    have hSlt : S.card < Fintype.card W := by omega
    have hne : (Finset.univ \ S).Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    obtain ⟨v₀, hv₀⟩ := hne
    have : Nonempty {x : W // x ∉ S} := ⟨⟨v₀, (Finset.mem_sdiff.mp hv₀).2⟩⟩
    have hnotpre : ¬ (deleteVerts K S).Preconnected := fun hpre => hnotconn ⟨hpre⟩
    exact ⟨S, hSk, (two_le_numComponents_iff_not_preconnected _).mpr hnotpre⟩
  · have hnotall : ¬ ∀ a b : W, a ≠ b → K.Adj a b := fun hall =>
      hnon (K.eq_top_iff_forall_ne_adj.mpr hall)
    push Not at hnotall
    rcases hnotall with ⟨a, b, hab, hnadj⟩
    let S : Finset W := Finset.univ \ {a, b}
    have hcardW : Fintype.card W = Nat.card W := Nat.card_eq_fintype_card.symm
    have hpair_card : ({a, b} : Finset W).card = 2 := Finset.card_pair hab
    have hScard : S.card + 2 = Fintype.card W := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({a, b} : Finset W))
      simpa [S, hpair_card, Finset.card_univ] using this
    have hSk : S.card < k := by omega
    have haS : a ∉ S := by simp [S]
    have hbS : b ∉ S := by simp [S]
    have hnotpre : ¬ (deleteVerts K S).Preconnected := by
      intro hpre
      have hreach := hpre ⟨a, haS⟩ ⟨b, hbS⟩
      have hne : (⟨a, haS⟩ : {x : W // x ∉ S}) ≠ ⟨b, hbS⟩ :=
        fun heq => hab (congrArg Subtype.val heq)
      obtain ⟨z, hz⟩ := hreach.nonempty_neighborSet_left hne
      have hz' : K.Adj a z.1 := hz
      have hz_or : z.1 = a ∨ z.1 = b := by
        have hz2 := z.2
        simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and, not_not] at hz2
        exact hz2
      rcases hz_or with hza | hzb
      · exact K.loopless.irrefl a (hza ▸ hz')
      · exact hnadj (hzb ▸ hz')
    exact ⟨S, hSk, (two_le_numComponents_iff_not_preconnected _).mpr hnotpre⟩

/-- Deleting a separating cut `S` inside a single component `C` of `deleteVerts F Z` strictly
enlarges `Z` by `|S| ≥ 1` and increases the number of connected components by at least `1`. -/
private lemma split_component_step {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (Z : Finset W)
    (C : (deleteVerts F Z).ConnectedComponent)
    (S : Finset {v : {x : W // x ∉ Z} // (deleteVerts F Z).connectedComponentMk v = C})
    (h2 : 2 ≤ numComponents (deleteVerts (compSubgraph F Z C) S)) :
    ∃ Z' : Finset W,
      Z ⊆ Z' ∧
      1 ≤ S.card ∧
      Z'.card = Z.card + S.card ∧
      numComponents (deleteVerts F Z) + 1 ≤ numComponents (deleteVerts F Z') := by
  classical
  let valEmb : {v : {x : W // x ∉ Z} // (deleteVerts F Z).connectedComponentMk v = C} ↪ W :=
    ⟨fun u => u.1.1, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  let SW : Finset W := S.map valEmb
  let Z' : Finset W := Z ∪ SW
  have hdisj : Disjoint Z SW := by
    rw [Finset.disjoint_left]
    intro x hxZ hxSW
    rcases Finset.mem_map.mp hxSW with ⟨u, _, rfl⟩
    exact u.1.2 hxZ
  have hSpos : 1 ≤ S.card := by
    by_contra h0
    have hSempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hSempty
    have hconn : (deleteVerts (compSubgraph F Z C) ∅).Connected :=
      (deleteVertsEmptyIso _).connected_iff.mpr (compSubgraph_connected F Z C)
    have h1 : numComponents (deleteVerts (compSubgraph F Z C) ∅) = 1 :=
      (numComponents_eq_one_iff_connected _).mpr hconn
    omega
  have hZ'card : Z'.card = Z.card + S.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
  let fInc : deleteVerts F Z' →g deleteVerts F Z :=
    ⟨fun x => ⟨x.1, fun h => x.2 (Finset.mem_union_left _ h)⟩, fun hadj => hadj⟩
  let π : (deleteVerts F Z').ConnectedComponent → (deleteVerts F Z).ConnectedComponent :=
    ConnectedComponent.map fInc
  let α := {C' : (deleteVerts F Z).ConnectedComponent // C' ≠ C}
  let β := (deleteVerts (compSubgraph F Z C) S).ConnectedComponent
  have hrep_other : ∀ c : α, ∃ v : {x : W // x ∉ Z'},
      (deleteVerts F Z).connectedComponentMk (fInc v) = c.1 := by
    intro c
    obtain ⟨u, hu⟩ := c.1.exists_rep
    have hu_not_SW : u.1 ∉ SW := by
      intro hmem
      rcases Finset.mem_map.mp hmem with ⟨y, _, hy⟩
      have hyu : y.1 = u := Subtype.ext hy
      exact c.2 (hu.symm.trans (hyu ▸ y.2))
    have hu_not_Z' : u.1 ∉ Z' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hZ | hSW
      · exact u.2 hZ
      · exact hu_not_SW hSW
    exact ⟨⟨u.1, hu_not_Z'⟩, hu⟩
  have hrep_in : ∀ D : β, ∃ u : {y : {v : {x : W // x ∉ Z} // (deleteVerts F Z).connectedComponentMk v = C} // y ∉ S},
      (deleteVerts (compSubgraph F Z C) S).connectedComponentMk u = D := fun D => D.exists_rep
  have hu_not_Z' : ∀ u : {y : {v : {x : W // x ∉ Z} // (deleteVerts F Z).connectedComponentMk v = C} // y ∉ S},
      u.1.1.1 ∉ Z' := by
    intro u hmem
    rcases Finset.mem_union.mp hmem with hZ | hSW
    · exact u.1.1.2 hZ
    · rcases Finset.mem_map.mp hSW with ⟨y, hyS, hyEq⟩
      have : y = u.1 := valEmb.injective hyEq
      exact u.2 (this ▸ hyS)
  let φ : α ⊕ β → (deleteVerts F Z').ConnectedComponent
    | Sum.inl c => (deleteVerts F Z').connectedComponentMk (hrep_other c).choose
    | Sum.inr D => (deleteVerts F Z').connectedComponentMk ⟨(hrep_in D).choose.1.1.1, hu_not_Z' (hrep_in D).choose⟩
  have hπ_inl : ∀ c : α, π (φ (Sum.inl c)) = c.1 := fun c => by
    dsimp only [φ, π]
    exact (hrep_other c).choose_spec
  have hπ_inr : ∀ D : β, π (φ (Sum.inr D)) = C := fun D => by
    dsimp only [φ, π]
    exact (hrep_in D).choose.1.2
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    cases x with
    | inl c₁ =>
      cases y with
      | inl c₂ =>
        have hc : c₁.1 = c₂.1 := (hπ_inl c₁).symm.trans ((congrArg π hxy).trans (hπ_inl c₂))
        exact congrArg Sum.inl (Subtype.ext hc)
      | inr D₂ =>
        have hc : c₁.1 = C := (hπ_inl c₁).symm.trans ((congrArg π hxy).trans (hπ_inr D₂))
        exact (c₁.2 hc).elim
    | inr D₁ =>
      cases y with
      | inl c₂ =>
        have hc : C = c₂.1 := (hπ_inr D₁).symm.trans ((congrArg π hxy).trans (hπ_inl c₂))
        exact (c₂.2 hc.symm).elim
      | inr D₂ =>
        let u₁ := (hrep_in D₁).choose
        let u₂ := (hrep_in D₂).choose
        have hreach : (deleteVerts F Z').Reachable ⟨u₁.1.1.1, hu_not_Z' u₁⟩ ⟨u₂.1.1.1, hu_not_Z' u₂⟩ :=
          ConnectedComponent.exact hxy
        obtain ⟨p⟩ := hreach
        have lift_walk : ∀ {a b : {v : W // v ∉ Z'}} (q : (deleteVerts F Z').Walk a b)
            (haC : (deleteVerts F Z).connectedComponentMk (fInc a) = C)
            (hbC : (deleteVerts F Z).connectedComponentMk (fInc b) = C),
            (deleteVerts (compSubgraph F Z C) S).Reachable
              ⟨⟨fInc a, haC⟩, fun hS => a.2 (Finset.mem_union_right _ (Finset.mem_map_of_mem valEmb hS))⟩
              ⟨⟨fInc b, hbC⟩, fun hS => b.2 (Finset.mem_union_right _ (Finset.mem_map_of_mem valEmb hS))⟩ := by
          intro a b q
          induction q with
          | nil =>
            intro haC hbC
            exact Reachable.refl _
          | @cons a' b' c' hadj q' ih =>
            intro haC hcC
            have hbC : (deleteVerts F Z).connectedComponentMk (fInc b') = C := by
              have hstep : (deleteVerts F Z).Adj (fInc a') (fInc b') := hadj
              exact (ConnectedComponent.sound (Adj.reachable hstep)).symm.trans haC
            have hadj' : (deleteVerts (compSubgraph F Z C) S).Adj
                ⟨⟨fInc a', haC⟩, fun hS => a'.2 (Finset.mem_union_right _ (Finset.mem_map_of_mem valEmb hS))⟩
                ⟨⟨fInc b', hbC⟩, fun hS => b'.2 (Finset.mem_union_right _ (Finset.mem_map_of_mem valEmb hS))⟩ :=
              hadj
            exact (Adj.reachable hadj').trans (ih hbC hcC)
        have hreach_sub : (deleteVerts (compSubgraph F Z C) S).Reachable u₁ u₂ :=
          lift_walk p u₁.1.2 u₂.1.2
        have hD : D₁ = D₂ :=
          (hrep_in D₁).choose_spec.symm.trans ((ConnectedComponent.sound hreach_sub).trans (hrep_in D₂).choose_spec)
        exact congrArg Sum.inr hD
  have hcomp_le : numComponents (deleteVerts F Z) + 1 ≤ numComponents (deleteVerts F Z') := by
    let _ : Fintype (deleteVerts F Z).ConnectedComponent := Fintype.ofFinite _
    let _ : Fintype (deleteVerts F Z').ConnectedComponent := Fintype.ofFinite _
    let _ : Fintype α := Fintype.ofFinite _
    let _ : Fintype β := Fintype.ofFinite _
    have hcard_inj : Fintype.card (α ⊕ β) ≤ Fintype.card (deleteVerts F Z').ConnectedComponent :=
      Fintype.card_le_of_injective φ hφ_inj
    have hcard_α : Fintype.card α = Fintype.card (deleteVerts F Z).ConnectedComponent - 1 := by
      have h1 : Fintype.card α = (Finset.univ.erase C).card := by
        refine Fintype.card_of_subtype (Finset.univ.erase C) (fun x => by simp)
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ C), Finset.card_univ]
    have hcard_Z_pos : 1 ≤ Fintype.card (deleteVerts F Z).ConnectedComponent :=
      Fintype.card_pos_iff.mpr ⟨C⟩
    rw [Fintype.card_sum, hcard_α] at hcard_inj
    dsimp only [β] at hcard_inj
    rw [numComponents_eq_fintype_card] at h2
    rw [numComponents_eq_fintype_card, numComponents_eq_fintype_card]
    omega
  exact ⟨Z', Finset.subset_union_left, hSpos, hZ'card, hcomp_le⟩

/-- **Claim 1 of Lemma 5.3 (`k`-connected cut decomposition):**
Starting from any `Z₀` leaving `F - Z₀` nonempty, repeatedly removing cuts of size `< k` from
noncomplete, non-`k`-connected components produces `Z ⊇ Z₀` leaving `F - Z` nonempty such that
every component is complete or `k`-connected and `|Z| ≤ |Z₀| + k * (c(F - Z) - 1)`. -/
private lemma exists_kConnected_cut_decomp {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (Z₀ : Finset W) (k : ℕ)
    (hne₀ : Nonempty {x : W // x ∉ Z₀}) :
    ∃ Z : Finset W,
      Z₀ ⊆ Z ∧
      Nonempty {x : W // x ∉ Z} ∧
      Z.card ≤ Z₀.card + k * (numComponents (deleteVerts F Z) - 1) ∧
      ∀ C : (deleteVerts F Z).ConnectedComponent,
        compSubgraph F Z C = ⊤ ∨ IsKConnected (compSubgraph F Z C) k := by
  classical
  have hmain : ∀ (n : ℕ) (Z : Finset W),
      Fintype.card W - Z.card ≤ n →
      Z₀ ⊆ Z →
      Nonempty {x : W // x ∉ Z} →
      Z.card ≤ Z₀.card + k * (numComponents (deleteVerts F Z) - 1) →
      ∃ Z' : Finset W,
        Z₀ ⊆ Z' ∧
        Nonempty {x : W // x ∉ Z'} ∧
        Z'.card ≤ Z₀.card + k * (numComponents (deleteVerts F Z') - 1) ∧
        ∀ C : (deleteVerts F Z').ConnectedComponent,
          compSubgraph F Z' C = ⊤ ∨ IsKConnected (compSubgraph F Z' C) k := by
    intro n
    induction n with
    | zero =>
      intro Z hle _ hne _
      exfalso
      obtain ⟨v⟩ := hne
      have hv : v.1 ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩
      have hpos : 0 < (Finset.univ \ Z).card := Finset.card_pos.mpr ⟨v.1, hv⟩
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at hpos
      omega
    | succ n ih =>
      intro Z hle hsub hne hcard
      by_cases hall : ∀ C : (deleteVerts F Z).ConnectedComponent,
          compSubgraph F Z C = ⊤ ∨ IsKConnected (compSubgraph F Z C) k
      · exact ⟨Z, hsub, hne, hcard, hall⟩
      · push Not at hall
        rcases hall with ⟨C, hnon, hnotk⟩
        obtain ⟨S, hSk, h2⟩ := exists_small_separating_cut hnon hnotk
        obtain ⟨Z', hZZ', hSpos, hZ'card, hcomp_inc⟩ := split_component_step F Z C S h2
        have hZ'card_le : Z'.card ≤ Fintype.card W := Finset.card_le_univ Z'
        have hcomp_pos : 1 ≤ numComponents (deleteVerts F Z) := numComponents_pos (deleteVerts F Z)
        have hcomp'_ge2 : 2 ≤ numComponents (deleteVerts F Z') := by omega
        have hne' : Nonempty {x : W // x ∉ Z'} := by
          have hpos : 0 < Nat.card (deleteVerts F Z').ConnectedComponent := by
            unfold numComponents at hcomp'_ge2; omega
          obtain ⟨C'⟩ := (Nat.card_pos_iff.mp hpos).1
          obtain ⟨v, _⟩ := C'.exists_rep
          exact ⟨v⟩
        have hZ'_bound : Z'.card ≤ Z₀.card + k * (numComponents (deleteVerts F Z') - 1) := by
          have h1 : Z.card + S.card ≤ Z₀.card + k * (numComponents (deleteVerts F Z) - 1) + k := by omega
          have h2' : k * (numComponents (deleteVerts F Z) - 1) + k = k * numComponents (deleteVerts F Z) := by
            cases hM : numComponents (deleteVerts F Z) with
            | zero => omega
            | succ m => simp [Nat.mul_succ]
          have h3 : k * numComponents (deleteVerts F Z) ≤ k * (numComponents (deleteVerts F Z') - 1) :=
            Nat.mul_le_mul_left k (by omega)
          omega
        exact ih Z' (by omega) (hsub.trans hZZ') hne' hZ'_bound
  exact hmain (Fintype.card W - Z₀.card) Z₀ (le_refl _) (Finset.Subset.refl Z₀) hne₀ (by omega)

/-- **Claim 2a of Lemma 5.3 (sequential terminal selection):**
Given a cut `Z` in `H[V_route]` with component statistics satisfying the survival budget, selects
for every `w ∈ R_ind` distinct portals `x_w ≠ y_w ∈ X w` and pairwise distinct terminals
`zL_w ∈ B_wx w x_w`, `zR_w ∈ B_wx w y_w` sharing a common component of `H[V_route] - Z`. -/
private lemma select_linked_terminals {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (V_route R_ind : Finset V) (q h_route r₀ z0Card : ℕ)
    (X : V → Finset V) (B_wx : V → V → Finset V)
    (Z : Finset {v : V // v ∈ V_route})
    (hneZ : Nonempty {x : {v : V // v ∈ V_route} // x ∉ Z})
    (hRind_le : R_ind.card ≤ q)
    (hh_ge : 4 ≤ h_route)
    (hr₀_ge : 4 ≤ r₀)
    (hBudget : 10 * (z0Card + 2 * q) ≤ h_route * r₀)
    (hZ_stats :
      (numComponents (deleteVerts (H.induce (V_route : Set V)) Z) = 1 ∧ Z.card = z0Card) ∨
      (2 ≤ numComponents (deleteVerts (H.induce (V_route : Set V)) Z) ∧
        Z.card ≤ 2 * z0Card ∧
        numComponents (deleteVerts (H.induce (V_route : Set V)) Z) * r₀ ≤ 2 * z0Card))
    (hB_sub : ∀ w ∈ R_ind, ∀ x ∈ X w, B_wx w x ⊆ V_route)
    (hB_card : ∀ w ∈ R_ind, ∀ x ∈ X w, (B_wx w x).card = r₀)
    (hB_disj : ∀ w ∈ R_ind, ∀ x₁ ∈ X w, ∀ x₂ ∈ X w, x₁ ≠ x₂ → Disjoint (B_wx w x₁) (B_wx w x₂))
    (hB_total_card : ∀ w ∈ R_ind, ((X w).biUnion (B_wx w)).card = h_route * r₀) :
    ∃ (compOf : V → (deleteVerts (H.induce (V_route : Set V)) Z).ConnectedComponent)
      (xOf yOf zLOf zROf : V → V),
      (∀ w ∈ R_ind,
        xOf w ∈ X w ∧ yOf w ∈ X w ∧ xOf w ≠ yOf w ∧
        zLOf w ∈ B_wx w (xOf w) ∧ zROf w ∈ B_wx w (yOf w) ∧
        zLOf w ≠ zROf w ∧
        (∃ (h1 : zLOf w ∈ V_route) (h2 : ⟨zLOf w, h1⟩ ∉ Z),
          (deleteVerts (H.induce (V_route : Set V)) Z).connectedComponentMk ⟨⟨zLOf w, h1⟩, h2⟩ = compOf w) ∧
        (∃ (h1 : zROf w ∈ V_route) (h2 : ⟨zROf w, h1⟩ ∉ Z),
          (deleteVerts (H.induce (V_route : Set V)) Z).connectedComponentMk ⟨⟨zROf w, h1⟩, h2⟩ = compOf w)) ∧
      (∀ w₁ ∈ R_ind, ∀ w₂ ∈ R_ind, w₁ ≠ w₂ →
        zLOf w₁ ≠ zLOf w₂ ∧ zROf w₁ ≠ zROf w₂ ∧ zLOf w₁ ≠ zROf w₂) := by
  classical
  let H_route : SimpleGraph {v : V // v ∈ V_route} := H.induce (V_route : Set V)
  let Z_V : Finset V := Z.map ⟨Subtype.val, Subtype.val_injective⟩
  have hZ_V_card : Z_V.card = Z.card := Finset.card_map _
  have hmem_ZV : ∀ (v : {x : V // x ∈ V_route}), v.1 ∈ Z_V ↔ v ∈ Z := by
    intro v
    simp only [Z_V, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨u, hu, huv⟩; exact (Subtype.ext huv) ▸ hu
    · intro hv; exact ⟨v, hv, rfl⟩
  let _ : Fintype (deleteVerts H_route Z).ConnectedComponent := Fintype.ofFinite _
  have hseq : ∀ (L : List V), L.Nodup → (∀ w ∈ L, w ∈ R_ind) →
      ∃ (compOf : V → (deleteVerts H_route Z).ConnectedComponent)
        (xOf yOf zLOf zROf : V → V),
        (∀ w ∈ L,
          xOf w ∈ X w ∧ yOf w ∈ X w ∧ xOf w ≠ yOf w ∧
          zLOf w ∈ B_wx w (xOf w) ∧ zROf w ∈ B_wx w (yOf w) ∧
          zLOf w ≠ zROf w ∧
          (∃ (h1 : zLOf w ∈ V_route) (h2 : ⟨zLOf w, h1⟩ ∉ Z),
            (deleteVerts H_route Z).connectedComponentMk ⟨⟨zLOf w, h1⟩, h2⟩ = compOf w) ∧
          (∃ (h1 : zROf w ∈ V_route) (h2 : ⟨zROf w, h1⟩ ∉ Z),
            (deleteVerts H_route Z).connectedComponentMk ⟨⟨zROf w, h1⟩, h2⟩ = compOf w)) ∧
        (∀ w₁ ∈ L, ∀ w₂ ∈ L, w₁ ≠ w₂ →
          zLOf w₁ ≠ zLOf w₂ ∧ zROf w₁ ≠ zROf w₂ ∧ zLOf w₁ ≠ zROf w₂) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      obtain ⟨v₀⟩ := hneZ
      exact ⟨fun _ => (deleteVerts H_route Z).connectedComponentMk v₀,
        fun _ => v₀.1.1, fun _ => v₀.1.1, fun _ => v₀.1.1, fun _ => v₀.1.1,
        by simp, by simp⟩
    | cons w rest ih =>
      intro hnd hsubL
      have hw_not_rest : w ∉ rest := (List.nodup_cons.mp hnd).1
      have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hw_ind : w ∈ R_ind := hsubL w List.mem_cons_self
      obtain ⟨compOf, xOf, yOf, zLOf, zROf, hrest_info, hrest_disj⟩ :=
        ih hrest_nd (fun w' hw' => hsubL w' (List.mem_cons_of_mem w hw'))
      let T_used : Finset V := rest.toFinset.image zLOf ∪ rest.toFinset.image zROf
      have hT_card : T_used.card ≤ 2 * q := by
        have hrest_sub : rest.toFinset ⊆ R_ind := fun w' hw' =>
          hsubL w' (List.mem_cons_of_mem w (List.mem_toFinset.mp hw'))
        have hrest_card : rest.toFinset.card ≤ q := le_trans (Finset.card_le_card hrest_sub) hRind_le
        calc T_used.card
            ≤ (rest.toFinset.image zLOf).card + (rest.toFinset.image zROf).card := Finset.card_union_le _ _
          _ ≤ rest.toFinset.card + rest.toFinset.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ ≤ 2 * q := by omega
      let Bw : Finset V := (X w).biUnion (B_wx w)
      let B_avail : Finset V := Bw \ (Z_V ∪ T_used)
      have hex_pair : ∃ (Cw : (deleteVerts H_route Z).ConnectedComponent)
          (xw yw zL zR : V),
          xw ∈ X w ∧ yw ∈ X w ∧ xw ≠ yw ∧
          zL ∈ B_wx w xw ∧ zL ∈ B_avail ∧
          zR ∈ B_wx w yw ∧ zR ∈ B_avail ∧
          (∃ (h1 : zL ∈ V_route) (h2 : ⟨zL, h1⟩ ∉ Z),
            (deleteVerts H_route Z).connectedComponentMk ⟨⟨zL, h1⟩, h2⟩ = Cw) ∧
          (∃ (h1 : zR ∈ V_route) (h2 : ⟨zR, h1⟩ ∉ Z),
            (deleteVerts H_route Z).connectedComponentMk ⟨⟨zR, h1⟩, h2⟩ = Cw) := by
        by_contra hno
        let compPart : (deleteVerts H_route Z).ConnectedComponent → Finset V := fun C =>
          B_avail.filter (fun z => ∃ (h1 : z ∈ V_route) (h2 : ⟨z, h1⟩ ∉ Z),
            (deleteVerts H_route Z).connectedComponentMk ⟨⟨z, h1⟩, h2⟩ = C)
        have hcompPart_le : ∀ C : (deleteVerts H_route Z).ConnectedComponent, (compPart C).card ≤ r₀ := by
          intro C
          rcases (compPart C).eq_empty_or_nonempty with hEmp | ⟨z₀, hz₀⟩
          · rw [hEmp]; simp
          · rcases Finset.mem_filter.mp hz₀ with ⟨hz₀_av, h1₀, h2₀, hC₀⟩
            rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hz₀_av).1 with ⟨x₀, hx₀, hz₀_x₀⟩
            have hsub : compPart C ⊆ B_wx w x₀ := by
              intro z hz
              rcases Finset.mem_filter.mp hz with ⟨hz_av, h1, h2, hC⟩
              rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hz_av).1 with ⟨x, hx, hz_x⟩
              by_cases hxx₀ : x = x₀
              · exact hxx₀ ▸ hz_x
              · exfalso
                exact hno ⟨C, x₀, x, z₀, z, hx₀, hx, Ne.symm hxx₀, hz₀_x₀, hz₀_av, hz_x, hz_av,
                  ⟨h1₀, h2₀, hC₀⟩, ⟨h1, h2, hC⟩⟩
            exact le_trans (Finset.card_le_card hsub) (le_of_eq (hB_card w hw_ind x₀ hx₀))
        have hBavail_sub : B_avail ⊆ Finset.univ.biUnion compPart := by
          intro z hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzB, hzNot⟩
          rcases Finset.mem_biUnion.mp hzB with ⟨x, hx, hzx⟩
          have hzV : z ∈ V_route := hB_sub w hw_ind x hx hzx
          have hzZ : (⟨z, hzV⟩ : {v : V // v ∈ V_route}) ∉ Z := fun hmem =>
            hzNot (Finset.mem_union_left _ ((hmem_ZV ⟨z, hzV⟩).mpr hmem))
          let C := (deleteVerts H_route Z).connectedComponentMk ⟨⟨z, hzV⟩, hzZ⟩
          exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_filter.mpr ⟨hz, hzV, hzZ, rfl⟩⟩
        have hBavail_le : B_avail.card ≤ numComponents (deleteVerts H_route Z) * r₀ := by
          calc B_avail.card
              ≤ (Finset.univ.biUnion compPart).card := Finset.card_le_card hBavail_sub
            _ ≤ ∑ C : (deleteVerts H_route Z).ConnectedComponent, (compPart C).card := Finset.card_biUnion_le
            _ ≤ ∑ _C : (deleteVerts H_route Z).ConnectedComponent, r₀ := Finset.sum_le_sum fun C _ => hcompPart_le C
            _ = numComponents (deleteVerts H_route Z) * r₀ := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, numComponents_eq_fintype_card]
        have hBw_le : h_route * r₀ ≤ B_avail.card + Z_V.card + T_used.card := by
          have hsub : Bw ⊆ B_avail ∪ (Z_V ∪ T_used) := by
            intro z hz
            by_cases h : z ∈ Z_V ∪ T_used
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, h⟩)
          calc h_route * r₀ = Bw.card := (hB_total_card w hw_ind).symm
            _ ≤ (B_avail ∪ (Z_V ∪ T_used)).card := Finset.card_le_card hsub
            _ ≤ B_avail.card + (Z_V ∪ T_used).card := Finset.card_union_le _ _
            _ ≤ B_avail.card + (Z_V.card + T_used.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
            _ = B_avail.card + Z_V.card + T_used.card := (Nat.add_assoc _ _ _).symm
        have hhr_pos : 16 ≤ h_route * r₀ := by nlinarith
        have hBavail_le' : B_avail.card ≤ numComponents (deleteVerts (H.induce (V_route : Set V)) Z) * r₀ :=
          hBavail_le
        rcases hZ_stats with ⟨hM1, hZeq⟩ | ⟨_, hZle, hMr₀⟩
        · have h4r : 4 * r₀ ≤ h_route * r₀ := Nat.mul_le_mul_right r₀ hh_ge
          rw [hZ_V_card, hZeq] at hBw_le
          rw [hM1, one_mul] at hBavail_le'
          omega
        · rw [hZ_V_card] at hBw_le
          omega
      rcases hex_pair with ⟨Cw, xw, yw, zL, zR, hxw, hyw, hxy, hzL_B, hzL_av, hzR_B, hzR_av, hzL_C, hzR_C⟩
      have hzL_ne_zR : zL ≠ zR := fun heq =>
        Finset.disjoint_left.mp (hB_disj w hw_ind xw hxw yw hyw hxy) hzL_B (heq ▸ hzR_B)
      have hzL_not_T : zL ∉ T_used := fun h => (Finset.mem_sdiff.mp hzL_av).2 (Finset.mem_union_right _ h)
      have hzR_not_T : zR ∉ T_used := fun h => (Finset.mem_sdiff.mp hzR_av).2 (Finset.mem_union_right _ h)
      refine ⟨Function.update compOf w Cw, Function.update xOf w xw, Function.update yOf w yw,
        Function.update zLOf w zL, Function.update zROf w zR, ?_, ?_⟩
      · intro w' hw'
        rcases List.mem_cons.mp hw' with rfl | hw'r
        · simp [Function.update, hxw, hyw, hxy, hzL_B, hzR_B, hzL_ne_zR, hzL_C, hzR_C]
        · have hne : w' ≠ w := fun heq => hw_not_rest (heq ▸ hw'r)
          simpa [Function.update, hne] using hrest_info w' hw'r
      · intro w₁ hw₁ w₂ hw₂ hne
        rcases List.mem_cons.mp hw₁ with rfl | hw₁r <;>
          rcases List.mem_cons.mp hw₂ with rfl | hw₂r
        · exact (hne rfl).elim
        · have hne₂ : w₂ ≠ w₁ := hne.symm
          simp only [Function.update_self, Function.update_of_ne hne₂]
          refine ⟨?_, ?_, ?_⟩
          · intro heq
            exact hzL_not_T (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w₂, List.mem_toFinset.mpr hw₂r, heq.symm⟩))
          · intro heq
            exact hzR_not_T (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w₂, List.mem_toFinset.mpr hw₂r, heq.symm⟩))
          · intro heq
            exact hzL_not_T (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w₂, List.mem_toFinset.mpr hw₂r, heq.symm⟩))
        · have hne₁ : w₁ ≠ w₂ := hne
          simp only [Function.update_self, Function.update_of_ne hne₁]
          refine ⟨?_, ?_, ?_⟩
          · intro heq
            exact hzL_not_T (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w₁, List.mem_toFinset.mpr hw₁r, heq⟩))
          · intro heq
            exact hzR_not_T (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w₁, List.mem_toFinset.mpr hw₁r, heq⟩))
          · intro heq
            exact hzR_not_T (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w₁, List.mem_toFinset.mpr hw₁r, heq⟩))
        · have h1 : w₁ ≠ w := fun heq => hw_not_rest (heq ▸ hw₁r)
          have h2 : w₂ ≠ w := fun heq => hw_not_rest (heq ▸ hw₂r)
          simpa [Function.update, h1, h2] using hrest_disj w₁ hw₁r w₂ hw₂r hne
  obtain ⟨compOf, xOf, yOf, zLOf, zROf, hinfo, hdisj⟩ :=
    hseq R_ind.toList (Finset.nodup_toList R_ind) (fun w hw => Finset.mem_toList.mp hw)
  exact ⟨compOf, xOf, yOf, zLOf, zROf,
    fun w hw => hinfo w (Finset.mem_toList.mpr hw),
    fun w₁ hw₁ w₂ hw₂ hne => hdisj w₁ (Finset.mem_toList.mpr hw₁) w₂ (Finset.mem_toList.mpr hw₂) hne⟩

/-- **Claim 2b of Lemma 5.3 (component-wise routing via `ThomasWollanLinkedHyp`):**
Routes all terminal pairs `(zLOf w, zROf w)` (`w ∈ R_ind`) into globally pairwise vertex-disjoint
simple paths in `H[V_route] - Z`, using direct edges in complete components and `hTW` in
`(10 * q)`-connected components. -/
private lemma route_component_paths
    (hTW : ThomasWollanLinkedHyp.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (V_route R_ind : Finset V) (q : ℕ)
    (Z : Finset {v : V // v ∈ V_route})
    (hRind_le : R_ind.card ≤ q)
    (hZ_comps : ∀ C : (deleteVerts (H.induce (V_route : Set V)) Z).ConnectedComponent,
      compSubgraph (H.induce (V_route : Set V)) Z C = ⊤ ∨
      IsKConnected (compSubgraph (H.induce (V_route : Set V)) Z C) (10 * q))
    (compOf : V → (deleteVerts (H.induce (V_route : Set V)) Z).ConnectedComponent)
    (zLOf zROf : V → V)
    (hterm_ne : ∀ w ∈ R_ind, zLOf w ≠ zROf w)
    (hterm_L : ∀ w ∈ R_ind, ∃ (h1 : zLOf w ∈ V_route) (h2 : ⟨zLOf w, h1⟩ ∉ Z),
      (deleteVerts (H.induce (V_route : Set V)) Z).connectedComponentMk ⟨⟨zLOf w, h1⟩, h2⟩ = compOf w)
    (hterm_R : ∀ w ∈ R_ind, ∃ (h1 : zROf w ∈ V_route) (h2 : ⟨zROf w, h1⟩ ∉ Z),
      (deleteVerts (H.induce (V_route : Set V)) Z).connectedComponentMk ⟨⟨zROf w, h1⟩, h2⟩ = compOf w)
    (hterm_disj : ∀ w₁ ∈ R_ind, ∀ w₂ ∈ R_ind, w₁ ≠ w₂ →
      zLOf w₁ ≠ zLOf w₂ ∧ zROf w₁ ≠ zROf w₂ ∧ zLOf w₁ ≠ zROf w₂) :
    ∃ P' : ∀ w : {w : V // w ∈ R_ind}, H.Walk (zLOf w.1) (zROf w.1),
      (∀ w, (P' w).IsPath) ∧
      (∀ w, ∀ v ∈ (P' w).support,
        ∃ (h1 : v ∈ V_route) (h2 : ⟨v, h1⟩ ∉ Z),
          (deleteVerts (H.induce (V_route : Set V)) Z).connectedComponentMk ⟨⟨v, h1⟩, h2⟩ = compOf w.1) ∧
      (∀ w₁ w₂, w₁ ≠ w₂ → ∀ v ∈ (P' w₁).support, v ∉ (P' w₂).support) := by
  classical
  let H_route : SimpleGraph {v : V // v ∈ V_route} := H.induce (V_route : Set V)
  have hcomp_route : ∀ C : (deleteVerts H_route Z).ConnectedComponent,
      ∃ P : ∀ w : {w : V // w ∈ R_ind ∧ compOf w = C}, H.Walk (zLOf w.1) (zROf w.1),
        (∀ w, (P w).IsPath) ∧
        (∀ w, ∀ v ∈ (P w).support,
          ∃ (h1 : v ∈ V_route) (h2 : ⟨v, h1⟩ ∉ Z),
            (deleteVerts H_route Z).connectedComponentMk ⟨⟨v, h1⟩, h2⟩ = C) ∧
        (∀ w₁ w₂, w₁ ≠ w₂ → ∀ v ∈ (P w₁).support, v ∉ (P w₂).support) := by
    intro C
    let RC : Finset V := R_ind.filter (fun w => compOf w = C)
    let qC : ℕ := RC.card
    let eC : Fin qC ≃ {w : V // w ∈ RC} := (Fintype.equivFinOfCardEq (Fintype.card_coe RC)).symm
    let VC := {v : {x : {y : V // y ∈ V_route} // x ∉ Z} // (deleteVerts H_route Z).connectedComponentMk v = C}
    let K : SimpleGraph VC := compSubgraph H_route Z C
    let emb : K ↪g H :=
      { toFun := fun v => v.1.1.1
        inj' := fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h))
        map_rel_iff' := Iff.rfl }
    have hVC_s : ∀ i : Fin qC, ∃ v : VC, emb v = zLOf (eC i).1 := fun i => by
      have hw : (eC i).1 ∈ R_ind := (Finset.mem_filter.mp (eC i).2).1
      have hC : compOf (eC i).1 = C := (Finset.mem_filter.mp (eC i).2).2
      rcases hterm_L (eC i).1 hw with ⟨h1, h2, h3⟩
      exact ⟨⟨⟨⟨zLOf (eC i).1, h1⟩, h2⟩, h3.trans hC⟩, rfl⟩
    have hVC_t : ∀ i : Fin qC, ∃ v : VC, emb v = zROf (eC i).1 := fun i => by
      have hw : (eC i).1 ∈ R_ind := (Finset.mem_filter.mp (eC i).2).1
      have hC : compOf (eC i).1 = C := (Finset.mem_filter.mp (eC i).2).2
      rcases hterm_R (eC i).1 hw with ⟨h1, h2, h3⟩
      exact ⟨⟨⟨⟨zROf (eC i).1, h1⟩, h2⟩, h3.trans hC⟩, rfl⟩
    let s : Fin qC → VC := fun i => (hVC_s i).choose
    let t : Fin qC → VC := fun i => (hVC_t i).choose
    have hs_eq : ∀ i, emb (s i) = zLOf (eC i).1 := fun i => (hVC_s i).choose_spec
    have ht_eq : ∀ i, emb (t i) = zROf (eC i).1 := fun i => (hVC_t i).choose_spec
    have hs_inj : Function.Injective s := by
      intro i j hij
      by_contra hne
      have hwne : (eC i).1 ≠ (eC j).1 := fun h => hne (eC.injective (Subtype.ext h))
      have hiR : (eC i).1 ∈ R_ind := (Finset.mem_filter.mp (eC i).2).1
      have hjR : (eC j).1 ∈ R_ind := (Finset.mem_filter.mp (eC j).2).1
      exact (hterm_disj _ hiR _ hjR hwne).1 ((hs_eq i).symm.trans ((congrArg emb hij).trans (hs_eq j)))
    have ht_inj : Function.Injective t := by
      intro i j hij
      by_contra hne
      have hwne : (eC i).1 ≠ (eC j).1 := fun h => hne (eC.injective (Subtype.ext h))
      have hiR : (eC i).1 ∈ R_ind := (Finset.mem_filter.mp (eC i).2).1
      have hjR : (eC j).1 ∈ R_ind := (Finset.mem_filter.mp (eC j).2).1
      exact (hterm_disj _ hiR _ hjR hwne).2.1 ((ht_eq i).symm.trans ((congrArg emb hij).trans (ht_eq j)))
    have hst_ne : ∀ i j : Fin qC, s i ≠ t j := by
      intro i j heq
      have hiR : (eC i).1 ∈ R_ind := (Finset.mem_filter.mp (eC i).2).1
      have hjR : (eC j).1 ∈ R_ind := (Finset.mem_filter.mp (eC j).2).1
      by_cases hij : i = j
      · subst hij
        exact (hterm_ne _ hiR) ((hs_eq i).symm.trans ((congrArg emb heq).trans (ht_eq i)))
      · have hwne : (eC i).1 ≠ (eC j).1 := fun h => hij (eC.injective (Subtype.ext h))
        exact (hterm_disj _ hiR _ hjR hwne).2.2 ((hs_eq i).symm.trans ((congrArg emb heq).trans (ht_eq j)))
    have hK_paths : ∃ PK : ∀ i : Fin qC, K.Walk (s i) (t i),
        (∀ i, (PK i).IsPath) ∧
        Pairwise (fun i j => ∀ v : VC, v ∈ (PK i).support → v ∉ (PK j).support) := by
      by_cases hqC0 : qC = 0
      · exact ⟨fun i => (Nat.not_lt_zero i.1 (hqC0 ▸ i.2)).elim,
          fun i => (Nat.not_lt_zero i.1 (hqC0 ▸ i.2)).elim,
          fun i => (Nat.not_lt_zero i.1 (hqC0 ▸ i.2)).elim⟩
      · have hqC_pos : 1 ≤ qC := Nat.pos_of_ne_zero hqC0
        rcases hZ_comps C with htop | hconn
        · have htop' : K = ⊤ := htop
          have hadj : ∀ i : Fin qC, K.Adj (s i) (t i) := fun i => by
            rw [htop']; exact hst_ne i i
          refine ⟨fun i => Walk.cons (hadj i) Walk.nil, fun i => ?_, fun i j hij v hv1 hv2 => ?_⟩
          · exact Walk.IsPath.cons Walk.IsPath.nil (by simp [hst_ne i i])
          · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv1 hv2
            rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
            · exact hij (hs_inj h)
            · exact hst_ne i j h
            · exact hst_ne j i h.symm
            · exact hij (ht_inj h)
        · have hqC_le : qC ≤ q := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hRind_le
          have hconn' : IsKConnected K (10 * qC) := hconn.mono (Nat.mul_le_mul_left 10 hqC_le)
          have hlinked : IsKLinked K qC := hTW K qC hqC_pos hconn'
          exact hlinked.2 s t hs_inj ht_inj hst_ne
    obtain ⟨PK, hPK_path, hPK_disj⟩ := hK_paths
    let idxOf : {w : V // w ∈ R_ind ∧ compOf w = C} → Fin qC :=
      fun w => eC.symm ⟨w.1, Finset.mem_filter.mpr w.2⟩
    have hidx_val : ∀ w : {w : V // w ∈ R_ind ∧ compOf w = C}, (eC (idxOf w)).1 = w.1 := fun w => by
      dsimp only [idxOf]
      rw [Equiv.apply_symm_apply]
    let P : ∀ w : {w : V // w ∈ R_ind ∧ compOf w = C}, H.Walk (zLOf w.1) (zROf w.1) := fun w =>
      ((PK (idxOf w)).map emb.toHom).copy
        (by change emb (s (idxOf w)) = zLOf w.1; rw [hs_eq, hidx_val])
        (by change emb (t (idxOf w)) = zROf w.1; rw [ht_eq, hidx_val])
    have hP_supp : ∀ w, (P w).support = (PK (idxOf w)).support.map emb := fun w => by
      dsimp only [P]
      rw [Walk.support_copy, Walk.support_map]
      rfl
    refine ⟨P, ?_, ?_, ?_⟩
    · intro w
      exact Walk.IsPath.mk' (hP_supp w ▸ (hPK_path (idxOf w)).support_nodup.map emb.injective)
    · intro w v hv
      rw [hP_supp w, List.mem_map] at hv
      rcases hv with ⟨u, _, rfl⟩
      exact ⟨u.1.1.2, u.1.2, u.2⟩
    · intro w₁ w₂ hne v hv1 hv2
      rw [hP_supp w₁, List.mem_map] at hv1
      rw [hP_supp w₂, List.mem_map] at hv2
      rcases hv1 with ⟨u₁, hu₁, rfl⟩
      rcases hv2 with ⟨u₂, hu₂, huEq⟩
      have hidx_ne : idxOf w₁ ≠ idxOf w₂ := fun heq => by
        have h1 : (eC (idxOf w₁)).1 = (eC (idxOf w₂)).1 := congrArg (fun i => (eC i).1) heq
        rw [hidx_val, hidx_val] at h1
        exact hne (Subtype.ext h1)
      exact hPK_disj hidx_ne u₁ hu₁ (emb.injective huEq ▸ hu₂)
  let compP := fun C => (hcomp_route C).choose
  have hcompP_path := fun C => (hcomp_route C).choose_spec.1
  have hcompP_mem := fun C => (hcomp_route C).choose_spec.2.1
  have hcompP_disj := fun C => (hcomp_route C).choose_spec.2.2
  let P' : ∀ w : {w : V // w ∈ R_ind}, H.Walk (zLOf w.1) (zROf w.1) :=
    fun w => compP (compOf w.1) ⟨w.1, w.2, rfl⟩
  have hsupp_eq : ∀ (C₁ C₂ : (deleteVerts H_route Z).ConnectedComponent) (h : C₁ = C₂)
      (w : V) (hw : w ∈ R_ind) (h2 : compOf w = C₂),
      (compP C₁ ⟨w, hw, h2.trans h.symm⟩).support = (compP C₂ ⟨w, hw, h2⟩).support := by
    rintro C _ rfl _ _ _; rfl
  refine ⟨P', fun w => hcompP_path (compOf w.1) _, fun w v hv => hcompP_mem (compOf w.1) _ v hv, ?_⟩
  intro w₁ w₂ hne v hv1 hv2
  by_cases hCeq : compOf w₁.1 = compOf w₂.1
  · have hne' : (⟨w₁.1, w₁.2, rfl⟩ : {w : V // w ∈ R_ind ∧ compOf w = compOf w₁.1}) ≠
        ⟨w₂.1, w₂.2, hCeq.symm⟩ := fun heq =>
      hne (Subtype.ext (congrArg (Subtype.val : {w : V // w ∈ R_ind ∧ compOf w = compOf w₁.1} → V) heq))
    have hv2' : v ∈ (compP (compOf w₁.1) ⟨w₂.1, w₂.2, hCeq.symm⟩).support := by
      rw [hsupp_eq (compOf w₁.1) (compOf w₂.1) hCeq w₂.1 w₂.2 rfl]
      exact hv2
    exact hcompP_disj (compOf w₁.1) _ _ hne' v hv1 hv2'
  · rcases hcompP_mem (compOf w₁.1) _ v hv1 with ⟨_, _, hC1⟩
    rcases hcompP_mem (compOf w₂.1) _ v hv2 with ⟨_, _, hC2⟩
    exact hCeq (hC1.symm.trans hC2)

/-- **Nested multi-path absorber composition (Step 3 of Lemma 5.3):**
Given a root `w` adjacent to distinct portals `x_w ≠ y_w ∈ V_route`, a simple path `P' : H.Walk zL zR`
inside `(V_route \ Z_ex) \ {x_w, y_w}` with edges `x_w—zL` and `zR—y_w`, and pairwise disjoint
multi-path absorbers `{A v ⊆ V_abs : v ∈ V_route \ Z_ex}`, constructs `MultiPathAbsorber H w S`
on `S = {x_w, y_w} ∪ T' ∪ T'.biUnion A` where `T' = P'.support.toFinset`. -/
private lemma compose_nested_multiPathAbsorber {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (V_route V_abs Z_ex : Finset V)
    (hdisj_VA : Disjoint V_route V_abs)
    (A : V → Finset V)
    (hA_sub : ∀ v ∈ V_route \ Z_ex, A v ⊆ V_abs)
    (hA_abs : ∀ v ∈ V_route \ Z_ex, MultiPathAbsorber H v (A v))
    (hA_disj : ∀ u ∈ V_route \ Z_ex, ∀ v ∈ V_route \ Z_ex, u ≠ v → Disjoint (A u) (A v))
    {w xw yw zL zR : V}
    (hw_not_V : w ∉ V_route) (hw_not_A : w ∉ V_abs)
    (hxw_V : xw ∈ V_route) (hyw_V : yw ∈ V_route) (hxy : xw ≠ yw)
    (h_w_x : H.Adj w xw) (h_w_y : H.Adj w yw)
    (h_x_zL : H.Adj xw zL) (h_zR_y : H.Adj zR yw)
    (P' : H.Walk zL zR) (hP'_path : P'.IsPath)
    (hP'_sub : ∀ v ∈ P'.support, v ∈ V_route \ Z_ex)
    (hx_not_P' : xw ∉ P'.support) (hy_not_P' : yw ∉ P'.support) :
    let T' : Finset V := P'.support.toFinset
    let S : Finset V := {xw, yw} ∪ T' ∪ T'.biUnion A
    S ⊆ V_route ∪ V_abs ∧ MultiPathAbsorber H w S := by
  classical
  let T' : Finset V := P'.support.toFinset
  let S : Finset V := {xw, yw} ∪ T' ∪ T'.biUnion A
  have hT'_sub_U : T' ⊆ V_route \ Z_ex := fun v hv => hP'_sub v (List.mem_toFinset.mp hv)
  have hsub_all : S ⊆ V_route ∪ V_abs := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hvA
    · rcases Finset.mem_union.mp hv1 with hvxy | hvT
      · rcases Finset.mem_insert.mp hvxy with rfl | hvy
        · exact Finset.mem_union_left _ hxw_V
        · rw [Finset.mem_singleton.mp hvy]; exact Finset.mem_union_left _ hyw_V
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp (hT'_sub_U hvT)).1
    · rcases Finset.mem_biUnion.mp hvA with ⟨u, huT, hvu⟩
      exact Finset.mem_union_right _ (hA_sub u (hT'_sub_U huT) hvu)
  refine ⟨hsub_all, ?_, ?_⟩
  · intro hwS
    rcases Finset.mem_union.mp (hsub_all hwS) with hwV | hwA
    · exact hw_not_V hwV
    · exact hw_not_A hwA
  · let p1 : H.Walk xw zR := Walk.cons h_x_zL P'
    have hp1_path : p1.IsPath := Walk.IsPath.cons hP'_path hx_not_P'
    have hy_not_p1 : yw ∉ p1.support := by
      simp [p1, Walk.support_cons, hxy.symm, hy_not_P']
    let Pw : H.Walk xw yw := p1.concat h_zR_y
    have hPw_path : Pw.IsPath := Walk.IsPath.concat hp1_path hy_not_p1 h_zR_y
    have hPw_supp : ∀ z : V, z ∈ Pw.support ↔ z = xw ∨ z = yw ∨ z ∈ T' := by
      intro z
      dsimp only [Pw, p1, T']
      rw [Walk.support_concat, List.mem_append, List.mem_singleton, Walk.support_cons,
        List.mem_cons, List.mem_toFinset]
      constructor
      · rintro ((rfl | hz) | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hz)
        · exact Or.inr (Or.inl rfl)
      · rintro (rfl | rfl | hz)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr rfl
        · exact Or.inl (Or.inr hz)
    let Qw : H.Walk xw yw := Walk.cons h_w_x.symm (Walk.cons h_w_y Walk.nil)
    have hQw_path : Qw.IsPath :=
      Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [h_w_y.ne]))
        (by simp [h_w_x.ne.symm, hxy])
    have hQw_supp : ∀ z : V, z ∈ Qw.support ↔ z = xw ∨ z = w ∨ z = yw := by
      intro z; simp [Qw]
    let topPair : AbsorberPathPair H :=
      { src := xw, dst := yw, ne := hxy, base := Pw, abs := Qw,
        base_isPath := hPw_path, abs_isPath := hQw_path }
    let subParts : V → List (AbsorberPathPair H) := fun v =>
      if hv : v ∈ V_route \ Z_ex then (hA_abs v hv).2.choose else []
    have hsubParts_eq : ∀ v (hv : v ∈ V_route \ Z_ex), subParts v = (hA_abs v hv).2.choose :=
      fun v hv => dif_pos hv
    let parts : List (AbsorberPathPair H) := topPair :: T'.toList.flatMap subParts
    refine ⟨parts, ?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro p hp z hzTop hzP
        rcases List.mem_flatMap.mp hp with ⟨v, hvL, hpv⟩
        have hvU : v ∈ V_route \ Z_ex := hT'_sub_U (Finset.mem_toList.mp hvL)
        rw [hsubParts_eq v hvU] at hpv
        have hzAv : z ∈ A v := ((hA_abs v hvU).2.choose_spec.2.2.1 z).mpr ⟨p, hpv, hzP⟩
        have hzRoute : z ∈ V_route := by
          rcases (hPw_supp z).mp hzTop with rfl | rfl | hzT
          · exact hxw_V
          · exact hyw_V
          · exact (Finset.mem_sdiff.mp (hT'_sub_U hzT)).1
        exact Finset.disjoint_left.mp hdisj_VA hzRoute (hA_sub v hvU hzAv)
      · rw [List.pairwise_flatMap]
        refine ⟨?_, ?_⟩
        · intro v hvL
          have hvU : v ∈ V_route \ Z_ex := hT'_sub_U (Finset.mem_toList.mp hvL)
          rw [hsubParts_eq v hvU]
          exact (hA_abs v hvU).2.choose_spec.1
        · refine (Finset.nodup_toList T').imp_of_mem fun {v₁ v₂} hv₁ hv₂ hne p₁ hp₁ p₂ hp₂ z hz₁ hz₂ => ?_
          have hv₁U : v₁ ∈ V_route \ Z_ex := hT'_sub_U (Finset.mem_toList.mp hv₁)
          have hv₂U : v₂ ∈ V_route \ Z_ex := hT'_sub_U (Finset.mem_toList.mp hv₂)
          rw [hsubParts_eq v₁ hv₁U] at hp₁
          rw [hsubParts_eq v₂ hv₂U] at hp₂
          have hz₁A : z ∈ A v₁ := ((hA_abs v₁ hv₁U).2.choose_spec.2.2.1 z).mpr ⟨p₁, hp₁, hz₁⟩
          have hz₂A : z ∈ A v₂ := ((hA_abs v₂ hv₂U).2.choose_spec.2.2.1 z).mpr ⟨p₂, hp₂, hz₂⟩
          exact Finset.disjoint_left.mp (hA_disj v₁ hv₁U v₂ hv₂U hne) hz₁A hz₂A
    · rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro p hp z hzTop hzP
        rcases List.mem_flatMap.mp hp with ⟨v, hvL, hpv⟩
        have hvT : v ∈ T' := Finset.mem_toList.mp hvL
        have hvU : v ∈ V_route \ Z_ex := hT'_sub_U hvT
        rw [hsubParts_eq v hvU] at hpv
        have hzvA : z = v ∨ z ∈ A v := ((hA_abs v hvU).2.choose_spec.2.2.2 z).mpr ⟨p, hpv, hzP⟩
        rcases (hQw_supp z).mp hzTop with rfl | rfl | rfl
        · rcases hzvA with hEq | hzAv
          · exact hx_not_P' (hEq ▸ List.mem_toFinset.mp hvT)
          · exact Finset.disjoint_left.mp hdisj_VA hxw_V (hA_sub v hvU hzAv)
        · rcases hzvA with hEq | hzAv
          · exact hw_not_V (hEq ▸ (Finset.mem_sdiff.mp hvU).1)
          · exact hw_not_A (hA_sub v hvU hzAv)
        · rcases hzvA with hEq | hzAv
          · exact hy_not_P' (hEq ▸ List.mem_toFinset.mp hvT)
          · exact Finset.disjoint_left.mp hdisj_VA hyw_V (hA_sub v hvU hzAv)
      · rw [List.pairwise_flatMap]
        refine ⟨?_, ?_⟩
        · intro v hvL
          have hvU : v ∈ V_route \ Z_ex := hT'_sub_U (Finset.mem_toList.mp hvL)
          rw [hsubParts_eq v hvU]
          exact (hA_abs v hvU).2.choose_spec.2.1
        · refine (Finset.nodup_toList T').imp_of_mem fun {v₁ v₂} hv₁ hv₂ hne p₁ hp₁ p₂ hp₂ z hz₁ hz₂ => ?_
          have hv₁U : v₁ ∈ V_route \ Z_ex := hT'_sub_U (Finset.mem_toList.mp hv₁)
          have hv₂U : v₂ ∈ V_route \ Z_ex := hT'_sub_U (Finset.mem_toList.mp hv₂)
          rw [hsubParts_eq v₁ hv₁U] at hp₁
          rw [hsubParts_eq v₂ hv₂U] at hp₂
          have h1 : z = v₁ ∨ z ∈ A v₁ := ((hA_abs v₁ hv₁U).2.choose_spec.2.2.2 z).mpr ⟨p₁, hp₁, hz₁⟩
          have h2 : z = v₂ ∨ z ∈ A v₂ := ((hA_abs v₂ hv₂U).2.choose_spec.2.2.2 z).mpr ⟨p₂, hp₂, hz₂⟩
          rcases h1 with rfl | hz₁A <;> rcases h2 with hEq | hz₂A
          · exact hne hEq
          · exact Finset.disjoint_left.mp hdisj_VA (Finset.mem_sdiff.mp hv₁U).1 (hA_sub v₂ hv₂U hz₂A)
          · exact Finset.disjoint_left.mp hdisj_VA (Finset.mem_sdiff.mp hv₂U).1 (hA_sub v₁ hv₁U (hEq ▸ hz₁A))
          · exact Finset.disjoint_left.mp (hA_disj v₁ hv₁U v₂ hv₂U hne) hz₁A hz₂A
    · intro z
      constructor
      · intro hz
        rcases Finset.mem_union.mp hz with hz1 | hzA
        · rcases Finset.mem_union.mp hz1 with hzxy | hzT
          · rcases Finset.mem_insert.mp hzxy with rfl | hzy
            · exact ⟨topPair, List.mem_cons_self, (hPw_supp _).mpr (Or.inl rfl)⟩
            · rw [Finset.mem_singleton.mp hzy]
              exact ⟨topPair, List.mem_cons_self, (hPw_supp _).mpr (Or.inr (Or.inl rfl))⟩
          · exact ⟨topPair, List.mem_cons_self, (hPw_supp _).mpr (Or.inr (Or.inr hzT))⟩
        · rcases Finset.mem_biUnion.mp hzA with ⟨v, hvT, hzv⟩
          have hvU : v ∈ V_route \ Z_ex := hT'_sub_U hvT
          rcases ((hA_abs v hvU).2.choose_spec.2.2.1 z).mp hzv with ⟨p, hp, hzp⟩
          refine ⟨p, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, Finset.mem_toList.mpr hvT, ?_⟩), hzp⟩
          rw [hsubParts_eq v hvU]; exact hp
      · rintro ⟨p, hp, hzp⟩
        rcases List.mem_cons.mp hp with rfl | hpRest
        · rcases (hPw_supp z).mp hzp with rfl | rfl | hzT
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hzT)
        · rcases List.mem_flatMap.mp hpRest with ⟨v, hvL, hpv⟩
          have hvT : v ∈ T' := Finset.mem_toList.mp hvL
          have hvU : v ∈ V_route \ Z_ex := hT'_sub_U hvT
          rw [hsubParts_eq v hvU] at hpv
          have hzv : z ∈ A v := ((hA_abs v hvU).2.choose_spec.2.2.1 z).mpr ⟨p, hpv, hzp⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hvT, hzv⟩)
    · intro z
      constructor
      · rintro (rfl | hz)
        · exact ⟨topPair, List.mem_cons_self, (hQw_supp _).mpr (Or.inr (Or.inl rfl))⟩
        · rcases Finset.mem_union.mp hz with hz1 | hzA
          · rcases Finset.mem_union.mp hz1 with hzxy | hzT
            · rcases Finset.mem_insert.mp hzxy with rfl | hzy
              · exact ⟨topPair, List.mem_cons_self, (hQw_supp _).mpr (Or.inl rfl)⟩
              · rw [Finset.mem_singleton.mp hzy]
                exact ⟨topPair, List.mem_cons_self, (hQw_supp _).mpr (Or.inr (Or.inr rfl))⟩
            · have hzU : z ∈ V_route \ Z_ex := hT'_sub_U hzT
              rcases ((hA_abs z hzU).2.choose_spec.2.2.2 z).mp (Or.inl rfl) with ⟨p, hp, hzp⟩
              refine ⟨p, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨z, Finset.mem_toList.mpr hzT, ?_⟩), hzp⟩
              rw [hsubParts_eq z hzU]; exact hp
          · rcases Finset.mem_biUnion.mp hzA with ⟨v, hvT, hzv⟩
            have hvU : v ∈ V_route \ Z_ex := hT'_sub_U hvT
            rcases ((hA_abs v hvU).2.choose_spec.2.2.2 z).mp (Or.inr hzv) with ⟨p, hp, hzp⟩
            refine ⟨p, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, Finset.mem_toList.mpr hvT, ?_⟩), hzp⟩
            rw [hsubParts_eq v hvU]; exact hp
      · rintro ⟨p, hp, hzp⟩
        rcases List.mem_cons.mp hp with rfl | hpRest
        · rcases (hQw_supp z).mp hzp with rfl | rfl | rfl
          · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
        · rcases List.mem_flatMap.mp hpRest with ⟨v, hvL, hpv⟩
          have hvT : v ∈ T' := Finset.mem_toList.mp hvL
          have hvU : v ∈ V_route \ Z_ex := hT'_sub_U hvT
          rw [hsubParts_eq v hvU] at hpv
          rcases ((hA_abs v hvU).2.choose_spec.2.2.2 z).mpr ⟨p, hpv, hzp⟩ with rfl | hzv
          · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ hvT))
          · exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hvT, hzv⟩))

/-- **Lemma 5.3 (Decoupled Linked Routing):**
Given pairwise disjoint `R_fin, V_route, V_abs` in `H`, `Z_ex ⊆ V_route`, private pairwise disjoint
multi-path absorbers `{A v ⊆ V_abs : v ∈ V_route \ Z_ex}`, `t_route`-toughness of `H[V_route]`,
and Hall expansion + linkedness/survival bounds on `R_fin`, every `w ∈ R_fin` receives a
`MultiPathAbsorber H w (S w)` with `S w ⊆ V_route ∪ V_abs` and `{S w : w ∈ R_fin}` pairwise
vertex-disjoint. -/
theorem exists_linked_multipath_absorbers
    (hTW : ThomasWollanLinkedHyp.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V)
    (R_fin V_route V_abs Z_ex : Finset V)
    (t_route : ℝ) (h_route r₀ : ℕ)
    (hdisj_RV : Disjoint R_fin V_route)
    (hdisj_RA : Disjoint R_fin V_abs)
    (hdisj_VA : Disjoint V_route V_abs)
    (hZ_sub : Z_ex ⊆ V_route)
    -- Retained for paper parity (implied by `4 ≤ r₀` and `(r₀ : ℝ) ≤ t_route`).
    (_ht_pos : 0 < t_route)
    (hh_ge : 4 ≤ h_route)
    (hr₀_ge : 4 ≤ r₀)
    (hr₀_le : (r₀ : ℝ) ≤ t_route)
    (A : V → Finset V)
    (hA_sub : ∀ v ∈ V_route \ Z_ex, A v ⊆ V_abs)
    (hA_abs : ∀ v ∈ V_route \ Z_ex, MultiPathAbsorber H v (A v))
    (hA_disj : ∀ u ∈ V_route \ Z_ex, ∀ v ∈ V_route \ Z_ex, u ≠ v → Disjoint (A u) (A v))
    (hTough : IsTough (H.induce (V_route : Set V)) t_route)
    (hExpand : ∀ U : Finset V, U ⊆ R_fin →
      h_route * U.card ≤ (extNeighbors H U ∩ V_route).card)
    (hLink : 1 ≤ R_fin.card → 2000 * (R_fin.card : ℝ) ≤ t_route)
    (hBudget : 1 ≤ R_fin.card →
      10 * (Z_ex.card + R_fin.card * h_route + 2 * R_fin.card) ≤ h_route * r₀) :
    ∃ S : V → Finset V,
      (∀ w ∈ R_fin, S w ⊆ V_route ∪ V_abs ∧ MultiPathAbsorber H w (S w)) ∧
      (∀ w₁ ∈ R_fin, ∀ w₂ ∈ R_fin, w₁ ≠ w₂ → Disjoint (S w₁) (S w₂)) := by
  classical
  -- Step 0: Trivial empty case `q = 0`.
  by_cases hq0 : R_fin.card = 0
  · have hRempty : R_fin = ∅ := Finset.card_eq_zero.mp hq0
    subst hRempty
    exact ⟨fun _ => ∅, by simp, by simp⟩
  have hq_pos : 1 ≤ R_fin.card := Nat.pos_of_ne_zero hq0
  let q : ℕ := R_fin.card
  -- Step 1: Hall reservation of pairwise disjoint `X w ⊆ N_H(w) ∩ V_route` of size `h_route`.
  have hExpand' : ∀ U : Finset V, U ⊆ R_fin →
      h_route * U.card ≤ (V_route.filter (fun y => ∃ w ∈ U, H.Adj w y)).card := by
    intro U hU
    refine le_trans (hExpand U hU) (Finset.card_le_card ?_)
    intro y hy
    rcases Finset.mem_inter.mp hy with ⟨hyN, hyV⟩
    exact Finset.mem_filter.mpr ⟨hyV, (mem_extNeighbors.mp hyN).2⟩
  obtain ⟨X, hX_sub, hX_card, hX_adj, hX_disj⟩ :=
    exists_disjoint_neighbors_finset H R_fin V_route h_route hExpand'
  let X_all : Finset V := R_fin.biUnion X
  have hX_all_sub : X_all ⊆ V_route := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨w, hw, hyw⟩
    exact hX_sub w hw hyw
  have hX_all_card : X_all.card = q * h_route := by
    rw [Finset.card_biUnion (fun w₁ hw₁ w₂ hw₂ hne => hX_disj w₁ hw₁ w₂ hw₂ hne)]
    calc ∑ w ∈ R_fin, (X w).card = ∑ _w ∈ R_fin, h_route := Finset.sum_congr rfl fun w hw => hX_card w hw
      _ = q * h_route := by simp [q]
  -- Step 2: Partition `R_fin = R_dir ⊔ R_ind`.
  let R_dir : Finset V := R_fin.filter (fun w => ∃ x ∈ X w, ∃ y ∈ X w, H.Adj x y)
  let R_ind : Finset V := R_fin \ R_dir
  have hdir_ex : ∀ w ∈ R_dir, ∃ x ∈ X w, ∃ y ∈ X w, H.Adj x y := fun w hw =>
    (Finset.mem_filter.mp hw).2
  let dirS : V → Finset V := fun w =>
    if hw : w ∈ R_dir then
      let x := (hdir_ex w hw).choose
      let y := (hdir_ex w hw).choose_spec.2.choose
      {x, y}
    else ∅
  have hdir_props : ∀ w ∈ R_dir, dirS w ⊆ X w ∧ MultiPathAbsorber H w (dirS w) := by
    intro w hw
    have hwR : w ∈ R_fin := (Finset.mem_filter.mp hw).1
    dsimp only [dirS]
    rw [dif_pos hw]
    set x := (hdir_ex w hw).choose
    have hx_spec := (hdir_ex w hw).choose_spec
    set y := hx_spec.2.choose
    have hy_spec := hx_spec.2.choose_spec
    refine ⟨?_, (Absorber.of_triangle (hX_adj w hwR x hx_spec.1) (hX_adj w hwR y hy_spec.1) hy_spec.2).toMultiPathAbsorber⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzy
    · exact hx_spec.1
    · rw [Finset.mem_singleton.mp hzy]; exact hy_spec.1
  by_cases hRind_empty : R_ind = ∅
  · refine ⟨dirS, ?_, ?_⟩
    · intro w hw
      have hw_dir : w ∈ R_dir := by
        by_contra hnot
        exact Finset.notMem_empty w (hRind_empty ▸ Finset.mem_sdiff.mpr ⟨hw, hnot⟩)
      have hp := hdir_props w hw_dir
      exact ⟨hp.1.trans ((hX_sub w hw).trans Finset.subset_union_left), hp.2⟩
    · intro w₁ hw₁ w₂ hw₂ hne
      have hw₁_dir : w₁ ∈ R_dir := by
        by_contra hnot
        exact Finset.notMem_empty w₁ (hRind_empty ▸ Finset.mem_sdiff.mpr ⟨hw₁, hnot⟩)
      have hw₂_dir : w₂ ∈ R_dir := by
        by_contra hnot
        exact Finset.notMem_empty w₂ (hRind_empty ▸ Finset.mem_sdiff.mpr ⟨hw₂, hnot⟩)
      exact (hX_disj w₁ hw₁ w₂ hw₂ hne).mono (hdir_props w₁ hw₁_dir).1 (hdir_props w₂ hw₂_dir).1
  have hRind_ne : R_ind.Nonempty := Finset.nonempty_iff_ne_empty.mpr hRind_empty
  obtain ⟨w₀, hw₀_ind⟩ := hRind_ne
  have hw₀_fin : w₀ ∈ R_fin := (Finset.mem_sdiff.mp hw₀_ind).1
  let H_route : SimpleGraph {v : V // v ∈ V_route} := H.induce (V_route : Set V)
  have hX_ind : ∀ w ∈ R_ind, IsIndepSet H (X w) := by
    intro w hw
    rw [isIndepSet_iff]
    intro x hx y hy hadj
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, x, hx, y, hy, hadj⟩)
  have hHroute_non : H_route ≠ ⊤ := by
    intro htop
    have hcard2 : 1 < (X w₀).card := by rw [hX_card w₀ hw₀_fin]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard2
    have hne : (⟨a, hX_sub w₀ hw₀_fin ha⟩ : {v : V // v ∈ V_route}) ≠ ⟨b, hX_sub w₀ hw₀_fin hb⟩ :=
      fun heq => hab (congrArg Subtype.val heq)
    have hadj : H_route.Adj ⟨a, hX_sub w₀ hw₀_fin ha⟩ ⟨b, hX_sub w₀ hw₀_fin hb⟩ := by
      rw [htop]; exact hne
    exact (isIndepSet_iff.mp (hX_ind w₀ hw₀_ind)) a ha b hb hadj
  -- Step 3: For each `w ∈ R_ind`, Hall reservation of `B_wx w x ⊆ V_route` of size `r₀`.
  have hB_ex : ∀ w ∈ R_ind,
      ∃ Bw : V → Finset V,
        (∀ x ∈ X w, Bw x ⊆ V_route) ∧
        (∀ x ∈ X w, (Bw x).card = r₀) ∧
        (∀ x ∈ X w, ∀ z ∈ Bw x, H.Adj x z) ∧
        (∀ x₁ ∈ X w, ∀ x₂ ∈ X w, x₁ ≠ x₂ → Disjoint (Bw x₁) (Bw x₂)) := by
    intro w hw
    have hwR : w ∈ R_fin := (Finset.mem_sdiff.mp hw).1
    refine exists_disjoint_neighbors_finset H (X w) V_route r₀ fun U hU => ?_
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · simp
    · let U' : Finset {v : V // v ∈ V_route} := Finset.univ.filter (fun v => v.1 ∈ U)
      have hU'_card : U'.card = U.card := by
        refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
        · intro v hv; exact (Finset.mem_filter.mp hv).2
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro x hx
          exact ⟨⟨x, hX_sub w hwR (hU hx)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      have hU'_ne : U'.Nonempty := Finset.card_pos.mp (hU'_card.symm ▸ Finset.card_pos.mpr hUne)
      have hU'_ind : IsIndepSet H_route U' := by
        rw [isIndepSet_iff]
        intro a ha b hb
        exact (isIndepSet_iff.mp (hX_ind w hw)) a.1 (hU (Finset.mem_filter.mp ha).2)
          b.1 (hU (Finset.mem_filter.mp hb).2)
      have hN_ge : t_route * (U'.card : ℝ) ≤ ((extNeighbors H_route U').card : ℝ) :=
        hTough.indep_extNeighbors_ge hHroute_non hU'_ind hU'_ne
      have hr₀_ge_R : (r₀ : ℝ) * (U.card : ℝ) ≤ ((extNeighbors H_route U').card : ℝ) := by
        rw [← hU'_card]
        exact le_trans (mul_le_mul_of_nonneg_right hr₀_le (Nat.cast_nonneg _)) hN_ge
      have hr₀_ge_N : r₀ * U.card ≤ (extNeighbors H_route U').card := by exact_mod_cast hr₀_ge_R
      have hsub : (extNeighbors H_route U').map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
          V_route.filter (fun y => ∃ x ∈ U, H.Adj x y) := by
        intro y hy
        rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
        rcases (mem_extNeighbors.mp hv).2 with ⟨a, ha, hadj⟩
        exact Finset.mem_filter.mpr ⟨v.2, a.1, (Finset.mem_filter.mp ha).2, hadj⟩
      calc r₀ * U.card ≤ (extNeighbors H_route U').card := hr₀_ge_N
        _ = ((extNeighbors H_route U').map ⟨Subtype.val, Subtype.val_injective⟩).card := (Finset.card_map _).symm
        _ ≤ (V_route.filter (fun y => ∃ x ∈ U, H.Adj x y)).card := Finset.card_le_card hsub
  let B_wx : V → V → Finset V := fun w => if hw : w ∈ R_ind then (hB_ex w hw).choose else fun _ => ∅
  have hB_sub : ∀ w ∈ R_ind, ∀ x ∈ X w, B_wx w x ⊆ V_route := fun w hw => by
    dsimp only [B_wx]; rw [dif_pos hw]; exact (hB_ex w hw).choose_spec.1
  have hB_card : ∀ w ∈ R_ind, ∀ x ∈ X w, (B_wx w x).card = r₀ := fun w hw => by
    dsimp only [B_wx]; rw [dif_pos hw]; exact (hB_ex w hw).choose_spec.2.1
  have hB_adj : ∀ w ∈ R_ind, ∀ x ∈ X w, ∀ z ∈ B_wx w x, H.Adj x z := fun w hw => by
    dsimp only [B_wx]; rw [dif_pos hw]; exact (hB_ex w hw).choose_spec.2.2.1
  have hB_disj : ∀ w ∈ R_ind, ∀ x₁ ∈ X w, ∀ x₂ ∈ X w, x₁ ≠ x₂ → Disjoint (B_wx w x₁) (B_wx w x₂) :=
    fun w hw => by dsimp only [B_wx]; rw [dif_pos hw]; exact (hB_ex w hw).choose_spec.2.2.2
  have hB_total_card : ∀ w ∈ R_ind, ((X w).biUnion (B_wx w)).card = h_route * r₀ := by
    intro w hw
    have hwR : w ∈ R_fin := (Finset.mem_sdiff.mp hw).1
    rw [Finset.card_biUnion (fun x₁ hx₁ x₂ hx₂ hne => hB_disj w hw x₁ hx₁ x₂ hx₂ hne)]
    calc ∑ x ∈ X w, (B_wx w x).card = ∑ _x ∈ X w, r₀ := Finset.sum_congr rfl fun x hx => hB_card w hw x hx
      _ = (X w).card * r₀ := by simp
      _ = h_route * r₀ := by rw [hX_card w hwR]
  -- Step 4 (Claim 1): `(10 * q)`-connected cut decomposition of `H_route` starting from `Z₀ := Z_ex ∪ X_all`.
  let Z₀_V : Finset V := Z_ex ∪ X_all
  have hZ₀_sub : Z₀_V ⊆ V_route := Finset.union_subset hZ_sub hX_all_sub
  have hZ₀_card_le : Z₀_V.card ≤ Z_ex.card + R_fin.card * h_route := by
    calc Z₀_V.card ≤ Z_ex.card + X_all.card := Finset.card_union_le _ _
      _ = Z_ex.card + R_fin.card * h_route := by rw [hX_all_card]
  have hBudget_Z₀ : 10 * (Z₀_V.card + 2 * q) ≤ h_route * r₀ := by
    have hb := hBudget hq_pos
    dsimp only [q]
    omega
  let Z₀ : Finset {v : V // v ∈ V_route} := Finset.univ.filter (fun v => v.1 ∈ Z₀_V)
  have hZ₀_card_eq : Z₀.card = Z₀_V.card := by
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv; exact (Finset.mem_filter.mp hv).2
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro x hx; exact ⟨⟨x, hZ₀_sub hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hne₀ : Nonempty {x : {v : V // v ∈ V_route} // x ∉ Z₀} := by
    have hlt : Z₀_V.card < V_route.card := by
      have hB0_sub : (X w₀).biUnion (B_wx w₀) ⊆ V_route := by
        intro z hz; rcases Finset.mem_biUnion.mp hz with ⟨x, hx, hzx⟩; exact hB_sub w₀ hw₀_ind x hx hzx
      have h1 : ((X w₀).biUnion (B_wx w₀)).card ≤ V_route.card := Finset.card_le_card hB0_sub
      rw [hB_total_card w₀ hw₀_ind] at h1
      have hhr : 16 ≤ h_route * r₀ := by nlinarith
      omega
    have hneV : (V_route \ Z₀_V).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_eq_card hZ₀_sub; omega)
    obtain ⟨v, hv⟩ := hneV
    rcases Finset.mem_sdiff.mp hv with ⟨hvR, hvZ⟩
    exact ⟨⟨⟨v, hvR⟩, fun hmem => hvZ (Finset.mem_filter.mp hmem).2⟩⟩
  obtain ⟨Z, hZ₀Z, hneZ, hZ_card_bound, hZ_comps⟩ :=
    exists_kConnected_cut_decomp H_route Z₀ (10 * q) hne₀
  have hZ_stats :
      (numComponents (deleteVerts H_route Z) = 1 ∧ Z.card = Z₀_V.card) ∨
      (2 ≤ numComponents (deleteVerts H_route Z) ∧
        Z.card ≤ 2 * Z₀_V.card ∧
        numComponents (deleteVerts H_route Z) * r₀ ≤ 2 * Z₀_V.card) := by
    let M : ℕ := numComponents (deleteVerts H_route Z)
    have hM_pos : 1 ≤ M := numComponents_pos (deleteVerts H_route Z)
    by_cases hM1 : M = 1
    · left
      refine ⟨hM1, ?_⟩
      have hle1 : Z.card ≤ Z₀.card := by simpa [M, hM1] using hZ_card_bound
      have hle2 : Z₀.card ≤ Z.card := Finset.card_le_card hZ₀Z
      omega
    · right
      have hM2 : 2 ≤ M := by omega
      have hTM : t_route * (M : ℝ) ≤ (Z.card : ℝ) := hTough Z hM2
      have hLinkR : 2000 * (q : ℝ) ≤ t_route := hLink hq_pos
      have hZ_le_R : (Z.card : ℝ) ≤ (Z₀.card : ℝ) + 10 * (q : ℝ) * (M : ℝ) := by
        have hnat : Z.card ≤ Z₀.card + (10 * q) * M :=
          le_trans hZ_card_bound (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le M 1)) _)
        exact_mod_cast hnat
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hTM_le : t_route * (M : ℝ) ≤ 2 * (Z₀.card : ℝ) := by nlinarith
      have hMr₀_R : (M : ℝ) * (r₀ : ℝ) ≤ 2 * (Z₀.card : ℝ) := by nlinarith
      have hMr₀ : M * r₀ ≤ 2 * Z₀.card := by exact_mod_cast hMr₀_R
      have hZ2_R : (Z.card : ℝ) ≤ 2 * (Z₀.card : ℝ) := by nlinarith
      have hZ2 : Z.card ≤ 2 * Z₀.card := by exact_mod_cast hZ2_R
      rw [hZ₀_card_eq] at hZ2 hMr₀
      exact ⟨hM2, hZ2, hMr₀⟩
  -- Step 5 (Claim 2a): Sequential terminal selection.
  have hRind_le : R_ind.card ≤ q := Finset.card_le_card Finset.sdiff_subset
  obtain ⟨compOf, xOf, yOf, zLOf, zROf, hterm_ind, hterm_disj⟩ :=
    select_linked_terminals H V_route R_ind q h_route r₀ Z₀_V.card X B_wx Z hneZ
      hRind_le hh_ge hr₀_ge hBudget_Z₀ hZ_stats hB_sub hB_card hB_disj hB_total_card
  -- Step 6 (Claim 2b): Component-wise routing via `ThomasWollanLinkedHyp`.
  obtain ⟨P', hP'_path, hP'_comp, hP'_disj⟩ :=
    route_component_paths hTW H V_route R_ind q Z hRind_le hZ_comps compOf zLOf zROf
      (fun w hw => (hterm_ind w hw).2.2.2.2.2.1)
      (fun w hw => (hterm_ind w hw).2.2.2.2.2.2.1)
      (fun w hw => (hterm_ind w hw).2.2.2.2.2.2.2)
      hterm_disj
  have hP'_in_U : ∀ (w : {w : V // w ∈ R_ind}) (v : V), v ∈ (P' w).support →
      v ∈ V_route \ Z_ex ∧ v ∉ X_all := by
    intro w v hv
    rcases hP'_comp w v hv with ⟨h1, h2, _⟩
    have hv_not_Z₀ : v ∉ Z₀_V := fun hmem =>
      h2 (hZ₀Z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
    exact ⟨Finset.mem_sdiff.mpr ⟨h1, fun h => hv_not_Z₀ (Finset.mem_union_left _ h)⟩,
      fun h => hv_not_Z₀ (Finset.mem_union_right _ h)⟩
  -- Step 7: Nested multi-path absorber composition for each `w ∈ R_ind`.
  let T' : V → Finset V := fun w => if hw : w ∈ R_ind then (P' ⟨w, hw⟩).support.toFinset else ∅
  let indS : V → Finset V := fun w => {xOf w, yOf w} ∪ T' w ∪ (T' w).biUnion A
  have hind_props : ∀ w ∈ R_ind, indS w ⊆ V_route ∪ V_abs ∧ MultiPathAbsorber H w (indS w) := by
    intro w hw
    have hwR : w ∈ R_fin := (Finset.mem_sdiff.mp hw).1
    rcases hterm_ind w hw with ⟨hxw, hyw, hxy, hzL, hzR, _, _, _⟩
    have hT'_eq : T' w = (P' ⟨w, hw⟩).support.toFinset := dif_pos hw
    have hindS_eq : indS w = {xOf w, yOf w} ∪ (P' ⟨w, hw⟩).support.toFinset ∪
        (P' ⟨w, hw⟩).support.toFinset.biUnion A := by simp [indS, hT'_eq]
    rw [hindS_eq]
    exact compose_nested_multiPathAbsorber H V_route V_abs Z_ex hdisj_VA A hA_sub hA_abs hA_disj
      (Finset.disjoint_left.mp hdisj_RV hwR)
      (Finset.disjoint_left.mp hdisj_RA hwR)
      (hX_sub w hwR hxw) (hX_sub w hwR hyw) hxy
      (hX_adj w hwR (xOf w) hxw) (hX_adj w hwR (yOf w) hyw)
      (hB_adj w hw (xOf w) hxw (zLOf w) hzL) (hB_adj w hw (yOf w) hyw (zROf w) hzR).symm
      (P' ⟨w, hw⟩) (hP'_path ⟨w, hw⟩)
      (fun v hv => (hP'_in_U ⟨w, hw⟩ v hv).1)
      (fun hm => (hP'_in_U ⟨w, hw⟩ (xOf w) hm).2 (Finset.mem_biUnion.mpr ⟨w, hwR, hxw⟩))
      (fun hm => (hP'_in_U ⟨w, hw⟩ (yOf w) hm).2 (Finset.mem_biUnion.mpr ⟨w, hwR, hyw⟩))
  -- Step 8: Combine `dirS` on `R_dir` and `indS` on `R_ind` and verify global disjointness.
  let S : V → Finset V := fun w => if w ∈ R_dir then dirS w else indS w
  have hS_decomp : ∀ w ∈ R_fin, ∀ z ∈ S w,
      z ∈ X w ∨ (w ∈ R_ind ∧ z ∈ T' w ∧ z ∈ V_route ∧ z ∉ X_all) ∨
      (w ∈ R_ind ∧ ∃ v ∈ T' w, v ∈ V_route \ Z_ex ∧ z ∈ A v ∧ z ∈ V_abs) := by
    intro w hw z hz
    by_cases hdir : w ∈ R_dir
    · dsimp only [S] at hz
      rw [if_pos hdir] at hz
      exact Or.inl ((hdir_props w hdir).1 hz)
    · have hind : w ∈ R_ind := Finset.mem_sdiff.mpr ⟨hw, hdir⟩
      dsimp only [S] at hz
      rw [if_neg hdir] at hz
      rcases Finset.mem_union.mp hz with hz1 | hzA
      · rcases Finset.mem_union.mp hz1 with hzxy | hzT
        · rcases Finset.mem_insert.mp hzxy with rfl | hzy
          · exact Or.inl (hterm_ind w hind).1
          · rw [Finset.mem_singleton.mp hzy]; exact Or.inl (hterm_ind w hind).2.1
        · have hzP : z ∈ (P' ⟨w, hind⟩).support := by
            dsimp only [T'] at hzT; rw [dif_pos hind, List.mem_toFinset] at hzT; exact hzT
          have hzU := hP'_in_U ⟨w, hind⟩ z hzP
          exact Or.inr (Or.inl ⟨hind, hzT, (Finset.mem_sdiff.mp hzU.1).1, hzU.2⟩)
      · rcases Finset.mem_biUnion.mp hzA with ⟨v, hvT, hzv⟩
        have hvP : v ∈ (P' ⟨w, hind⟩).support := by
          dsimp only [T'] at hvT; rw [dif_pos hind, List.mem_toFinset] at hvT; exact hvT
        have hvU := (hP'_in_U ⟨w, hind⟩ v hvP).1
        exact Or.inr (Or.inr ⟨hind, v, hvT, hvU, hzv, hA_sub v hvU hzv⟩)
  refine ⟨S, ?_, ?_⟩
  · intro w hw
    by_cases hdir : w ∈ R_dir
    · dsimp only [S]; rw [if_pos hdir]
      have hp := hdir_props w hdir
      exact ⟨hp.1.trans ((hX_sub w hw).trans Finset.subset_union_left), hp.2⟩
    · have hind : w ∈ R_ind := Finset.mem_sdiff.mpr ⟨hw, hdir⟩
      dsimp only [S]; rw [if_neg hdir]
      exact hind_props w hind
  · intro w₁ hw₁ w₂ hw₂ hne
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases hS_decomp w₁ hw₁ z hz1 with hz1X | ⟨hw₁i, hz1T, hz1V, hz1nX⟩ | ⟨hw₁i, v₁, hv₁T, hv₁U, hz1A, hz1Abs⟩ <;>
      rcases hS_decomp w₂ hw₂ z hz2 with hz2X | ⟨hw₂i, hz2T, hz2V, hz2nX⟩ | ⟨hw₂i, v₂, hv₂T, hv₂U, hz2A, hz2Abs⟩
    · exact Finset.disjoint_left.mp (hX_disj w₁ hw₁ w₂ hw₂ hne) hz1X hz2X
    · exact hz2nX (Finset.mem_biUnion.mpr ⟨w₁, hw₁, hz1X⟩)
    · exact Finset.disjoint_left.mp hdisj_VA (hX_sub w₁ hw₁ hz1X) hz2Abs
    · exact hz1nX (Finset.mem_biUnion.mpr ⟨w₂, hw₂, hz2X⟩)
    · have hp1 : z ∈ (P' ⟨w₁, hw₁i⟩).support := by
        dsimp only [T'] at hz1T; rw [dif_pos hw₁i, List.mem_toFinset] at hz1T; exact hz1T
      have hp2 : z ∈ (P' ⟨w₂, hw₂i⟩).support := by
        dsimp only [T'] at hz2T; rw [dif_pos hw₂i, List.mem_toFinset] at hz2T; exact hz2T
      exact hP'_disj ⟨w₁, hw₁i⟩ ⟨w₂, hw₂i⟩ (fun h => hne (congrArg Subtype.val h)) z hp1 hp2
    · exact Finset.disjoint_left.mp hdisj_VA hz1V hz2Abs
    · exact Finset.disjoint_left.mp hdisj_VA (hX_sub w₂ hw₂ hz2X) hz1Abs
    · exact Finset.disjoint_left.mp hdisj_VA hz2V hz1Abs
    · have hv12 : v₁ ≠ v₂ := by
        intro heq
        subst heq
        have hp1 : v₁ ∈ (P' ⟨w₁, hw₁i⟩).support := by
          dsimp only [T'] at hv₁T; rw [dif_pos hw₁i, List.mem_toFinset] at hv₁T; exact hv₁T
        have hp2 : v₁ ∈ (P' ⟨w₂, hw₂i⟩).support := by
          dsimp only [T'] at hv₂T; rw [dif_pos hw₂i, List.mem_toFinset] at hv₂T; exact hv₂T
        exact hP'_disj ⟨w₁, hw₁i⟩ ⟨w₂, hw₂i⟩ (fun h => hne (congrArg Subtype.val h)) v₁ hp1 hp2
      exact Finset.disjoint_left.mp (hA_disj v₁ hv₁U v₂ hv₂U hv12) hz1A hz2A

end LinkedRouting

/-! ## 6. Theorem 1.1 Deterministic Assembly: Combined Haxell Packing & Final Assembly -/

section TheoremOneAssembly

/-- **Combined Bounded-Rank Haxell Packing for Multi-Path Absorbers (Claims 1 & 2 of Theorem 1.1):**
Given a root set `R_sub`, ambient base region `V_base`, surviving host subset `V_host ⊆ V_base`,
middle region `V_mid`, and per-root candidate families `cand w` of multi-path absorber supports in
`V_base ∪ V_mid` with within-root disjoint `V_base`-projections of size at most `s_max` (possibly
empty) and globally pairwise disjoint `V_mid`-parts across distinct roots: if every root retains
at least `m_surv` candidates with `S ∩ V_base ⊆ V_host`, every `z ∈ V_host` has root-load at most
`L_load`, and `(2 * s_max - 1) * L_load < m_surv`, then every `w ∈ R_sub` receives a support
`S_out w ∈ cand w` inside `V_host ∪ V_mid` such that `{S_out w : w ∈ R_sub}` are pairwise
vertex-disjoint. -/
theorem pack_multiPath_by_haxell
    (hHax : HaxellBoundedRankHyp.{u})
    {V : Type u} [DecidableEq V]
    (H : SimpleGraph V)
    (R_sub V_base V_host V_mid : Finset V)
    (s_max m_surv L_load : ℕ)
    (cand : V → Finset (Finset V))
    (hcand_sub : ∀ w ∈ R_sub, ∀ S ∈ cand w, S ⊆ V_base ∪ V_mid)
    (hcand_abs : ∀ w ∈ R_sub, ∀ S ∈ cand w, MultiPathAbsorber H w S)
    (hcand_proj_card : ∀ w ∈ R_sub, ∀ S ∈ cand w, (S ∩ V_base).card ≤ s_max)
    (hcand_proj_disj : ∀ w ∈ R_sub, ∀ S₁ ∈ cand w, ∀ S₂ ∈ cand w, S₁ ≠ S₂ →
      Disjoint (S₁ ∩ V_base) (S₂ ∩ V_base))
    (hcand_mid_disj : ∀ w₁ ∈ R_sub, ∀ w₂ ∈ R_sub, w₁ ≠ w₂ →
      ∀ S₁ ∈ cand w₁, ∀ S₂ ∈ cand w₂, Disjoint (S₁ ∩ V_mid) (S₂ ∩ V_mid))
    (hSurv : ∀ w ∈ R_sub, m_surv ≤ ((cand w).filter (fun S => S ∩ V_base ⊆ V_host)).card)
    (hLoad : ∀ z ∈ V_host, (R_sub.filter (fun w => ∃ S ∈ cand w, z ∈ S ∩ V_base)).card ≤ L_load)
    (hArith : (2 * s_max - 1) * L_load < m_surv) :
    ∃ S_out : V → Finset V,
      (∀ w ∈ R_sub, S_out w ∈ cand w ∧ S_out w ⊆ V_host ∪ V_mid ∧ MultiPathAbsorber H w (S_out w)) ∧
      (∀ w₁ ∈ R_sub, ∀ w₂ ∈ R_sub, w₁ ≠ w₂ → Disjoint (S_out w₁) (S_out w₂)) := by
  classical
  -- Partition `R_sub = R_empty ⊔ R_pos`, separating roots owning an empty `V_base`-projection candidate.
  let R_empty : Finset V := R_sub.filter (fun w => ∃ S ∈ cand w, S ∩ V_base = ∅)
  let R_pos : Finset V := R_sub \ R_empty
  let surv : V → Finset (Finset V) := fun w => (cand w).filter (fun S => S ∩ V_base ⊆ V_host)
  let projFin : V → Finset (Finset V) := fun w => (surv w).image (fun S => S ∩ V_base)
  let E : V → Set (Finset V) := fun w => (projFin w : Set (Finset V))
  -- For `w ∈ R_pos`, every `S ∈ surv w` has nonempty `V_base`-projection, so `S ↦ S ∩ V_base` is injective on `surv w`.
  have hproj_inj : ∀ w ∈ R_pos, Set.InjOn (fun S => S ∩ V_base) (surv w : Set (Finset V)) := by
    intro w hw S₁ hS₁ S₂ hS₂ hEq
    by_contra hne
    have hwR : w ∈ R_sub := (Finset.mem_sdiff.mp hw).1
    have hnotE : w ∉ R_empty := (Finset.mem_sdiff.mp hw).2
    have hS₁c : S₁ ∈ cand w := (Finset.mem_filter.mp hS₁).1
    have hS₂c : S₂ ∈ cand w := (Finset.mem_filter.mp hS₂).1
    have hdisj : Disjoint (S₁ ∩ V_base) (S₂ ∩ V_base) := hcand_proj_disj w hwR S₁ hS₁c S₂ hS₂c hne
    have hemp : S₁ ∩ V_base = ∅ := by
      dsimp only at hEq
      rw [← hEq] at hdisj
      exact Finset.eq_empty_of_forall_notMem (fun x hx => Finset.disjoint_left.mp hdisj hx hx)
    exact hnotE (Finset.mem_filter.mpr ⟨hwR, S₁, hS₁c, hemp⟩)
  have hproj_card : ∀ w ∈ R_pos, m_surv ≤ (projFin w).card := by
    intro w hw
    have hwR : w ∈ R_sub := (Finset.mem_sdiff.mp hw).1
    dsimp only [projFin]
    rw [Finset.card_image_of_injOn (hproj_inj w hw)]
    exact hSurv w hwR
  have hproj_pw_disj : ∀ w ∈ R_pos, ∀ P₁ ∈ projFin w, ∀ P₂ ∈ projFin w, P₁ ≠ P₂ → Disjoint P₁ P₂ := by
    intro w hw P₁ hP₁ P₂ hP₂ hne
    have hwR : w ∈ R_sub := (Finset.mem_sdiff.mp hw).1
    rcases Finset.mem_image.mp hP₁ with ⟨S₁, hS₁, rfl⟩
    rcases Finset.mem_image.mp hP₂ with ⟨S₂, hS₂, rfl⟩
    have hSne : S₁ ≠ S₂ := fun h => hne (congrArg (fun S => S ∩ V_base) h)
    exact hcand_proj_disj w hwR S₁ (Finset.mem_filter.mp hS₁).1 S₂ (Finset.mem_filter.mp hS₂).1 hSne
  -- Verify bounded-rank Haxell hypotheses on `(R_pos, V_host, s_max, E)`.
  have hHax_rank : ∀ w ∈ R_pos, ∀ P ∈ E w, P ⊆ V_host ∧ P.card ≤ s_max := by
    intro w hw P hP
    have hwR : w ∈ R_sub := (Finset.mem_sdiff.mp hw).1
    rcases Finset.mem_image.mp hP with ⟨S, hS, rfl⟩
    exact ⟨(Finset.mem_filter.mp hS).2, hcand_proj_card w hwR S (Finset.mem_filter.mp hS).1⟩
  have hHax_trans : ∀ U : Finset V, U ⊆ R_pos → U.Nonempty →
      ∀ W : Finset V, W ⊆ V_host → W.card ≤ (2 * s_max - 1) * (U.card - 1) →
        ∃ w ∈ U, ∃ P ∈ E w, Disjoint P W := by
    intro U hU hUne W hWsub hWcard
    by_contra hno
    push Not at hno
    -- For each `w ∈ U`, every `P ∈ projFin w` meets `W`, so `|projFin w| ≤ |W.filter (∃ P ∈ projFin w, z ∈ P)|`.
    have hper_w : ∀ w ∈ U, (projFin w).card ≤ (W.filter (fun z => ∃ P ∈ projFin w, z ∈ P)).card := by
      intro w hw
      have hhit : ∀ P ∈ projFin w, ∃ z ∈ W, z ∈ P := by
        intro P hP
        have hnotd : ¬ Disjoint P W := hno w hw P hP
        rw [Finset.not_disjoint_iff] at hnotd
        rcases hnotd with ⟨z, hzP, hzW⟩
        exact ⟨z, hzW, hzP⟩
      let pick : Finset V → V := fun P => if h : P ∈ projFin w then (hhit P h).choose else w
      have hpick_mem : ∀ P ∈ projFin w, pick P ∈ W.filter (fun z => ∃ P' ∈ projFin w, z ∈ P') := by
        intro P hP
        dsimp only [pick]
        rw [dif_pos hP]
        exact Finset.mem_filter.mpr ⟨(hhit P hP).choose_spec.1, P, hP, (hhit P hP).choose_spec.2⟩
      have hpick_inj : Set.InjOn pick (projFin w : Set (Finset V)) := by
        intro P₁ hP₁ P₂ hP₂ hEq
        have hP₁' : P₁ ∈ projFin w := hP₁
        have hP₂' : P₂ ∈ projFin w := hP₂
        by_contra hne
        have hz1 : pick P₁ ∈ P₁ := by dsimp only [pick]; rw [dif_pos hP₁']; exact (hhit P₁ hP₁').choose_spec.2
        have hz2 : pick P₁ ∈ P₂ := by rw [hEq]; dsimp only [pick]; rw [dif_pos hP₂']; exact (hhit P₂ hP₂').choose_spec.2
        exact Finset.disjoint_left.mp (hproj_pw_disj w (hU hw) P₁ hP₁' P₂ hP₂' hne) hz1 hz2
      calc (projFin w).card
          = ((projFin w).image pick).card := (Finset.card_image_of_injOn hpick_inj).symm
        _ ≤ (W.filter (fun z => ∃ P ∈ projFin w, z ∈ P)).card :=
            Finset.card_le_card (fun z hz => by
              rcases Finset.mem_image.mp hz with ⟨P, hP, rfl⟩
              exact hpick_mem P hP)
    -- Double-count hit `(w, z)` pairs across `U × W`.
    have hlow : U.card * m_surv ≤ ∑ w ∈ U, (W.filter (fun z => ∃ P ∈ projFin w, z ∈ P)).card := by
      calc U.card * m_surv
          = ∑ _w ∈ U, m_surv := by simp
        _ ≤ ∑ w ∈ U, (projFin w).card := Finset.sum_le_sum fun w hw => hproj_card w (hU hw)
        _ ≤ ∑ w ∈ U, (W.filter (fun z => ∃ P ∈ projFin w, z ∈ P)).card := Finset.sum_le_sum hper_w
    have hswap : ∑ w ∈ U, (W.filter (fun z => ∃ P ∈ projFin w, z ∈ P)).card =
        ∑ z ∈ W, (U.filter (fun w => ∃ P ∈ projFin w, z ∈ P)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hhigh : ∑ z ∈ W, (U.filter (fun w => ∃ P ∈ projFin w, z ∈ P)).card ≤ W.card * L_load := by
      calc ∑ z ∈ W, (U.filter (fun w => ∃ P ∈ projFin w, z ∈ P)).card
          ≤ ∑ z ∈ W, (R_sub.filter (fun w => ∃ S ∈ cand w, z ∈ S ∩ V_base)).card := by
            refine Finset.sum_le_sum fun z _ => Finset.card_le_card ?_
            intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hwU, P, hP, hzP⟩
            rcases Finset.mem_image.mp hP with ⟨S, hS, rfl⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hU hwU)).1, S, (Finset.mem_filter.mp hS).1, hzP⟩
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
  obtain ⟨f, hf_mem, hf_disj⟩ := hHax R_pos V_host s_max E hHax_rank hHax_trans
  -- Restore full supports `S_out w` for both `R_empty` and `R_pos`.
  have hEmpty_ex : ∀ w ∈ R_empty, ∃ S ∈ cand w, S ∩ V_base = ∅ := fun w hw =>
    (Finset.mem_filter.mp hw).2
  have hPos_ex : ∀ w ∈ R_pos, ∃ S ∈ surv w, S ∩ V_base = f w := fun w hw => by
    rcases Finset.mem_image.mp (hf_mem w hw) with ⟨S, hS, hEq⟩
    exact ⟨S, hS, hEq⟩
  let S_out : V → Finset V := fun w =>
    if hwE : w ∈ R_empty then (hEmpty_ex w hwE).choose
    else if hwP : w ∈ R_pos then (hPos_ex w hwP).choose
    else ∅
  refine ⟨S_out, ?_, ?_⟩
  · intro w hw
    by_cases hwE : w ∈ R_empty
    · dsimp only [S_out]
      rw [dif_pos hwE]
      set S := (hEmpty_ex w hwE).choose
      have hSc : S ∈ cand w := (hEmpty_ex w hwE).choose_spec.1
      have hSemp : S ∩ V_base = ∅ := (hEmpty_ex w hwE).choose_spec.2
      refine ⟨hSc, ?_, hcand_abs w hw S hSc⟩
      intro x hx
      rcases Finset.mem_union.mp (hcand_sub w hw S hSc hx) with hxB | hxM
      · exfalso
        have : x ∈ S ∩ V_base := Finset.mem_inter.mpr ⟨hx, hxB⟩
        rw [hSemp] at this
        exact Finset.notMem_empty x this
      · exact Finset.mem_union_right _ hxM
    · have hwP : w ∈ R_pos := Finset.mem_sdiff.mpr ⟨hw, hwE⟩
      dsimp only [S_out]
      rw [dif_neg hwE, dif_pos hwP]
      set S := (hPos_ex w hwP).choose
      have hSsurv : S ∈ surv w := (hPos_ex w hwP).choose_spec.1
      have hSc : S ∈ cand w := (Finset.mem_filter.mp hSsurv).1
      have hShost : S ∩ V_base ⊆ V_host := (Finset.mem_filter.mp hSsurv).2
      refine ⟨hSc, ?_, hcand_abs w hw S hSc⟩
      intro x hx
      rcases Finset.mem_union.mp (hcand_sub w hw S hSc hx) with hxB | hxM
      · exact Finset.mem_union_left _ (hShost (Finset.mem_inter.mpr ⟨hx, hxB⟩))
      · exact Finset.mem_union_right _ hxM
  · intro w₁ hw₁ w₂ hw₂ hne
    have hS1_cand : S_out w₁ ∈ cand w₁ := by
      by_cases h1 : w₁ ∈ R_empty
      · dsimp only [S_out]; rw [dif_pos h1]; exact (hEmpty_ex w₁ h1).choose_spec.1
      · have h1p : w₁ ∈ R_pos := Finset.mem_sdiff.mpr ⟨hw₁, h1⟩
        dsimp only [S_out]; rw [dif_neg h1, dif_pos h1p]
        exact (Finset.mem_filter.mp (hPos_ex w₁ h1p).choose_spec.1).1
    have hS2_cand : S_out w₂ ∈ cand w₂ := by
      by_cases h2 : w₂ ∈ R_empty
      · dsimp only [S_out]; rw [dif_pos h2]; exact (hEmpty_ex w₂ h2).choose_spec.1
      · have h2p : w₂ ∈ R_pos := Finset.mem_sdiff.mpr ⟨hw₂, h2⟩
        dsimp only [S_out]; rw [dif_neg h2, dif_pos h2p]
        exact (Finset.mem_filter.mp (hPos_ex w₂ h2p).choose_spec.1).1
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_union.mp (hcand_sub w₁ hw₁ (S_out w₁) hS1_cand hx1) with hxB | hxM
    · by_cases h1 : w₁ ∈ R_empty
      · have h1emp : S_out w₁ ∩ V_base = ∅ := by
          dsimp only [S_out]; rw [dif_pos h1]; exact (hEmpty_ex w₁ h1).choose_spec.2
        exact Finset.notMem_empty x (h1emp ▸ Finset.mem_inter.mpr ⟨hx1, hxB⟩)
      · by_cases h2 : w₂ ∈ R_empty
        · have h2emp : S_out w₂ ∩ V_base = ∅ := by
            dsimp only [S_out]; rw [dif_pos h2]; exact (hEmpty_ex w₂ h2).choose_spec.2
          exact Finset.notMem_empty x (h2emp ▸ Finset.mem_inter.mpr ⟨hx2, hxB⟩)
        · have h1p : w₁ ∈ R_pos := Finset.mem_sdiff.mpr ⟨hw₁, h1⟩
          have h2p : w₂ ∈ R_pos := Finset.mem_sdiff.mpr ⟨hw₂, h2⟩
          have h1eq : S_out w₁ ∩ V_base = f w₁ := by
            dsimp only [S_out]; rw [dif_neg h1, dif_pos h1p]; exact (hPos_ex w₁ h1p).choose_spec.2
          have h2eq : S_out w₂ ∩ V_base = f w₂ := by
            dsimp only [S_out]; rw [dif_neg h2, dif_pos h2p]; exact (hPos_ex w₂ h2p).choose_spec.2
          have hxf1 : x ∈ f w₁ := h1eq ▸ Finset.mem_inter.mpr ⟨hx1, hxB⟩
          have hxf2 : x ∈ f w₂ := h2eq ▸ Finset.mem_inter.mpr ⟨hx2, hxB⟩
          exact Finset.disjoint_left.mp (hf_disj w₁ h1p w₂ h2p hne) hxf1 hxf2
    · exact Finset.disjoint_left.mp (hcand_mid_disj w₁ hw₁ w₂ hw₂ hne (S_out w₁) hS1_cand (S_out w₂) hS2_cand)
        (Finset.mem_inter.mpr ⟨hx1, hxM⟩) (Finset.mem_inter.mpr ⟨hx2, hxM⟩)

/-- **Claim 1 Haxell Arithmetic Margin (from S6–S7):**
From `s ≥ 1`, `k ≥ 1`, `ℓ > 0`, `m ≥ 1200 k s ℓ`, the ordinary-region load bound
`L_good ≤ 142 k ℓ` (S6), and the surviving-candidate bound `m_good ≥ m / 4` (S7), we obtain the
strict finite Haxell margin `(2 * s - 1) * L_good < m_good` (since `284 < 300`). -/
theorem haxell_margin_good_of_paper_bounds {s k m L_good m_good : ℕ} {ℓ : ℝ}
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hℓ : 0 < ℓ)
    (hm : 1200 * (k : ℝ) * (s : ℝ) * ℓ ≤ (m : ℝ))
    (hL : (L_good : ℝ) ≤ 142 * (k : ℝ) * ℓ)
    (hsurv : (m : ℝ) / 4 ≤ (m_good : ℝ)) :
    (2 * s - 1) * L_good < m_good := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hksℓ_pos : 0 < (k : ℝ) * (s : ℝ) * ℓ := mul_pos (mul_pos hk_pos hs_pos) hℓ
  have hL_nn : (0 : ℝ) ≤ (L_good : ℝ) := Nat.cast_nonneg _
  have h2s_sub : ((2 * s - 1 : ℕ) : ℝ) = 2 * (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * s)]
    push_cast
    ring
  have hreal : (((2 * s - 1) * L_good : ℕ) : ℝ) < (m_good : ℝ) := by
    rw [Nat.cast_mul, h2s_sub]
    have h1 : (2 * (s : ℝ) - 1) * (L_good : ℝ) ≤ 2 * (s : ℝ) * (L_good : ℝ) := by nlinarith
    have h2 : 2 * (s : ℝ) * (L_good : ℝ) ≤ 284 * ((k : ℝ) * (s : ℝ) * ℓ) := by
      have hmul := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ 2 * (s : ℝ) by linarith)
      have heq : 2 * (s : ℝ) * (142 * (k : ℝ) * ℓ) = 284 * ((k : ℝ) * (s : ℝ) * ℓ) := by ring
      linarith
    have hm' : 1200 * ((k : ℝ) * (s : ℝ) * ℓ) ≤ (m : ℝ) := by
      have heq : 1200 * ((k : ℝ) * (s : ℝ) * ℓ) = 1200 * (k : ℝ) * (s : ℝ) * ℓ := by ring
      linarith
    linarith
  exact_mod_cast hreal

/-- **Claim 2 Haxell Arithmetic Margin (from S8–S9):**
From `s ≥ 1`, `k ≥ 2`, `ℓ > 0`, `m ≥ 1200 k s ℓ`, the bad-region load bound
`L_bad ≤ 16 m / (1000 s) + 21 ℓ` (S8), and the surviving-candidate bound `m_bad ≥ m / 4` (S9),
we obtain the strict finite Haxell margin `(2 * s - 1) * L_bad < m_bad`. -/
theorem haxell_margin_bad_of_paper_bounds {s k m L_bad m_bad : ℕ} {ℓ : ℝ}
    (hs : 1 ≤ s) (hk : 2 ≤ k) (hℓ : 0 < ℓ)
    (hm : 1200 * (k : ℝ) * (s : ℝ) * ℓ ≤ (m : ℝ))
    (hL : (L_bad : ℝ) ≤ 16 * (m : ℝ) / (1000 * (s : ℝ)) + 21 * ℓ)
    (hsurv : (m : ℝ) / 4 ≤ (m_bad : ℝ)) :
    (2 * s - 1) * L_bad < m_bad := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsℓ_pos : 0 < (s : ℝ) * ℓ := mul_pos hs_pos hℓ
  have hL_nn : (0 : ℝ) ≤ (L_bad : ℝ) := Nat.cast_nonneg _
  have h2s_sub : ((2 * s - 1 : ℕ) : ℝ) = 2 * (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * s)]
    push_cast
    ring
  have h2400 : 2400 * ((s : ℝ) * ℓ) ≤ (m : ℝ) := by
    have hdiff : 0 ≤ 1200 * ((k : ℝ) - 2) * ((s : ℝ) * ℓ) :=
      mul_nonneg (by linarith) (le_of_lt hsℓ_pos)
    have heq : 1200 * (k : ℝ) * (s : ℝ) * ℓ - 2400 * ((s : ℝ) * ℓ) =
        1200 * ((k : ℝ) - 2) * ((s : ℝ) * ℓ) := by ring
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hreal : (((2 * s - 1) * L_bad : ℕ) : ℝ) < (m_bad : ℝ) := by
    rw [Nat.cast_mul, h2s_sub]
    have h1 : (2 * (s : ℝ) - 1) * (L_bad : ℝ) ≤ 2 * (s : ℝ) * (L_bad : ℝ) := by nlinarith
    have h2 : 2 * (s : ℝ) * (L_bad : ℝ) ≤
        2 * (s : ℝ) * (16 * (m : ℝ) / (1000 * (s : ℝ)) + 21 * ℓ) :=
      mul_le_mul_of_nonneg_left hL (by linarith)
    have h3 : 2 * (s : ℝ) * (16 * (m : ℝ) / (1000 * (s : ℝ)) + 21 * ℓ) =
        (32 / 1000 : ℝ) * (m : ℝ) + 42 * ((s : ℝ) * ℓ) := by
      field_simp [hs_ne]
      ring
    linarith
  exact_mod_cast hreal

/-- **Deterministic Stage 1/2/3 Sampling Witness for `(G, u, v)` (Lemma 5.4 output):**
Captures the deterministic Stage 1–3 partition of `H := deleteVerts G {u, v}`, candidate
multi-path absorber families, and the `S1`–`S4` and `S6`–`S9` consequences needed by deterministic
closure—including the Lemma 5.3 linkedness and survival budgets derived from `S5` and
eqs. (9)–(10) of the paper. Use `SamplingWitness.ofPaperMargins` to construct a witness directly
from the raw real-valued `S6`–`S9` bounds without pre-packaging `hHax_good_arith` or
`hHax_bad_arith`. -/
structure SamplingWitness {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) where
  m_lay : ℕ
  R_layer : Fin m_lay → Finset {x : V // x ∉ ({u, v} : Finset V)}
  iLast : Fin m_lay
  V_good : Finset {x : V // x ∉ ({u, v} : Finset V)}
  V_mid_all : Finset {x : V // x ∉ ({u, v} : Finset V)}
  V_bad_abs : Finset {x : V // x ∉ ({u, v} : Finset V)}
  V_bad_route : Finset {x : V // x ∉ ({u, v} : Finset V)}
  V_bad_mid : Finset {x : V // x ∉ ({u, v} : Finset V)}
  R_good : Finset {x : V // x ∉ ({u, v} : Finset V)}
  R_fin : Finset {x : V // x ∉ ({u, v} : Finset V)}
  Z_bad : Finset {x : V // x ∉ ({u, v} : Finset V)}
  -- Disjointness of Stage 1 and Stage 3 partitions.
  hR_disj : Pairwise (fun i j => Disjoint (R_layer i) (R_layer j))
  hdisj_good_R : Disjoint V_good (Finset.univ.biUnion R_layer)
  hdisj_bad_abs_route : Disjoint V_bad_abs V_bad_route
  hdisj_rest_mid : Disjoint (V_good ∪ Finset.univ.biUnion R_layer) V_mid_all
  hdisj_rest_bad : Disjoint (V_good ∪ Finset.univ.biUnion R_layer) (V_bad_abs ∪ V_bad_route)
  hdisj_rest_badMid : Disjoint (V_good ∪ Finset.univ.biUnion R_layer) V_bad_mid
  hdisj_mid_bad : Disjoint V_mid_all (V_bad_abs ∪ V_bad_route)
  hdisj_mid_badMid : Disjoint V_mid_all V_bad_mid
  hdisj_bad_badMid : Disjoint (V_bad_abs ∪ V_bad_route) V_bad_mid
  hR_union : R_good ∪ R_fin = Finset.univ.biUnion R_layer
  hR_part_disj : Disjoint R_good R_fin
  hZ_bad_sub : Z_bad ⊆ V_bad_route
  -- S1 & S2 parameters and properties.
  K_hered : ℝ
  T_route : ℝ
  c_exp : ℝ
  h_bad : ℕ
  r₀ : ℕ
  hK_pos : 0 < K_hered
  hT_pos : 0 < T_route
  hh_bad_ge : 4 ≤ h_bad
  hr₀_ge : 4 ≤ r₀
  hr₀_le : (r₀ : ℝ) ≤ T_route
  hh_bad_le : (h_bad : ℝ) * K_hered ≤ c_exp
  hS1 : ∀ Y : Finset {x : V // x ∉ ({u, v} : Finset V)}, Y ⊆ R_fin →
    (Y.card : ℝ) ≤ K_hered * (indepNum ((deleteVerts G {u, v}).induce (Y : Set _)) : ℝ)
  hS2_tough : IsTough ((deleteVerts G {u, v}).induce (V_bad_route : Set _)) T_route
  hS2_expand : ∀ I : Finset {x : V // x ∉ ({u, v} : Finset V)},
    IsIndepSet (deleteVerts G {u, v}) I →
    c_exp * (I.card : ℝ) ≤ ((extNeighbors (deleteVerts G {u, v}) I ∩ V_bad_route).card : ℝ)
  -- S3 & S4 reservoir properties.
  hS3_tough : ∀ i : Fin m_lay,
    IsTough ((deleteVerts G {u, v}).induce (R_layer i : Set _)) 1
  hS3_expand : ∀ i : Fin m_lay, ∀ I : Finset {x : V // x ∉ ({u, v} : Finset V)},
    IsIndepSet (deleteVerts G {u, v}) I →
    2 * I.card ≤ (extNeighbors (deleteVerts G {u, v}) I ∩ R_layer i).card
  hS4_u : 4 ≤ (extNeighbors G {u} ∩ (R_layer iLast).map ⟨Subtype.val, Subtype.val_injective⟩).card
  hS4_v : 4 ≤ (extNeighbors G {v} ∩ (R_layer iLast).map ⟨Subtype.val, Subtype.val_injective⟩).card
  hS4_V0_ge : 2 ≤ (Finset.univ \ Finset.univ.biUnion R_layer).card
  hS4_V0_le : (Finset.univ \ Finset.univ.biUnion R_layer).card ≤ 2 ^ (m_lay - 1)
  -- Ordinary-region candidate families and S6–S7 (Claim 1 of Theorem 1.1).
  s_good : ℕ
  m_good : ℕ
  L_good : ℕ
  cand_good : {x : V // x ∉ ({u, v} : Finset V)} → Finset (Finset {x : V // x ∉ ({u, v} : Finset V)})
  hcand_good_sub : ∀ w ∈ R_good, ∀ S ∈ cand_good w,
    S ⊆ (V_good ∪ Finset.univ.biUnion R_layer) ∪ V_mid_all
  hcand_good_abs : ∀ w ∈ R_good, ∀ S ∈ cand_good w, MultiPathAbsorber (deleteVerts G {u, v}) w S
  hcand_good_proj_card : ∀ w ∈ R_good, ∀ S ∈ cand_good w,
    (S ∩ (V_good ∪ Finset.univ.biUnion R_layer)).card ≤ s_good
  hcand_good_proj_disj : ∀ w ∈ R_good, ∀ S₁ ∈ cand_good w, ∀ S₂ ∈ cand_good w, S₁ ≠ S₂ →
    Disjoint (S₁ ∩ (V_good ∪ Finset.univ.biUnion R_layer))
      (S₂ ∩ (V_good ∪ Finset.univ.biUnion R_layer))
  hcand_good_mid_disj : ∀ w₁ ∈ R_good, ∀ w₂ ∈ R_good, w₁ ≠ w₂ →
    ∀ S₁ ∈ cand_good w₁, ∀ S₂ ∈ cand_good w₂,
      Disjoint (S₁ ∩ V_mid_all) (S₂ ∩ V_mid_all)
  hS6 : ∀ z ∈ V_good,
    (R_good.filter (fun w => ∃ S ∈ cand_good w, z ∈ S ∩ (V_good ∪ Finset.univ.biUnion R_layer))).card ≤ L_good
  hS7 : ∀ w ∈ R_good,
    m_good ≤ ((cand_good w).filter (fun S => S ∩ (V_good ∪ Finset.univ.biUnion R_layer) ⊆ V_good)).card
  hHax_good_arith : (2 * s_good - 1) * L_good < m_good
  -- Bad-routing-region candidate families and S8–S9 (Claim 2 of Theorem 1.1).
  s_bad : ℕ
  m_bad : ℕ
  L_bad : ℕ
  cand_bad : {x : V // x ∉ ({u, v} : Finset V)} → Finset (Finset {x : V // x ∉ ({u, v} : Finset V)})
  hcand_bad_sub : ∀ w ∈ V_bad_route \ Z_bad, ∀ S ∈ cand_bad w,
    S ⊆ (V_bad_abs ∪ V_bad_route) ∪ V_bad_mid
  hcand_bad_abs : ∀ w ∈ V_bad_route \ Z_bad, ∀ S ∈ cand_bad w,
    MultiPathAbsorber (deleteVerts G {u, v}) w S
  hcand_bad_proj_card : ∀ w ∈ V_bad_route \ Z_bad, ∀ S ∈ cand_bad w,
    (S ∩ (V_bad_abs ∪ V_bad_route)).card ≤ s_bad
  hcand_bad_proj_disj : ∀ w ∈ V_bad_route \ Z_bad, ∀ S₁ ∈ cand_bad w, ∀ S₂ ∈ cand_bad w, S₁ ≠ S₂ →
    Disjoint (S₁ ∩ (V_bad_abs ∪ V_bad_route)) (S₂ ∩ (V_bad_abs ∪ V_bad_route))
  hcand_bad_mid_disj : ∀ w₁ ∈ V_bad_route \ Z_bad, ∀ w₂ ∈ V_bad_route \ Z_bad, w₁ ≠ w₂ →
    ∀ S₁ ∈ cand_bad w₁, ∀ S₂ ∈ cand_bad w₂,
      Disjoint (S₁ ∩ V_bad_mid) (S₂ ∩ V_bad_mid)
  hS8 : ∀ z ∈ V_bad_abs,
    ((V_bad_route \ Z_bad).filter (fun w => ∃ S ∈ cand_bad w, z ∈ S ∩ (V_bad_abs ∪ V_bad_route))).card ≤ L_bad
  hS9 : ∀ w ∈ V_bad_route \ Z_bad,
    m_bad ≤ ((cand_bad w).filter (fun S => S ∩ (V_bad_abs ∪ V_bad_route) ⊆ V_bad_abs)).card
  hHax_bad_arith : (2 * s_bad - 1) * L_bad < m_bad
  -- Lemma 5.3 linkedness and survival arithmetic bounds.
  hLink : 1 ≤ R_fin.card → 2000 * (R_fin.card : ℝ) ≤ T_route
  hBudget : 1 ≤ R_fin.card →
    10 * (Z_bad.card + R_fin.card * h_bad + 2 * R_fin.card) ≤ h_bad * r₀

/-- Construct a `SamplingWitness G u v` directly from the paper's raw real-valued `S6`–`S9`
inequalities, deriving both finite Haxell arithmetic margins via
`haxell_margin_good_of_paper_bounds` and `haxell_margin_bad_of_paper_bounds`. -/
noncomputable def SamplingWitness.ofPaperMargins {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V}
    (m_lay : ℕ)
    (R_layer : Fin m_lay → Finset {x : V // x ∉ ({u, v} : Finset V)})
    (iLast : Fin m_lay)
    (V_good V_mid_all V_bad_abs V_bad_route V_bad_mid R_good R_fin Z_bad :
      Finset {x : V // x ∉ ({u, v} : Finset V)})
    (hR_disj : Pairwise (fun i j => Disjoint (R_layer i) (R_layer j)))
    (hdisj_good_R : Disjoint V_good (Finset.univ.biUnion R_layer))
    (hdisj_bad_abs_route : Disjoint V_bad_abs V_bad_route)
    (hdisj_rest_mid : Disjoint (V_good ∪ Finset.univ.biUnion R_layer) V_mid_all)
    (hdisj_rest_bad : Disjoint (V_good ∪ Finset.univ.biUnion R_layer) (V_bad_abs ∪ V_bad_route))
    (hdisj_rest_badMid : Disjoint (V_good ∪ Finset.univ.biUnion R_layer) V_bad_mid)
    (hdisj_mid_bad : Disjoint V_mid_all (V_bad_abs ∪ V_bad_route))
    (hdisj_mid_badMid : Disjoint V_mid_all V_bad_mid)
    (hdisj_bad_badMid : Disjoint (V_bad_abs ∪ V_bad_route) V_bad_mid)
    (hR_union : R_good ∪ R_fin = Finset.univ.biUnion R_layer)
    (hR_part_disj : Disjoint R_good R_fin)
    (hZ_bad_sub : Z_bad ⊆ V_bad_route)
    (K_hered T_route c_exp : ℝ) (h_bad r₀ : ℕ)
    (hK_pos : 0 < K_hered) (hT_pos : 0 < T_route)
    (hh_bad_ge : 4 ≤ h_bad) (hr₀_ge : 4 ≤ r₀)
    (hr₀_le : (r₀ : ℝ) ≤ T_route) (hh_bad_le : (h_bad : ℝ) * K_hered ≤ c_exp)
    (hS1 : ∀ Y : Finset {x : V // x ∉ ({u, v} : Finset V)}, Y ⊆ R_fin →
      (Y.card : ℝ) ≤ K_hered * (indepNum ((deleteVerts G {u, v}).induce (Y : Set _)) : ℝ))
    (hS2_tough : IsTough ((deleteVerts G {u, v}).induce (V_bad_route : Set _)) T_route)
    (hS2_expand : ∀ I : Finset {x : V // x ∉ ({u, v} : Finset V)},
      IsIndepSet (deleteVerts G {u, v}) I →
      c_exp * (I.card : ℝ) ≤ ((extNeighbors (deleteVerts G {u, v}) I ∩ V_bad_route).card : ℝ))
    (hS3_tough : ∀ i : Fin m_lay,
      IsTough ((deleteVerts G {u, v}).induce (R_layer i : Set _)) 1)
    (hS3_expand : ∀ i : Fin m_lay, ∀ I : Finset {x : V // x ∉ ({u, v} : Finset V)},
      IsIndepSet (deleteVerts G {u, v}) I →
      2 * I.card ≤ (extNeighbors (deleteVerts G {u, v}) I ∩ R_layer i).card)
    (hS4_u : 4 ≤ (extNeighbors G {u} ∩ (R_layer iLast).map ⟨Subtype.val, Subtype.val_injective⟩).card)
    (hS4_v : 4 ≤ (extNeighbors G {v} ∩ (R_layer iLast).map ⟨Subtype.val, Subtype.val_injective⟩).card)
    (hS4_V0_ge : 2 ≤ (Finset.univ \ Finset.univ.biUnion R_layer).card)
    (hS4_V0_le : (Finset.univ \ Finset.univ.biUnion R_layer).card ≤ 2 ^ (m_lay - 1))
    -- Raw S6–S7 parameters and real-valued bounds (Claim 1).
    (s_good k_good m_orig_good : ℕ) (ℓ_good : ℝ)
    (hs_good : 1 ≤ s_good) (hk_good : 1 ≤ k_good) (hℓ_good : 0 < ℓ_good)
    (hm_good_orig : 1200 * (k_good : ℝ) * (s_good : ℝ) * ℓ_good ≤ (m_orig_good : ℝ))
    (cand_good : {x : V // x ∉ ({u, v} : Finset V)} → Finset (Finset {x : V // x ∉ ({u, v} : Finset V)}))
    (hcand_good_sub : ∀ w ∈ R_good, ∀ S ∈ cand_good w,
      S ⊆ (V_good ∪ Finset.univ.biUnion R_layer) ∪ V_mid_all)
    (hcand_good_abs : ∀ w ∈ R_good, ∀ S ∈ cand_good w, MultiPathAbsorber (deleteVerts G {u, v}) w S)
    (hcand_good_proj_card : ∀ w ∈ R_good, ∀ S ∈ cand_good w,
      (S ∩ (V_good ∪ Finset.univ.biUnion R_layer)).card ≤ s_good)
    (hcand_good_proj_disj : ∀ w ∈ R_good, ∀ S₁ ∈ cand_good w, ∀ S₂ ∈ cand_good w, S₁ ≠ S₂ →
      Disjoint (S₁ ∩ (V_good ∪ Finset.univ.biUnion R_layer))
        (S₂ ∩ (V_good ∪ Finset.univ.biUnion R_layer)))
    (hcand_good_mid_disj : ∀ w₁ ∈ R_good, ∀ w₂ ∈ R_good, w₁ ≠ w₂ →
      ∀ S₁ ∈ cand_good w₁, ∀ S₂ ∈ cand_good w₂,
        Disjoint (S₁ ∩ V_mid_all) (S₂ ∩ V_mid_all))
    (hS6_paper : ∀ z ∈ V_good,
      ((R_good.filter (fun w => ∃ S ∈ cand_good w, z ∈ S ∩ (V_good ∪ Finset.univ.biUnion R_layer))).card : ℝ) ≤
        142 * (k_good : ℝ) * ℓ_good)
    (hS7_paper : ∀ w ∈ R_good,
      (m_orig_good : ℝ) / 4 ≤
        (((cand_good w).filter (fun S => S ∩ (V_good ∪ Finset.univ.biUnion R_layer) ⊆ V_good)).card : ℝ))
    -- Raw S8–S9 parameters and real-valued bounds (Claim 2).
    (s_bad k_bad m_orig_bad : ℕ) (ℓ_bad : ℝ)
    (hs_bad : 1 ≤ s_bad) (hk_bad : 2 ≤ k_bad) (hℓ_bad : 0 < ℓ_bad)
    (hm_bad_orig : 1200 * (k_bad : ℝ) * (s_bad : ℝ) * ℓ_bad ≤ (m_orig_bad : ℝ))
    (cand_bad : {x : V // x ∉ ({u, v} : Finset V)} → Finset (Finset {x : V // x ∉ ({u, v} : Finset V)}))
    (hcand_bad_sub : ∀ w ∈ V_bad_route \ Z_bad, ∀ S ∈ cand_bad w,
      S ⊆ (V_bad_abs ∪ V_bad_route) ∪ V_bad_mid)
    (hcand_bad_abs : ∀ w ∈ V_bad_route \ Z_bad, ∀ S ∈ cand_bad w,
      MultiPathAbsorber (deleteVerts G {u, v}) w S)
    (hcand_bad_proj_card : ∀ w ∈ V_bad_route \ Z_bad, ∀ S ∈ cand_bad w,
      (S ∩ (V_bad_abs ∪ V_bad_route)).card ≤ s_bad)
    (hcand_bad_proj_disj : ∀ w ∈ V_bad_route \ Z_bad, ∀ S₁ ∈ cand_bad w, ∀ S₂ ∈ cand_bad w, S₁ ≠ S₂ →
      Disjoint (S₁ ∩ (V_bad_abs ∪ V_bad_route)) (S₂ ∩ (V_bad_abs ∪ V_bad_route)))
    (hcand_bad_mid_disj : ∀ w₁ ∈ V_bad_route \ Z_bad, ∀ w₂ ∈ V_bad_route \ Z_bad, w₁ ≠ w₂ →
      ∀ S₁ ∈ cand_bad w₁, ∀ S₂ ∈ cand_bad w₂,
        Disjoint (S₁ ∩ V_bad_mid) (S₂ ∩ V_bad_mid))
    (hS8_paper : ∀ z ∈ V_bad_abs,
      (((V_bad_route \ Z_bad).filter (fun w => ∃ S ∈ cand_bad w, z ∈ S ∩ (V_bad_abs ∪ V_bad_route))).card : ℝ) ≤
        16 * (m_orig_bad : ℝ) / (1000 * (s_bad : ℝ)) + 21 * ℓ_bad)
    (hS9_paper : ∀ w ∈ V_bad_route \ Z_bad,
      (m_orig_bad : ℝ) / 4 ≤
        (((cand_bad w).filter (fun S => S ∩ (V_bad_abs ∪ V_bad_route) ⊆ V_bad_abs)).card : ℝ))
    (hLink : 1 ≤ R_fin.card → 2000 * (R_fin.card : ℝ) ≤ T_route)
    (hBudget : 1 ≤ R_fin.card →
      10 * (Z_bad.card + R_fin.card * h_bad + 2 * R_fin.card) ≤ h_bad * r₀) :
    SamplingWitness G u v :=
  { m_lay, R_layer, iLast, V_good, V_mid_all, V_bad_abs, V_bad_route, V_bad_mid,
    R_good, R_fin, Z_bad,
    hR_disj, hdisj_good_R, hdisj_bad_abs_route, hdisj_rest_mid, hdisj_rest_bad,
    hdisj_rest_badMid, hdisj_mid_bad, hdisj_mid_badMid, hdisj_bad_badMid,
    hR_union, hR_part_disj, hZ_bad_sub,
    K_hered, T_route, c_exp, h_bad, r₀,
    hK_pos, hT_pos, hh_bad_ge, hr₀_ge, hr₀_le, hh_bad_le,
    hS1, hS2_tough, hS2_expand, hS3_tough, hS3_expand,
    hS4_u, hS4_v, hS4_V0_ge, hS4_V0_le,
    s_good,
    m_good := Nat.ceil ((m_orig_good : ℝ) / 4),
    L_good := Nat.floor (142 * (k_good : ℝ) * ℓ_good),
    cand_good, hcand_good_sub, hcand_good_abs, hcand_good_proj_card,
    hcand_good_proj_disj, hcand_good_mid_disj,
    hS6 := fun z hz => Nat.le_floor (hS6_paper z hz),
    hS7 := fun w hw => Nat.ceil_le.mpr (hS7_paper w hw),
    hHax_good_arith := haxell_margin_good_of_paper_bounds hs_good hk_good hℓ_good hm_good_orig
      (Nat.floor_le (by positivity)) (Nat.le_ceil _),
    s_bad,
    m_bad := Nat.ceil ((m_orig_bad : ℝ) / 4),
    L_bad := Nat.floor (16 * (m_orig_bad : ℝ) / (1000 * (s_bad : ℝ)) + 21 * ℓ_bad),
    cand_bad, hcand_bad_sub, hcand_bad_abs, hcand_bad_proj_card,
    hcand_bad_proj_disj, hcand_bad_mid_disj,
    hS8 := fun z hz => Nat.le_floor (hS8_paper z hz),
    hS9 := fun w hw => Nat.ceil_le.mpr (hS9_paper w hw),
    hHax_bad_arith := haxell_margin_bad_of_paper_bounds hs_bad hk_bad hℓ_bad hm_bad_orig
      (Nat.floor_le (by positivity)) (Nat.le_ceil _),
    hLink, hBudget }

/-- **Theorem 1.1 Deterministic Assembly (single `u`-`v` pair):**
Given a `SamplingWitness G u v` for distinct `u ≠ v`, invokes `pack_multiPath_by_haxell` twice
(Claims 1 & 2), `exists_linked_multipath_absorbers` (Lemma 5.3), and
`hamiltonPath_of_disjoint_multiPathAbsorbers_deletePair` (Lemma 5.2) to produce
`IsHamiltonPath G u v`. -/
theorem hamiltonPath_of_sampling_witness
    (hGallai : GallaiAPathHyp.{u})
    (hMenger : MengerTwoDisjointHyp.{u})
    (hHax : HaxellBoundedRankHyp.{u})
    (hTW : ThomasWollanLinkedHyp.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (W : SamplingWitness G u v) :
    IsHamiltonPath G u v := by
  classical
  let H : SimpleGraph {x : V // x ∉ ({u, v} : Finset V)} := deleteVerts G {u, v}
  let R_all : Finset {x : V // x ∉ ({u, v} : Finset V)} := Finset.univ.biUnion W.R_layer
  have hR_union : W.R_good ∪ W.R_fin = R_all := W.hR_union
  -- Claim 1 of Theorem 1.1: Haxell packing of `R_good` into `V_good ∪ V_mid_all`.
  obtain ⟨S_good, hS_good_prop, hS_good_disj⟩ :=
    pack_multiPath_by_haxell hHax H W.R_good (W.V_good ∪ R_all) W.V_good W.V_mid_all
      W.s_good W.m_good W.L_good W.cand_good
      W.hcand_good_sub W.hcand_good_abs W.hcand_good_proj_card W.hcand_good_proj_disj
      W.hcand_good_mid_disj W.hS7 W.hS6 W.hHax_good_arith
  -- Claim 2 of Theorem 1.1: Haxell packing of `U_bad_good = V_bad_route \ Z_bad` into `V_bad_abs ∪ V_bad_mid`.
  obtain ⟨A_bad, hA_bad_prop, hA_bad_disj⟩ :=
    pack_multiPath_by_haxell hHax H (W.V_bad_route \ W.Z_bad) (W.V_bad_abs ∪ W.V_bad_route)
      W.V_bad_abs W.V_bad_mid W.s_bad W.m_bad W.L_bad W.cand_bad
      W.hcand_bad_sub W.hcand_bad_abs W.hcand_bad_proj_card W.hcand_bad_proj_disj
      W.hcand_bad_mid_disj W.hS9 W.hS8 W.hHax_bad_arith
  -- Verify Lemma 5.3 disjointness and expansion hypotheses on `(R_fin, V_bad_route, V_bad_abs ∪ V_bad_mid)`.
  have hRfin_sub_rest : W.R_fin ⊆ W.V_good ∪ R_all := fun x hx =>
    Finset.mem_union_right _ (hR_union ▸ Finset.mem_union_right _ hx)
  have hdisj_Rfin_route : Disjoint W.R_fin W.V_bad_route :=
    W.hdisj_rest_bad.mono hRfin_sub_rest Finset.subset_union_right
  have hdisj_Rfin_abs : Disjoint W.R_fin (W.V_bad_abs ∪ W.V_bad_mid) := by
    rw [Finset.disjoint_union_right]
    exact ⟨W.hdisj_rest_bad.mono hRfin_sub_rest Finset.subset_union_left,
      W.hdisj_rest_badMid.mono_left hRfin_sub_rest⟩
  have hdisj_route_abs : Disjoint W.V_bad_route (W.V_bad_abs ∪ W.V_bad_mid) := by
    rw [Finset.disjoint_union_right]
    exact ⟨W.hdisj_bad_abs_route.symm,
      W.hdisj_bad_badMid.mono_left Finset.subset_union_right⟩
  have hRfin_expand : ∀ U : Finset {x : V // x ∉ ({u, v} : Finset V)}, U ⊆ W.R_fin →
      W.h_bad * U.card ≤ (extNeighbors H U ∩ W.V_bad_route).card := by
    intro U hU
    have hS1U := W.hS1 U hU
    obtain ⟨I', hI'ind, hI'card⟩ := exists_max_indepSet (H.induce (U : Set _))
    let I : Finset {x : V // x ∉ ({u, v} : Finset V)} := I'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hIsubU : I ⊆ U := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
      exact a.2
    have hIcard : I.card = indepNum (H.induce (U : Set _)) := by
      rw [Finset.card_map, hI'card]
    have hIind : IsIndepSet H I := by
      rw [isIndepSet_iff] at hI'ind ⊢
      intro x hx y hy
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
      exact hI'ind a ha b hb
    have hS2I := W.hS2_expand I hIind
    have hI_nonneg : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
    have hh_nonneg : (0 : ℝ) ≤ (W.h_bad : ℝ) := Nat.cast_nonneg _
    have hRbound : (W.h_bad : ℝ) * (U.card : ℝ) ≤ ((extNeighbors H I ∩ W.V_bad_route).card : ℝ) := by
      calc (W.h_bad : ℝ) * (U.card : ℝ)
          ≤ (W.h_bad : ℝ) * (W.K_hered * (I.card : ℝ)) := by
            rw [hIcard]; exact mul_le_mul_of_nonneg_left hS1U hh_nonneg
        _ = ((W.h_bad : ℝ) * W.K_hered) * (I.card : ℝ) := by ring
        _ ≤ W.c_exp * (I.card : ℝ) := mul_le_mul_of_nonneg_right W.hh_bad_le hI_nonneg
        _ ≤ ((extNeighbors H I ∩ W.V_bad_route).card : ℝ) := hS2I
    have hNbound : W.h_bad * U.card ≤ (extNeighbors H I ∩ W.V_bad_route).card := by exact_mod_cast hRbound
    have hNsub : extNeighbors H I ∩ W.V_bad_route ⊆ extNeighbors H U ∩ W.V_bad_route := by
      intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyN, hyR⟩
      rcases (mem_extNeighbors.mp hyN).2 with ⟨x, hxI, hadj⟩
      have hyNotU : y ∉ U := fun hyU => Finset.disjoint_left.mp hdisj_Rfin_route (hU hyU) hyR
      exact Finset.mem_inter.mpr ⟨mem_extNeighbors.mpr ⟨hyNotU, x, hIsubU hxI, hadj⟩, hyR⟩
    exact le_trans hNbound (Finset.card_le_card hNsub)
  -- Lemma 5.3: Decoupled linked routing for `R_fin`.
  obtain ⟨S_fin, hS_fin_prop, hS_fin_disj⟩ :=
    exists_linked_multipath_absorbers hTW H W.R_fin W.V_bad_route (W.V_bad_abs ∪ W.V_bad_mid)
      W.Z_bad W.T_route W.h_bad W.r₀
      hdisj_Rfin_route hdisj_Rfin_abs hdisj_route_abs W.hZ_bad_sub
      W.hT_pos W.hh_bad_ge W.hr₀_ge W.hr₀_le
      A_bad
      (fun v hv => (hA_bad_prop v hv).2.1)
      (fun v hv => (hA_bad_prop v hv).2.2)
      hA_bad_disj
      W.hS2_tough hRfin_expand W.hLink W.hBudget
  -- Merge ordinary and bad-routing absorbers across `R_all = R_good ⊔ R_fin`.
  let S_H : {x : V // x ∉ ({u, v} : Finset V)} → Finset {x : V // x ∉ ({u, v} : Finset V)} :=
    fun w => if w ∈ W.R_good then S_good w else S_fin w
  have hord_disj_bad : Disjoint (W.V_good ∪ W.V_mid_all) (W.V_bad_route ∪ (W.V_bad_abs ∪ W.V_bad_mid)) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right,
      Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨W.hdisj_rest_bad.mono Finset.subset_union_left Finset.subset_union_right,
        W.hdisj_rest_bad.mono Finset.subset_union_left Finset.subset_union_left,
        W.hdisj_rest_badMid.mono_left Finset.subset_union_left⟩,
      ⟨W.hdisj_mid_bad.mono_right Finset.subset_union_right,
        W.hdisj_mid_bad.mono_right Finset.subset_union_left,
        W.hdisj_mid_badMid⟩⟩
  have hord_disj_R : Disjoint (W.V_good ∪ W.V_mid_all) R_all := by
    rw [Finset.disjoint_union_left]
    exact ⟨W.hdisj_good_R, (W.hdisj_rest_mid.mono_left Finset.subset_union_right).symm⟩
  have hbad_disj_R : Disjoint (W.V_bad_route ∪ (W.V_bad_abs ∪ W.V_bad_mid)) R_all := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨(W.hdisj_rest_bad.mono Finset.subset_union_right Finset.subset_union_right).symm,
      (W.hdisj_rest_bad.mono Finset.subset_union_right Finset.subset_union_left).symm,
      (W.hdisj_rest_badMid.mono_left Finset.subset_union_right).symm⟩
  have hS_H_sub : ∀ w ∈ R_all, S_H w ⊆ Finset.univ \ R_all := by
    intro w hw x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hwg : w ∈ W.R_good
    · dsimp only [S_H] at hx
      rw [if_pos hwg] at hx
      exact Finset.disjoint_left.mp hord_disj_R ((hS_good_prop w hwg).2.1 hx)
    · have hwf : w ∈ W.R_fin := (Finset.mem_union.mp (hR_union.symm ▸ hw)).resolve_left hwg
      dsimp only [S_H] at hx
      rw [if_neg hwg] at hx
      exact Finset.disjoint_left.mp hbad_disj_R ((hS_fin_prop w hwf).1 hx)
  have hS_H_disj : ∀ w₁ ∈ R_all, ∀ w₂ ∈ R_all, w₁ ≠ w₂ → Disjoint (S_H w₁) (S_H w₂) := by
    intro w₁ hw₁ w₂ hw₂ hne
    by_cases h1 : w₁ ∈ W.R_good <;> by_cases h2 : w₂ ∈ W.R_good
    · dsimp only [S_H]; rw [if_pos h1, if_pos h2]
      exact hS_good_disj w₁ h1 w₂ h2 hne
    · have h2f : w₂ ∈ W.R_fin := (Finset.mem_union.mp (hR_union.symm ▸ hw₂)).resolve_left h2
      dsimp only [S_H]; rw [if_pos h1, if_neg h2]
      exact hord_disj_bad.mono (hS_good_prop w₁ h1).2.1 (hS_fin_prop w₂ h2f).1
    · have h1f : w₁ ∈ W.R_fin := (Finset.mem_union.mp (hR_union.symm ▸ hw₁)).resolve_left h1
      dsimp only [S_H]; rw [if_neg h1, if_pos h2]
      exact (hord_disj_bad.mono (hS_good_prop w₂ h2).2.1 (hS_fin_prop w₁ h1f).1).symm
    · have h1f : w₁ ∈ W.R_fin := (Finset.mem_union.mp (hR_union.symm ▸ hw₁)).resolve_left h1
      have h2f : w₂ ∈ W.R_fin := (Finset.mem_union.mp (hR_union.symm ▸ hw₂)).resolve_left h2
      dsimp only [S_H]; rw [if_neg h1, if_neg h2]
      exact hS_fin_disj w₁ h1f w₂ h2f hne
  have hS_H_abs : ∀ w ∈ R_all, MultiPathAbsorber H w (S_H w) := by
    intro w hw
    by_cases hwg : w ∈ W.R_good
    · dsimp only [S_H]; rw [if_pos hwg]; exact (hS_good_prop w hwg).2.2
    · have hwf : w ∈ W.R_fin := (Finset.mem_union.mp (hR_union.symm ▸ hw)).resolve_left hwg
      dsimp only [S_H]; rw [if_neg hwg]; exact (hS_fin_prop w hwf).2
  -- Lift `S_H` from `H = deleteVerts G {u, v}` to `G` and apply Lemma 5.2.
  let emb : H ↪g G := Embedding.induce _
  let S_G : V → Finset V := fun x =>
    if hx : x ∉ ({u, v} : Finset V) then (S_H ⟨x, hx⟩).map emb.toEmbedding else ∅
  have hS_G_eq : ∀ w : {x : V // x ∉ ({u, v} : Finset V)}, S_G w.1 = (S_H w).map emb.toEmbedding :=
    fun w => dif_pos w.2
  refine hamiltonPath_of_disjoint_multiPathAbsorbers_deletePair hGallai hMenger G huv
    W.R_layer W.iLast W.hR_disj W.hS4_V0_ge W.hS4_V0_le
    W.hS3_tough W.hS3_expand W.hS4_u W.hS4_v S_G ?_ ?_ ?_
  · intro w hw
    rw [hS_G_eq w]
    exact Finset.map_subset_map.mpr (hS_H_sub w hw)
  · intro w₁ hw₁ w₂ hw₂ hne
    rw [hS_G_eq w₁, hS_G_eq w₂]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨b, hb, hba⟩
    exact Finset.disjoint_left.mp (hS_H_disj w₁ hw₁ w₂ hw₂ hne) ha (emb.injective hba ▸ hb)
  · intro w hw
    rw [hS_G_eq w]
    exact (hS_H_abs w hw).map_embedding emb

/-- **Theorem 1.1 Deterministic Assembly (full `IsHamiltonConnected G` with complete-`G` and
complete-`H` branches):**
Given `|V| ≥ 3`, `IsTough G (1 + t)` with `1/2 ≤ t`, and an oracle furnishing a
`SamplingWitness G u v` whenever `u ≠ v`, `H := deleteVerts G {u, v}` is noncomplete and
`t`-tough, and both `u, v` have at least `2 * t + 1` neighbors in `H`, `G` is Hamilton-connected. -/
theorem hamiltonConnected_of_tough_and_sampling_oracle
    (hGallai : GallaiAPathHyp.{u})
    (hMenger : MengerTwoDisjointHyp.{u})
    (hHax : HaxellBoundedRankHyp.{u})
    (hTW : ThomasWollanLinkedHyp.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : ℝ}
    (hcard : 3 ≤ Fintype.card V)
    (hTough : IsTough G (1 + t))
    (hthalf : (1 / 2 : ℝ) ≤ t)
    (hOracle : ∀ (u v : V), u ≠ v →
      deleteVerts G {u, v} ≠ ⊤ →
      IsTough (deleteVerts G {u, v}) t →
      2 * t + 1 ≤ ((extNeighbors G {u} \ {v}).card : ℝ) →
      2 * t + 1 ≤ ((extNeighbors G {v} \ {u}).card : ℝ) →
      Nonempty (SamplingWitness G u v)) :
    IsHamiltonConnected G := by
  classical
  by_cases hGtop : G = ⊤
  · exact complete_hamiltonConnected hGtop hcard
  · refine ⟨by rw [Nat.card_eq_fintype_card]; exact hcard, fun u v huv => ?_⟩
    have hTough' : IsTough G (t + 1) := by simpa [add_comm] using hTough
    by_cases hHtop : deleteVerts G {u, v} = ⊤
    · exact hTough'.hamiltonPath_of_deletePair_complete hGtop hthalf huv hHtop
    · have hHtough : IsTough (deleteVerts G {u, v}) t := hTough'.of_deletePair u v
      have hdeg_del : ∀ a b : V, 2 * t + 1 ≤ ((extNeighbors G {a} \ {b}).card : ℝ) := by
        intro a b
        have hd : 2 * (t + 1) ≤ (G.degree a : ℝ) := hTough'.min_degree_ge hGtop a
        have hNcard : (extNeighbors G {a}).card = G.degree a := by
          rw [extNeighbors_singleton G a, card_neighborFinset_eq_degree]
        have hsub : (extNeighbors G {a}).card ≤ (extNeighbors G {a} \ {b}).card + 1 := by
          have h1 : extNeighbors G {a} ⊆ (extNeighbors G {a} \ {b}) ∪ {b} := by
            intro x hx
            by_cases hxb : x = b
            · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hxb)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, by simp [hxb]⟩)
          calc (extNeighbors G {a}).card
              ≤ ((extNeighbors G {a} \ {b}) ∪ {b}).card := Finset.card_le_card h1
            _ ≤ (extNeighbors G {a} \ {b}).card + ({b} : Finset V).card := Finset.card_union_le _ _
            _ = (extNeighbors G {a} \ {b}).card + 1 := by simp
        have hsubR : (G.degree a : ℝ) ≤ ((extNeighbors G {a} \ {b}).card : ℝ) + 1 := by
          rw [← hNcard]
          exact_mod_cast hsub
        linarith
      obtain ⟨W⟩ := hOracle u v huv hHtop hHtough (hdeg_del u v) (hdeg_del v u)
      exact hamiltonPath_of_sampling_witness hGallai hMenger hHax hTW G huv W

/-- Convenience wrapper for `hamiltonConnected_of_tough_and_sampling_oracle` taking an oracle
depending only on `u ≠ v` and noncompleteness of `deleteVerts G {u, v}`. -/
theorem hamiltonConnected_of_sampling_witness
    (hGallai : GallaiAPathHyp.{u})
    (hMenger : MengerTwoDisjointHyp.{u})
    (hHax : HaxellBoundedRankHyp.{u})
    (hTW : ThomasWollanLinkedHyp.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : ℝ}
    (hcard : 3 ≤ Fintype.card V)
    (hTough : IsTough G (1 + t))
    (hthalf : (1 / 2 : ℝ) ≤ t)
    (hOracle : ∀ (u v : V), u ≠ v → deleteVerts G {u, v} ≠ ⊤ →
      Nonempty (SamplingWitness G u v)) :
    IsHamiltonConnected G :=
  hamiltonConnected_of_tough_and_sampling_oracle hGallai hMenger hHax hTW hcard hTough hthalf
    (fun u v huv hH _ _ _ => hOracle u v huv hH)

/-- The Theorem 1.1 toughness threshold `1 + n^{2/9} (ln n)^{18}`. -/
noncomputable def twoNinthsThreshold (n : ℕ) : ℝ :=
  1 + (n : ℝ) ^ ((2 : ℝ) / 9) * (Real.log (n : ℝ)) ^ 18

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have h56 : Real.log (5 / 6 : ℝ) ≤ 5 / 6 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have h65 : Real.log (6 / 5 : ℝ) = -Real.log (5 / 6 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have hlog65 : (1 / 6 : ℝ) ≤ Real.log (6 / 5 : ℝ) := by linarith
  have hpow : ((6 / 5 : ℝ) ^ 6) < 3 := by norm_num
  have hlt := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow] at hlt
  push_cast at hlt
  linarith

/-- Monotonicity of `twoNinthsThreshold n = 1 + n^{2/9} (ln n)^{18}` on `ℕ`. -/
lemma twoNinthsThreshold_mono : Monotone twoNinthsThreshold := by
  intro a b hab
  unfold twoNinthsThreshold
  by_cases ha : a ≤ 1
  · have hloga : Real.log (a : ℝ) = 0 := by
      have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl <;> simp
    have hb_rpow : (0 : ℝ) ≤ (b : ℝ) ^ ((2 : ℝ) / 9) := Real.rpow_nonneg (Nat.cast_nonneg b) _
    have hb_pow : (0 : ℝ) ≤ (Real.log (b : ℝ)) ^ 18 := by positivity
    rw [hloga, zero_pow (by norm_num : 18 ≠ 0), mul_zero]
    linarith [mul_nonneg hb_rpow hb_pow]
  · have ha2 : 2 ≤ a := by omega
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
    have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hlog_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg ha1
    have hlog_le : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log ha_pos habR
    have hpow_le : (Real.log (a : ℝ)) ^ 18 ≤ (Real.log (b : ℝ)) ^ 18 :=
      pow_le_pow_left₀ hlog_nn hlog_le 18
    have hrpow_nn : 0 ≤ (a : ℝ) ^ ((2 : ℝ) / 9) := Real.rpow_nonneg (Nat.cast_nonneg a) _
    have hrpow_le : (a : ℝ) ^ ((2 : ℝ) / 9) ≤ (b : ℝ) ^ ((2 : ℝ) / 9) :=
      Real.rpow_le_rpow (Nat.cast_nonneg a) habR (by norm_num)
    have hmul : (a : ℝ) ^ ((2 : ℝ) / 9) * (Real.log (a : ℝ)) ^ 18 ≤
        (b : ℝ) ^ ((2 : ℝ) / 9) * (Real.log (b : ℝ)) ^ 18 :=
      mul_le_mul hrpow_le hpow_le (pow_nonneg hlog_nn 18) (le_trans hrpow_nn hrpow_le)
    linarith

/-- For every `n ≥ 3`, `twoNinthsThreshold n ≥ 3/2` (in fact `≥ 2`). -/
lemma twoNinthsThreshold_ge_three_halves {n : ℕ} (hn : 3 ≤ n) :
    (3 / 2 : ℝ) ≤ twoNinthsThreshold n := by
  unfold twoNinthsThreshold
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : (1 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hnR)
  have hpow : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 18 := one_le_pow₀ (le_of_lt hlog)
  have hrpow : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 9) := Real.one_le_rpow (by linarith) (by norm_num)
  nlinarith

/-- **Theorem 1.1 pinned at `1 + n^{2/9} (ln n)^{18}`:**
For any `n_main ≥ 3`, every graph `G` on `n ≥ n_main` vertices with toughness at least
`1 + n^{2/9} (ln n)^{18}` is Hamilton-connected, given a `SamplingWitness` oracle for every
noncomplete pair deletion `deleteVerts G {u, v}`. -/
theorem theorem_1_1_of_sampling_oracle
    (hGallai : GallaiAPathHyp.{u})
    (hMenger : MengerTwoDisjointHyp.{u})
    (hHax : HaxellBoundedRankHyp.{u})
    (hTW : ThomasWollanLinkedHyp.{u})
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n_main : ℕ}
    (hn_main : 3 ≤ n_main)
    (hcard : n_main ≤ Fintype.card V)
    (hTough : IsTough G (twoNinthsThreshold (Fintype.card V)))
    (hOracle : ∀ (u v : V), u ≠ v →
      deleteVerts G {u, v} ≠ ⊤ →
      IsTough (deleteVerts G {u, v}) (twoNinthsThreshold (Fintype.card V) - 1) →
      2 * (twoNinthsThreshold (Fintype.card V) - 1) + 1 ≤ ((extNeighbors G {u} \ {v}).card : ℝ) →
      2 * (twoNinthsThreshold (Fintype.card V) - 1) + 1 ≤ ((extNeighbors G {v} \ {u}).card : ℝ) →
      Nonempty (SamplingWitness G u v)) :
    IsHamiltonConnected G := by
  have hcard3 : 3 ≤ Fintype.card V := le_trans hn_main hcard
  have ht_half : (1 / 2 : ℝ) ≤ twoNinthsThreshold (Fintype.card V) - 1 := by
    have h32 := twoNinthsThreshold_ge_three_halves hcard3
    linarith
  have hTough' : IsTough G (1 + (twoNinthsThreshold (Fintype.card V) - 1)) := by
    simpa [add_sub_cancel] using hTough
  exact hamiltonConnected_of_tough_and_sampling_oracle hGallai hMenger hHax hTW
    hcard3 hTough' ht_half hOracle

end TheoremOneAssembly

/-! ## 7. Corollary 1.2: Varying-`j` Deletion Corollary -/

section DeletionCorollary

/-- Deleting any vertex set from a complete graph leaves a complete graph. -/
lemma deleteVerts_top {V : Type*} (S : Finset V) :
    deleteVerts (⊤ : SimpleGraph V) S = ⊤ := by
  ext x y
  simp [Subtype.ext_iff]

/-- **Corollary 1.2 (Varying-`j` Deletion Corollary):**
Given any monotone threshold `τ₀ : ℕ → ℝ` and base order `N₀ : ℕ` such that every graph on
`m ≥ N₀` vertices with `IsTough H (τ₀ m)` is Hamilton-connected, every `n`-vertex graph `G` with
`n ≥ j + 3` and `IsTough G (τ₀ n + j / 2)` is `j`-Hamilton-connected provided either `N₀ + j ≤ n`
or `(N₀ : ℝ) ≤ 2 * τ₀ n + 2` (which holds automatically for large `n` and arbitrary varying `j`
whenever `G` is noncomplete, since noncompleteness forces `2 * τ₀ n + 2 + j ≤ n`). -/
theorem jHamiltonConnected_of_tough_threshold
    {V : Type u} [Fintype V] {G : SimpleGraph V}
    {τ₀ : ℕ → ℝ} {N₀ j : ℕ}
    (hmono : Monotone τ₀)
    (hThresh : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      N₀ ≤ Fintype.card W → IsTough H (τ₀ (Fintype.card W)) → IsHamiltonConnected H)
    (hj3 : j + 3 ≤ Fintype.card V)
    (hOrder : N₀ + j ≤ Fintype.card V ∨ (N₀ : ℝ) ≤ 2 * τ₀ (Fintype.card V) + 2)
    (hTough : IsTough G (τ₀ (Fintype.card V) + (j : ℝ) / 2)) :
    IsJHamiltonConnected G j := by
  classical
  refine ⟨by rw [Nat.card_eq_fintype_card]; exact hj3, fun S hSj => ?_⟩
  have hcard_del : Fintype.card {v : V // v ∉ S} = Fintype.card V - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  by_cases htop : G = ⊤
  · subst htop
    exact complete_hamiltonConnected (deleteVerts_top S) (by rw [hcard_del]; omega)
  · have hm_le_n : Fintype.card {v : V // v ∉ S} ≤ Fintype.card V := by
      rw [hcard_del]; omega
    have hN₀_le : N₀ ≤ Fintype.card {v : V // v ∉ S} := by
      rw [hcard_del]
      rcases hOrder with h1 | h2
      · omega
      · have hnon := hTough.noncomplete_card_ge htop
        have hsumR : ((N₀ + j : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
          push_cast
          linarith
        have hsumN : N₀ + j ≤ Fintype.card V := by exact_mod_cast hsumR
        omega
    have hTough_del : IsTough (deleteVerts G S) (τ₀ (Fintype.card {v : V // v ∉ S})) := by
      have h1 : IsTough (deleteVerts G S) (τ₀ (Fintype.card V)) := by
        refine (hTough.of_deleteVerts_le hSj).mono ?_
        linarith
      exact h1.mono (hmono hm_le_n)
    exact hThresh (deleteVerts G S) hN₀_le hTough_del

/-- **Corollary 1.2 pinned at `1 + n^{2/9} (ln n)^{18}`:**
Given Theorem 1.1 at threshold `twoNinthsThreshold` for all graphs on `≥ n_main` vertices and any
`n₀ ≥ 3` satisfying `n_main ≤ 2 * twoNinthsThreshold n₀ + 2`, every graph `G` on `n ≥ max(n₀, j + 3)`
vertices with toughness at least `1 + n^{2/9} (ln n)^{18} + j / 2` is `j`-Hamilton-connected.
(`_hn_main` and `_hn₀` are kept for paper convention parity.) -/
theorem corollary_1_2_of_theorem_1_1
    {n_main n₀ : ℕ}
    (_hn_main : 3 ≤ n_main)
    (hThm11 : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      n_main ≤ Fintype.card W → IsTough H (twoNinthsThreshold (Fintype.card W)) →
      IsHamiltonConnected H)
    (_hn₀ : 3 ≤ n₀)
    (hn₀_thresh : (n_main : ℝ) ≤ 2 * twoNinthsThreshold n₀ + 2)
    {V : Type u} [Fintype V] {G : SimpleGraph V} {j : ℕ}
    (hcard : n₀ ≤ Fintype.card V)
    (hj3 : j + 3 ≤ Fintype.card V)
    (hTough : IsTough G (twoNinthsThreshold (Fintype.card V) + (j : ℝ) / 2)) :
    IsJHamiltonConnected G j := by
  have hmono_val : twoNinthsThreshold n₀ ≤ twoNinthsThreshold (Fintype.card V) :=
    twoNinthsThreshold_mono hcard
  have hOrder : (n_main : ℝ) ≤ 2 * twoNinthsThreshold (Fintype.card V) + 2 := by
    linarith
  exact jHamiltonConnected_of_tough_threshold twoNinthsThreshold_mono hThm11 hj3
    (Or.inr hOrder) hTough

end DeletionCorollary

end SubSqrtToughness
