import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import SubSqrtToughness.ClosureAndAssembly
import SubSqrtToughness.Defs
import SubSqrtToughness.FixedPoint

/-!
# Table 1 Parameter Schedule and Asymptotic Validity

Formalizes Table 1 of the paper (`sec_assembly_remarks.tex`) and proves all finite and asymptotic
parameter inequalities needed by the three-stage sampling lemma (Lemma 5.4 Claim 1), middle
pre-absorption, hierarchical hybrid passes (Lemma 4.3 -> Proposition 4.4), linked routing,
Theorem 1.1 eqs. (9)-(10), and Corollary 1.2.

Every polylogarithmic exponent `(e, a, b)` in Table 1 (`t^e * ℓ^a * λ^b` with `t^{9/2} = n * ℓ^{81}`)
is machine-checked via a modular two-sided asymptotic algebra over `Filter.atTop`.
-/

namespace SubSqrtToughness

open Filter

/-! ## 1. Table 1 Parameter Definitions -/

section ParameterDefs

/-- Primary logarithmic scale `ℓ := ln n`. -/
noncomputable def psEll (n : ℕ) : ℝ := Real.log (n : ℝ)

/-- Iterated logarithmic scale `λ := ln ln n = ln ℓ`. -/
noncomputable def psLam (n : ℕ) : ℝ := Real.log (psEll n)

/-- Toughness scale `t := n^{2/9} (ln n)^{18}` (Table 1). -/
noncomputable def psT (n : ℕ) : ℝ := (n : ℝ) ^ ((2 : ℝ) / 9) * (psEll n) ^ 18

/-- Number of hierarchical hybrid tiers `k := ⌈log₂ ℓ⌉` (Table 1). -/
noncomputable def psK (n : ℕ) : ℕ := Nat.ceil (Real.logb 2 (psEll n))

/-- Stage 1 part sampling rate `p₀ := 1 / (k + 3)` (Table 1). -/
noncomputable def psP0 (n : ℕ) : ℝ := 1 / ((psK n : ℝ) + 3)

/-- Stage 1 toughness factor `a₁ := η₁ p₀²` (Table 1). -/
noncomputable def psA1 (η₁ : ℝ) (n : ℕ) : ℝ := η₁ * (psP0 n) ^ 2

/-- Number of reservoir layers `m_lay := ⌈log₂ n⌉ + 1` (Table 1). -/
noncomputable def psMlay (n : ℕ) : ℕ := Nat.ceil (Real.logb 2 (n : ℝ)) + 1

/-- Single reservoir layer sampling rate `p := √(ℓ λ / t)` (Table 1). -/
noncomputable def psPsmall (n : ℕ) : ℝ := Real.sqrt (psEll n * psLam n / psT n)

/-- Total reservoir sampling rate `ρ := m_lay * p` (Table 1). -/
noncomputable def psRho (n : ℕ) : ℝ := (psMlay n : ℝ) * psPsmall n

/-- Conditional reservoir rate inside `V_rest`: `q_R := ρ / p₀` (Table 1). -/
noncomputable def psQr (n : ℕ) : ℝ := psRho n / psP0 n

/-- Bootstrap cascade round parameter `r := ⌈2 log₂ n⌉` (Table 1). -/
noncomputable def psR (n : ℕ) : ℕ := Nat.ceil (2 * Real.logb 2 (n : ℝ))

/-- Candidate absorber multiplicity `m := ⌈1200 k s_{**} ℓ⌉` (Table 1). -/
noncomputable def psM (n : ℕ) : ℕ := Nat.ceil (1200 * (psK n : ℝ) * (sDoubleStar n : ℝ) * psEll n)

/-- Stage 2 / Stage 3 routing-slice conditional rate `q_s := 1 / (1000 r s_{**}²)` (Table 1). -/
noncomputable def psQs (n : ℕ) : ℝ := 1 / (1000 * (psR n : ℝ) * (sDoubleStar n : ℝ) ^ 2)

/-- Unconditional routing-slice rate `P := p₀ q_s` (Table 1). -/
noncomputable def psP (n : ℕ) : ℝ := psP0 n * psQs n

/-- Routing-slice toughness parameter `T := η₁ P² t` (Table 1). -/
noncomputable def psTroute (η₁ : ℝ) (n : ℕ) : ℝ := η₁ * (psP n) ^ 2 * psT n

/-- Tier-0 local absorber budget `g := m s_*'` (Table 1). -/
noncomputable def psG (n : ℕ) : ℕ := psM n * sStarPrime n

/-- Hybrid-pass robustness budget `f_hyb := m s_rest(D_aux) + s_hyb(D_aux)` (Table 1). -/
noncomputable def psFhyb (n : ℕ) : ℕ := psM n * srest (Daux n) + shyb (Daux n)

/-- Tier-0 simple absorber support budget `f₀ := m s_{**}` (Table 1). -/
noncomputable def psF0 (n : ℕ) : ℕ := psM n * sDoubleStar n

/-- Tier-0 cascade deletion budget `F := f₀ + s_{**} + 1` (Table 1). -/
noncomputable def psF (n : ℕ) : ℕ := psF0 n + sDoubleStar n + 1

/-- Tier-0 load cap on `V_rest`: `L_max := ⌈5 ℓ / q_R⌉` (Table 1). -/
noncomputable def psLmax (n : ℕ) : ℕ := Nat.ceil (5 * psEll n / psQr n)

/-- Tier-0 load cap on `V_bad` and middle hosts: `L_max^bad := 4 m s_{**}` (Table 1). -/
noncomputable def psLmaxBad (n : ℕ) : ℕ := 4 * psM n * sDoubleStar n

/-- Tier-0 residual envelope coefficient `M₀ := 4000 g (f₀ + 1) F / (η₁² p₀³)` (Table 1). -/
noncomputable def psM0 (η₁ : ℝ) (n : ℕ) : ℝ :=
  4000 * (psG n : ℝ) * ((psF0 n + 1 : ℕ) : ℝ) * (psF n : ℝ) / (η₁ ^ 2 * (psP0 n) ^ 3)

/-- Hereditary independence constant `K := 6 r g` (Table 1). -/
noncomputable def psKhered (n : ℕ) : ℝ := 6 * (psR n : ℝ) * (psG n : ℝ)

/-- Hybrid-pass prefactor `A := r K / P` (Table 1). -/
noncomputable def psA (n : ℕ) : ℝ := (psR n : ℝ) * psKhered n / psP n

/-- Hybrid-pass coefficient `C₁ := 16 A m s_rest(D_aux)` (Table 1). -/
noncomputable def psC1 (n : ℕ) : ℝ := 16 * psA n * (psM n : ℝ) * (srest (Daux n) : ℝ)

/-- Hybrid-pass coefficient `C₂ := 19200 A f_hyb ℓ / (η₁ P)` (Table 1). -/
noncomputable def psC2 (η₁ : ℝ) (n : ℕ) : ℝ :=
  19200 * psA n * (psFhyb n : ℝ) * psEll n / (η₁ * psP n)

/-- Hybrid-pass coefficient `C₃ := 17 A q_s M₀` (Table 1). -/
noncomputable def psC3 (η₁ : ℝ) (n : ℕ) : ℝ := 17 * psA n * psQs n * psM0 η₁ n

/-- Fixed-point contraction constant `M_* := max M₀ (20 C₁ C₂ + 4 C₃)` (Table 1). -/
noncomputable def psMstar (η₁ : ℝ) (n : ℕ) : ℝ :=
  fpMstar (psM0 η₁ n) (psC1 n) (psC2 η₁ n) (psC3 η₁ n)

/-- Linked-routing expansion parameter `h_bad := ⌊P t / (2 K)⌋` (Table 1). -/
noncomputable def psHbad (_η₁ : ℝ) (n : ℕ) : ℕ := Nat.floor (psP n * psT n / (2 * psKhered n))

/-- Linked-routing toughness floor `r₀ := ⌊T⌋` (Table 1). -/
noncomputable def psR0 (η₁ : ℝ) (n : ℕ) : ℕ := Nat.floor (psTroute η₁ n)

lemma twoNinthsThreshold_eq_one_add_psT (n : ℕ) :
    twoNinthsThreshold n = 1 + psT n := rfl

lemma psT_rpow_nine_halves {n : ℕ} (hn : 5 ≤ n) :
    (psT n) ^ ((9 : ℝ) / 2) = (n : ℝ) * (psEll n) ^ 81 := by
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hEll_nn : 0 ≤ psEll n := Real.log_nonneg hn1
  unfold psT
  rw [Real.mul_rpow (Real.rpow_nonneg hn_nn _) (pow_nonneg hEll_nn 18)]
  rw [← Real.rpow_mul hn_nn]
  rw [← Real.rpow_natCast (psEll n) 18, ← Real.rpow_mul hEll_nn]
  have h1 : ((2 : ℝ) / 9) * ((9 : ℝ) / 2) = 1 := by norm_num
  have h2 : ((18 : ℕ) : ℝ) * ((9 : ℝ) / 2) = (81 : ℕ) := by norm_num
  rw [h1, h2, Real.rpow_one, Real.rpow_natCast]

end ParameterDefs

/-! ## 2. Asymptotic Polylogarithmic Algebra (`IsPolyTheta`) -/

section AsymptoticEngine

private lemma one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma log_le_logb_two {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ Real.logb 2 x := by
  rw [Real.logb]
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog2_pos : 0 < Real.log 2 := by linarith [one_half_le_log_two]
  rw [le_div_iff₀ hlog2_pos]
  nlinarith [log_two_le_one]

private lemma logb_two_le_two_mul_log {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ 2 * Real.log x := by
  rw [Real.logb]
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog2_pos : 0 < Real.log 2 := by linarith [one_half_le_log_two]
  rw [div_le_iff₀ hlog2_pos]
  nlinarith [one_half_le_log_two]

private lemma tendsto_psEll_atTop : Tendsto psEll atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_psLam_atTop : Tendsto psLam atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_psEll_atTop

private lemma eventually_ell_gt_one : ∀ᶠ n : ℕ in atTop, 1 < psEll n :=
  tendsto_psEll_atTop.eventually (eventually_gt_atTop 1)

private lemma eventually_lam_gt_one : ∀ᶠ n : ℕ in atTop, 1 < psLam n :=
  tendsto_psLam_atTop.eventually (eventually_gt_atTop 1)

private lemma eventually_psT_pos : ∀ᶠ n : ℕ in atTop, 0 < psT n := by
  filter_upwards [eventually_ge_atTop 5, eventually_ell_gt_one] with n hn hEll
  unfold psT
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  positivity

/-- Core real-variable polylog bound: for any `a, C : ℝ` and `c > 0`, eventually
`C * (ln x)^a ≤ x^c`. -/
private lemma eventually_log_rpow_lt_rpow_real {a c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ a ≤ x ^ c := by
  set M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hCM : C ≤ M := le_max_left C 1
  by_cases ha : a ≤ 0
  · have hxc : ∀ᶠ x : ℝ in atTop, M ≤ x ^ c :=
      (tendsto_rpow_atTop hc).eventually (eventually_ge_atTop M)
    have hlog1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ Real.log x :=
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
    filter_upwards [hxc, hlog1] with x hMx hlogx
    have hpow_le : (Real.log x) ^ a ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le hlogx ha
      simpa using h
    have hpow_nn : 0 ≤ (Real.log x) ^ a := Real.rpow_nonneg (by linarith) a
    calc C * (Real.log x) ^ a ≤ M * (Real.log x) ^ a :=
          mul_le_mul_of_nonneg_right hCM hpow_nn
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hM_pos)
      _ = M := mul_one M
      _ ≤ x ^ c := hMx
  · have ha : 0 < a := lt_of_not_ge ha
    have hr : 0 < c / a := div_pos hc ha
    set ε : ℝ := M ^ (-(1 / a))
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos hM_pos _
    have hlittle := (isLittleO_log_rpow_atTop hr).bound hε_pos
    filter_upwards [hlittle, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hxr_nn : 0 ≤ x ^ (c / a) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hxr_nn] at hx
    have hpow : (Real.log x) ^ a ≤ (ε * x ^ (c / a)) ^ a :=
      Real.rpow_le_rpow hlog_nn hx (le_of_lt ha)
    have hrhs : (ε * x ^ (c / a)) ^ a = M⁻¹ * x ^ c := by
      rw [Real.mul_rpow (le_of_lt hε_pos) hxr_nn]
      have hεa : ε ^ a = M⁻¹ := by
        dsimp only [ε]
        rw [← Real.rpow_mul (le_of_lt hM_pos)]
        have h1 : -(1 / a) * a = -1 := by field_simp
        rw [h1, Real.rpow_neg_one]
      have hxa : (x ^ (c / a)) ^ a = x ^ c := by
        rw [← Real.rpow_mul (by linarith)]
        have h2 : c / a * a = c := div_mul_cancel₀ c (ne_of_gt ha)
        rw [h2]
      rw [hεa, hxa]
    have hpow_nn : 0 ≤ (Real.log x) ^ a := Real.rpow_nonneg hlog_nn a
    calc C * (Real.log x) ^ a ≤ M * (Real.log x) ^ a :=
          mul_le_mul_of_nonneg_right hCM hpow_nn
      _ ≤ M * (M⁻¹ * x ^ c) := by
          rw [← hrhs]
          exact mul_le_mul_of_nonneg_left hpow (le_of_lt hM_pos)
      _ = x ^ c := by
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hM_pos), one_mul]

/-- Any power of `λ = ln ln n` is eventually beaten by any positive power of `ℓ = ln n`. -/
lemma eventually_loglog_rpow_lt_log_rpow {a b : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (psLam n) ^ b ≤ (psEll n) ^ a :=
  tendsto_psEll_atTop.eventually (eventually_log_rpow_lt_rpow_real (a := b) (c := a) ha C)

/-- Any polylogarithmic factor `C * ℓ^a * λ^b` is eventually beaten by any positive power `n^c`. -/
lemma eventually_log_rpow_mul_loglog_rpow_lt_rpow {a b c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (psEll n) ^ a * (psLam n) ^ b ≤ (n : ℝ) ^ c := by
  have hlam : ∀ᶠ n : ℕ in atTop, 1 * (psLam n) ^ b ≤ (psEll n) ^ (1 : ℝ) :=
    eventually_loglog_rpow_lt_log_rpow zero_lt_one 1
  have hell : ∀ᶠ n : ℕ in atTop, max C 0 * (psEll n) ^ (a + 1) ≤ (n : ℝ) ^ c :=
    tendsto_natCast_atTop_atTop.eventually
      (eventually_log_rpow_lt_rpow_real (a := a + 1) (c := c) hc (max C 0))
  filter_upwards [hlam, hell, eventually_ell_gt_one, eventually_lam_gt_one] with n hlam hEll h1 h2
  have hEll_pos : 0 < psEll n := by linarith
  have hLam_pos : 0 < psLam n := by linarith
  have hEll_a_nn : 0 ≤ (psEll n) ^ a := Real.rpow_nonneg (le_of_lt hEll_pos) a
  have hLam_b_nn : 0 ≤ (psLam n) ^ b := Real.rpow_nonneg (le_of_lt hLam_pos) b
  have hC_le : C ≤ max C 0 := le_max_left C 0
  have hmax_nn : 0 ≤ max C 0 := le_max_right C 0
  calc C * (psEll n) ^ a * (psLam n) ^ b
      ≤ max C 0 * (psEll n) ^ a * (psLam n) ^ b := by
        gcongr
    _ ≤ max C 0 * (psEll n) ^ a * (psEll n) ^ (1 : ℝ) := by
        rw [one_mul] at hlam
        exact mul_le_mul_of_nonneg_left hlam (mul_nonneg hmax_nn hEll_a_nn)
    _ = max C 0 * ((psEll n) ^ a * (psEll n) ^ (1 : ℝ)) := by ring
    _ = max C 0 * (psEll n) ^ (a + 1) := by rw [← Real.rpow_add hEll_pos]
    _ ≤ (n : ℝ) ^ c := hEll

/-- Upper asymptotic envelope `X n = O(t^e * ℓ^a * λ^b)`. -/
private def IsPolyUpper (X : ℕ → ℝ) (e a b : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, X n ≤ C * (psT n) ^ e * (psEll n) ^ a * (psLam n) ^ b

/-- Lower asymptotic envelope `X n = Ω(t^e * ℓ^a * λ^b)`. -/
private def IsPolyLower (X : ℕ → ℝ) (e a b : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, C * (psT n) ^ e * (psEll n) ^ a * (psLam n) ^ b ≤ X n

/-- Two-sided asymptotic order `X n = Θ(t^e * ℓ^a * λ^b)`. -/
private def IsPolyTheta (X : ℕ → ℝ) (e a b : ℝ) : Prop :=
  IsPolyLower X e a b ∧ IsPolyUpper X e a b

private lemma IsPolyLower.eventually_pos {X : ℕ → ℝ} {e a b : ℝ} (hX : IsPolyLower X e a b) :
    ∀ᶠ n : ℕ in atTop, 0 < X n := by
  rcases hX with ⟨C, hC, hEv⟩
  filter_upwards [hEv, eventually_psT_pos, eventually_ell_gt_one, eventually_lam_gt_one] with
    n hn hT hEll hLam
  have hpos : 0 < C * (psT n) ^ e * (psEll n) ^ a * (psLam n) ^ b := by
    have h1 : 0 < (psT n) ^ e := Real.rpow_pos_of_pos hT e
    have h2 : 0 < (psEll n) ^ a := Real.rpow_pos_of_pos (by linarith) a
    have h3 : 0 < (psLam n) ^ b := Real.rpow_pos_of_pos (by linarith) b
    positivity
  linarith

private lemma IsPolyTheta.congr {X Y : ℕ → ℝ} {e a b : ℝ}
    (hX : IsPolyTheta X e a b) (hEq : ∀ᶠ n : ℕ in atTop, X n = Y n) :
    IsPolyTheta Y e a b := by
  rcases hX with ⟨⟨C₁, hC₁, hL⟩, ⟨C₂, hC₂, hU⟩⟩
  refine ⟨⟨C₁, hC₁, ?_⟩, ⟨C₂, hC₂, ?_⟩⟩
  · filter_upwards [hL, hEq] with n hn heq; rwa [← heq]
  · filter_upwards [hU, hEq] with n hn heq; rwa [← heq]

private lemma IsPolyTheta.congr_exp {X : ℕ → ℝ} {e₁ a₁ b₁ e₂ a₂ b₂ : ℝ}
    (hX : IsPolyTheta X e₁ a₁ b₁) (he : e₁ = e₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    IsPolyTheta X e₂ a₂ b₂ := by
  subst he; subst ha; subst hb; exact hX

private lemma IsPolyTheta.one : IsPolyTheta (fun _ => (1 : ℝ)) 0 0 0 := by
  refine ⟨⟨1, one_pos, ?_⟩, ⟨1, one_pos, ?_⟩⟩
  · filter_upwards with n; simp
  · filter_upwards with n; simp

private lemma IsPolyTheta.ell : IsPolyTheta psEll 0 1 0 := by
  refine ⟨⟨1, one_pos, ?_⟩, ⟨1, one_pos, ?_⟩⟩
  · filter_upwards with n; simp
  · filter_upwards with n; simp

private lemma IsPolyTheta.lam : IsPolyTheta psLam 0 0 1 := by
  refine ⟨⟨1, one_pos, ?_⟩, ⟨1, one_pos, ?_⟩⟩
  · filter_upwards with n; simp
  · filter_upwards with n; simp

private lemma IsPolyTheta.t : IsPolyTheta psT 1 0 0 := by
  refine ⟨⟨1, one_pos, ?_⟩, ⟨1, one_pos, ?_⟩⟩
  · filter_upwards with n; simp
  · filter_upwards with n; simp

private lemma IsPolyTheta.natCast :
    IsPolyTheta (fun n => (n : ℝ)) ((9 : ℝ) / 2) (-81) 0 := by
  refine ⟨⟨1, one_pos, ?_⟩, ⟨1, one_pos, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 5, eventually_ell_gt_one] with n hn hEll
    have hEll_pos : 0 < psEll n := by linarith
    rw [psT_rpow_nine_halves hn, Real.rpow_zero, mul_one, one_mul,
      Real.rpow_neg (le_of_lt hEll_pos), show (81 : ℝ) = (81 : ℕ) by norm_num, Real.rpow_natCast]
    have hne : (psEll n) ^ 81 ≠ 0 := pow_ne_zero 81 (ne_of_gt hEll_pos)
    rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
  · filter_upwards [eventually_ge_atTop 5, eventually_ell_gt_one] with n hn hEll
    have hEll_pos : 0 < psEll n := by linarith
    rw [psT_rpow_nine_halves hn, Real.rpow_zero, mul_one, one_mul,
      Real.rpow_neg (le_of_lt hEll_pos), show (81 : ℝ) = (81 : ℕ) by norm_num, Real.rpow_natCast]
    have hne : (psEll n) ^ 81 ≠ 0 := pow_ne_zero 81 (ne_of_gt hEll_pos)
    rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]

private lemma IsPolyTheta.const_mul {X : ℕ → ℝ} {e a b c : ℝ} (hc : 0 < c)
    (hX : IsPolyTheta X e a b) : IsPolyTheta (fun n => c * X n) e a b := by
  rcases hX with ⟨⟨C₁, hC₁, hL⟩, ⟨C₂, hC₂, hU⟩⟩
  refine ⟨⟨c * C₁, mul_pos hc hC₁, ?_⟩, ⟨c * C₂, mul_pos hc hC₂, ?_⟩⟩
  · filter_upwards [hL] with n hn
    have h := mul_le_mul_of_nonneg_left hn (le_of_lt hc)
    linarith
  · filter_upwards [hU] with n hn
    have h := mul_le_mul_of_nonneg_left hn (le_of_lt hc)
    linarith

private lemma IsPolyTheta.mul {X Y : ℕ → ℝ} {e₁ a₁ b₁ e₂ a₂ b₂ : ℝ}
    (hX : IsPolyTheta X e₁ a₁ b₁) (hY : IsPolyTheta Y e₂ a₂ b₂) :
    IsPolyTheta (fun n => X n * Y n) (e₁ + e₂) (a₁ + a₂) (b₁ + b₂) := by
  have hXpos := hX.1.eventually_pos
  have hYpos := hY.1.eventually_pos
  rcases hX with ⟨⟨C₁, hC₁, hXL⟩, ⟨D₁, hD₁, hXU⟩⟩
  rcases hY with ⟨⟨C₂, hC₂, hYL⟩, ⟨D₂, hD₂, hYU⟩⟩
  refine ⟨⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩, ⟨D₁ * D₂, mul_pos hD₁ hD₂, ?_⟩⟩
  · filter_upwards [hXL, hYL, eventually_psT_pos, eventually_ell_gt_one, eventually_lam_gt_one] with
      n hxl hyl hT hEll hLam
    have hEll_pos : 0 < psEll n := by linarith
    have hLam_pos : 0 < psLam n := by linarith
    have h1 : 0 ≤ C₁ * (psT n) ^ e₁ * (psEll n) ^ a₁ * (psLam n) ^ b₁ := by positivity
    have h2 : 0 ≤ C₂ * (psT n) ^ e₂ * (psEll n) ^ a₂ * (psLam n) ^ b₂ := by positivity
    calc C₁ * C₂ * (psT n) ^ (e₁ + e₂) * (psEll n) ^ (a₁ + a₂) * (psLam n) ^ (b₁ + b₂)
        = (C₁ * (psT n) ^ e₁ * (psEll n) ^ a₁ * (psLam n) ^ b₁) *
          (C₂ * (psT n) ^ e₂ * (psEll n) ^ a₂ * (psLam n) ^ b₂) := by
          rw [Real.rpow_add hT, Real.rpow_add hEll_pos, Real.rpow_add hLam_pos]; ring
      _ ≤ X n * Y n := mul_le_mul hxl hyl h2 (le_trans h1 hxl)
  · filter_upwards [hXU, hYU, hXpos, hYpos, eventually_psT_pos, eventually_ell_gt_one,
      eventually_lam_gt_one] with n hxu hyu hxp hyp hT hEll hLam
    have hEll_pos : 0 < psEll n := by linarith
    have hLam_pos : 0 < psLam n := by linarith
    have h1 : 0 ≤ D₁ * (psT n) ^ e₁ * (psEll n) ^ a₁ * (psLam n) ^ b₁ := by positivity
    calc X n * Y n
        ≤ (D₁ * (psT n) ^ e₁ * (psEll n) ^ a₁ * (psLam n) ^ b₁) *
          (D₂ * (psT n) ^ e₂ * (psEll n) ^ a₂ * (psLam n) ^ b₂) :=
          mul_le_mul hxu hyu (le_of_lt hyp) h1
      _ = D₁ * D₂ * (psT n) ^ (e₁ + e₂) * (psEll n) ^ (a₁ + a₂) * (psLam n) ^ (b₁ + b₂) := by
          rw [Real.rpow_add hT, Real.rpow_add hEll_pos, Real.rpow_add hLam_pos]; ring

private lemma IsPolyTheta.inv {X : ℕ → ℝ} {e a b : ℝ} (hX : IsPolyTheta X e a b) :
    IsPolyTheta (fun n => (X n)⁻¹) (-e) (-a) (-b) := by
  have hXpos := hX.1.eventually_pos
  rcases hX with ⟨⟨C₁, hC₁, hXL⟩, ⟨D₁, hD₁, hXU⟩⟩
  refine ⟨⟨D₁⁻¹, inv_pos.mpr hD₁, ?_⟩, ⟨C₁⁻¹, inv_pos.mpr hC₁, ?_⟩⟩
  · filter_upwards [hXU, hXpos, eventually_psT_pos, eventually_ell_gt_one, eventually_lam_gt_one] with
      n hxu hxp hT hEll hLam
    have hEll_pos : 0 < psEll n := by linarith
    have hLam_pos : 0 < psLam n := by linarith
    have hinv := inv_anti₀ hxp hxu
    calc D₁⁻¹ * (psT n) ^ (-e) * (psEll n) ^ (-a) * (psLam n) ^ (-b)
        = (D₁ * (psT n) ^ e * (psEll n) ^ a * (psLam n) ^ b)⁻¹ := by
          rw [Real.rpow_neg (le_of_lt hT), Real.rpow_neg (le_of_lt hEll_pos),
            Real.rpow_neg (le_of_lt hLam_pos)]
          simp only [mul_inv_rev]; ring
      _ ≤ (X n)⁻¹ := hinv
  · filter_upwards [hXL, eventually_psT_pos, eventually_ell_gt_one, eventually_lam_gt_one] with
      n hxl hT hEll hLam
    have hEll_pos : 0 < psEll n := by linarith
    have hLam_pos : 0 < psLam n := by linarith
    have hpos : 0 < C₁ * (psT n) ^ e * (psEll n) ^ a * (psLam n) ^ b := by positivity
    have hinv := inv_anti₀ hpos hxl
    calc (X n)⁻¹ ≤ (C₁ * (psT n) ^ e * (psEll n) ^ a * (psLam n) ^ b)⁻¹ := hinv
      _ = C₁⁻¹ * (psT n) ^ (-e) * (psEll n) ^ (-a) * (psLam n) ^ (-b) := by
          rw [Real.rpow_neg (le_of_lt hT), Real.rpow_neg (le_of_lt hEll_pos),
            Real.rpow_neg (le_of_lt hLam_pos)]
          simp only [mul_inv_rev]; ring

private lemma IsPolyTheta.div {X Y : ℕ → ℝ} {e₁ a₁ b₁ e₂ a₂ b₂ : ℝ}
    (hX : IsPolyTheta X e₁ a₁ b₁) (hY : IsPolyTheta Y e₂ a₂ b₂) :
    IsPolyTheta (fun n => X n / Y n) (e₁ - e₂) (a₁ - a₂) (b₁ - b₂) :=
  ((hX.mul hY.inv).congr (Eventually.of_forall fun n => (div_eq_mul_inv (X n) (Y n)).symm)).congr_exp
    (by ring) (by ring) (by ring)

private lemma IsPolyTheta.rpow {X : ℕ → ℝ} {e a b r : ℝ} (hr : 0 ≤ r)
    (hX : IsPolyTheta X e a b) :
    IsPolyTheta (fun n => (X n) ^ r) (r * e) (r * a) (r * b) := by
  have hXpos := hX.1.eventually_pos
  rcases hX with ⟨⟨C₁, hC₁, hXL⟩, ⟨D₁, hD₁, hXU⟩⟩
  refine ⟨⟨C₁ ^ r, Real.rpow_pos_of_pos hC₁ r, ?_⟩, ⟨D₁ ^ r, Real.rpow_pos_of_pos hD₁ r, ?_⟩⟩
  · filter_upwards [hXL, eventually_psT_pos, eventually_ell_gt_one, eventually_lam_gt_one] with
      n hxl hT hEll hLam
    have hEll_pos : 0 < psEll n := by linarith
    have hLam_pos : 0 < psLam n := by linarith
    have h1 : 0 ≤ C₁ * (psT n) ^ e * (psEll n) ^ a * (psLam n) ^ b := by positivity
    have hpow := Real.rpow_le_rpow h1 hxl hr
    have heq : (C₁ * (psT n) ^ e * (psEll n) ^ a * (psLam n) ^ b) ^ r =
        C₁ ^ r * (psT n) ^ (r * e) * (psEll n) ^ (r * a) * (psLam n) ^ (r * b) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (le_of_lt hT), ← Real.rpow_mul (le_of_lt hEll_pos),
        ← Real.rpow_mul (le_of_lt hLam_pos)]
      ring_nf
    rwa [← heq]
  · filter_upwards [hXU, hXpos, eventually_psT_pos, eventually_ell_gt_one, eventually_lam_gt_one] with
      n hxu hxp hT hEll hLam
    have hEll_pos : 0 < psEll n := by linarith
    have hLam_pos : 0 < psLam n := by linarith
    have hpow := Real.rpow_le_rpow (le_of_lt hxp) hxu hr
    have heq : (D₁ * (psT n) ^ e * (psEll n) ^ a * (psLam n) ^ b) ^ r =
        D₁ ^ r * (psT n) ^ (r * e) * (psEll n) ^ (r * a) * (psLam n) ^ (r * b) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (le_of_lt hT), ← Real.rpow_mul (le_of_lt hEll_pos),
        ← Real.rpow_mul (le_of_lt hLam_pos)]
      ring_nf
    rwa [← heq]

private lemma IsPolyTheta.pow {X : ℕ → ℝ} {e a b : ℝ} (k : ℕ) (hX : IsPolyTheta X e a b) :
    IsPolyTheta (fun n => (X n) ^ k) ((k : ℝ) * e) ((k : ℝ) * a) ((k : ℝ) * b) := by
  have h := hX.rpow (Nat.cast_nonneg k)
  exact h.congr (Eventually.of_forall fun n => Real.rpow_natCast (X n) k)

private lemma IsPolyTheta.sqrt {X : ℕ → ℝ} {e a b : ℝ} (hX : IsPolyTheta X e a b) :
    IsPolyTheta (fun n => Real.sqrt (X n)) (e / 2) (a / 2) (b / 2) :=
  ((hX.rpow (r := (1 : ℝ) / 2) (by norm_num)).congr
    (Eventually.of_forall fun n => (Real.sqrt_eq_rpow (X n)).symm)).congr_exp
    (by ring) (by ring) (by ring)

/-- Master dominance theorem: if `X = O(t^{e₁} ℓ^{a₁} λ^{b₁})` and `Y = Ω(t^{e₂} ℓ^{a₂} λ^{b₂})`
with `(e₁, a₁) <_{lex} (e₂, a₂)`, then for any constant `c ≥ 0`, eventually `c * X n ≤ Y n`. -/
private lemma IsPolyUpper.eventually_mul_le {X Y : ℕ → ℝ} {e₁ a₁ b₁ e₂ a₂ b₂ : ℝ}
    (hX : IsPolyUpper X e₁ a₁ b₁) (hY : IsPolyLower Y e₂ a₂ b₂)
    (hdom : e₁ < e₂ ∨ (e₁ = e₂ ∧ a₁ < a₂)) (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, c * X n ≤ Y n := by
  rcases hX with ⟨C₁, hC₁, hXU⟩
  rcases hY with ⟨C₂, hC₂, hYL⟩
  set K : ℝ := c * C₁ / C₂
  have hratio :
      ∀ᶠ n : ℕ in atTop, K * (psT n) ^ (e₁ - e₂) * (psEll n) ^ (a₁ - a₂) * (psLam n) ^ (b₁ - b₂) ≤ 1 := by
    rcases hdom with he | ⟨rfl, ha⟩
    · set δ : ℝ := e₂ - e₁
      have hδ : 0 < δ := by linarith
      have hc_pos : 0 < (2 : ℝ) / 9 * δ := by positivity
      have hmain := eventually_log_rpow_mul_loglog_rpow_lt_rpow
        (a := a₁ - a₂ - 18 * δ) (b := b₁ - b₂) hc_pos K
      filter_upwards [hmain, eventually_ge_atTop 5, eventually_ell_gt_one,
        eventually_lam_gt_one] with n hmn hn hEll hLam
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hEll_pos : 0 < psEll n := by linarith
      have hT_exp : (psT n) ^ (e₁ - e₂) =
          (n : ℝ) ^ (-((2 : ℝ) / 9 * δ)) * (psEll n) ^ (-(18 * δ)) := by
        have h1 : e₁ - e₂ = -δ := by dsimp only [δ]; ring
        rw [h1]
        unfold psT
        rw [Real.mul_rpow (Real.rpow_nonneg (le_of_lt hn_pos) _) (pow_nonneg (le_of_lt hEll_pos) 18)]
        rw [← Real.rpow_mul (le_of_lt hn_pos), ← Real.rpow_natCast (psEll n) 18,
          ← Real.rpow_mul (le_of_lt hEll_pos)]
        congr 1 <;> congr 1 <;> ring
      rw [hT_exp]
      have hnc_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 9 * δ) := Real.rpow_pos_of_pos hn_pos _
      have hprod :
          K * ((n : ℝ) ^ (-((2 : ℝ) / 9 * δ)) * (psEll n) ^ (-(18 * δ))) *
            (psEll n) ^ (a₁ - a₂) * (psLam n) ^ (b₁ - b₂) =
          (K * (psEll n) ^ (a₁ - a₂ - 18 * δ) * (psLam n) ^ (b₁ - b₂)) /
            (n : ℝ) ^ ((2 : ℝ) / 9 * δ) := by
        rw [Real.rpow_neg (le_of_lt hn_pos), div_eq_mul_inv]
        have heq : (psEll n) ^ (-(18 * δ)) * (psEll n) ^ (a₁ - a₂) =
            (psEll n) ^ (a₁ - a₂ - 18 * δ) := by
          rw [← Real.rpow_add hEll_pos]
          congr 1; ring
        calc K * (((n : ℝ) ^ ((2 : ℝ) / 9 * δ))⁻¹ * (psEll n) ^ (-(18 * δ))) *
              (psEll n) ^ (a₁ - a₂) * (psLam n) ^ (b₁ - b₂)
            = K * ((psEll n) ^ (-(18 * δ)) * (psEll n) ^ (a₁ - a₂)) *
              (psLam n) ^ (b₁ - b₂) * ((n : ℝ) ^ ((2 : ℝ) / 9 * δ))⁻¹ := by ring
          _ = K * (psEll n) ^ (a₁ - a₂ - 18 * δ) * (psLam n) ^ (b₁ - b₂) *
              ((n : ℝ) ^ ((2 : ℝ) / 9 * δ))⁻¹ := by rw [heq]
      rw [hprod, div_le_one hnc_pos]
      exact hmn
    · set α : ℝ := a₂ - a₁
      have hα : 0 < α := by linarith
      have hmain := eventually_loglog_rpow_lt_log_rpow (a := α) (b := b₁ - b₂) hα K
      filter_upwards [hmain, eventually_ell_gt_one] with n hmn hEll
      have hEll_pos : 0 < psEll n := by linarith
      have hα_pos : 0 < (psEll n) ^ α := Real.rpow_pos_of_pos hEll_pos α
      have hsub : a₁ - a₂ = -α := by dsimp only [α]; ring
      rw [sub_self, Real.rpow_zero, mul_one, hsub, Real.rpow_neg (le_of_lt hEll_pos)]
      have heq : K * ((psEll n) ^ α)⁻¹ * (psLam n) ^ (b₁ - b₂) =
          (K * (psLam n) ^ (b₁ - b₂)) / (psEll n) ^ α := by
        rw [div_eq_mul_inv]; ring
      rw [heq, div_le_one hα_pos]
      exact hmn
  filter_upwards [hXU, hYL, hratio, eventually_psT_pos, eventually_ell_gt_one,
    eventually_lam_gt_one] with n hxu hyl hr hT hEll hLam
  have hEll_pos : 0 < psEll n := by linarith
  have hLam_pos : 0 < psLam n := by linarith
  have hden_pos : 0 < C₂ * (psT n) ^ e₂ * (psEll n) ^ a₂ * (psLam n) ^ b₂ := by positivity
  have hmul :
      c * (C₁ * (psT n) ^ e₁ * (psEll n) ^ a₁ * (psLam n) ^ b₁) =
      (K * (psT n) ^ (e₁ - e₂) * (psEll n) ^ (a₁ - a₂) * (psLam n) ^ (b₁ - b₂)) *
        (C₂ * (psT n) ^ e₂ * (psEll n) ^ a₂ * (psLam n) ^ b₂) := by
    have hC2_ne : C₂ ≠ 0 := ne_of_gt hC₂
    have h1 : (psT n) ^ (e₁ - e₂) * (psT n) ^ e₂ = (psT n) ^ e₁ := by
      rw [← Real.rpow_add hT]; congr 1; ring
    have h2 : (psEll n) ^ (a₁ - a₂) * (psEll n) ^ a₂ = (psEll n) ^ a₁ := by
      rw [← Real.rpow_add hEll_pos]; congr 1; ring
    have h3 : (psLam n) ^ (b₁ - b₂) * (psLam n) ^ b₂ = (psLam n) ^ b₁ := by
      rw [← Real.rpow_add hLam_pos]; congr 1; ring
    dsimp only [K]
    calc c * (C₁ * (psT n) ^ e₁ * (psEll n) ^ a₁ * (psLam n) ^ b₁)
        = (c * C₁ / C₂ * C₂) * ((psT n) ^ (e₁ - e₂) * (psT n) ^ e₂) *
            ((psEll n) ^ (a₁ - a₂) * (psEll n) ^ a₂) *
            ((psLam n) ^ (b₁ - b₂) * (psLam n) ^ b₂) := by
          rw [div_mul_cancel₀ _ hC2_ne, h1, h2, h3]; ring
      _ = (c * C₁ / C₂ * (psT n) ^ (e₁ - e₂) * (psEll n) ^ (a₁ - a₂) * (psLam n) ^ (b₁ - b₂)) *
            (C₂ * (psT n) ^ e₂ * (psEll n) ^ a₂ * (psLam n) ^ b₂) := by ring
  calc c * X n ≤ c * (C₁ * (psT n) ^ e₁ * (psEll n) ^ a₁ * (psLam n) ^ b₁) :=
        mul_le_mul_of_nonneg_left hxu hc
    _ = (K * (psT n) ^ (e₁ - e₂) * (psEll n) ^ (a₁ - a₂) * (psLam n) ^ (b₁ - b₂)) *
          (C₂ * (psT n) ^ e₂ * (psEll n) ^ a₂ * (psLam n) ^ b₂) := hmul
    _ ≤ 1 * (C₂ * (psT n) ^ e₂ * (psEll n) ^ a₂ * (psLam n) ^ b₂) :=
        mul_le_mul_of_nonneg_right hr (le_of_lt hden_pos)
    _ = C₂ * (psT n) ^ e₂ * (psEll n) ^ a₂ * (psLam n) ^ b₂ := one_mul _
    _ ≤ Y n := hyl

private lemma IsPolyUpper.eventually_lt {X Y : ℕ → ℝ} {e₁ a₁ b₁ e₂ a₂ b₂ : ℝ}
    (hX : IsPolyUpper X e₁ a₁ b₁) (hY : IsPolyLower Y e₂ a₂ b₂)
    (hdom : e₁ < e₂ ∨ (e₁ = e₂ ∧ a₁ < a₂)) :
    ∀ᶠ n : ℕ in atTop, X n < Y n := by
  have h2 := hX.eventually_mul_le hY hdom 2 (by norm_num)
  have hYpos := hY.eventually_pos
  filter_upwards [h2, hYpos] with n h2n hyn
  linarith

private lemma IsPolyLower.eventually_ge_const {X : ℕ → ℝ} {e a b : ℝ}
    (hX : IsPolyLower X e a b) (hdom : 0 < e ∨ (e = 0 ∧ 0 < a)) (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, c ≤ X n := by
  have hdom' : (0 : ℝ) < e ∨ ((0 : ℝ) = e ∧ (0 : ℝ) < a) :=
    hdom.imp id (fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩)
  have h := IsPolyTheta.one.2.eventually_mul_le hX hdom' c hc
  filter_upwards [h] with n hn
  simpa using hn

private lemma IsPolyTheta.ceil {X : ℕ → ℝ} {e a b : ℝ}
    (hX : IsPolyTheta X e a b) (hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ X n) :
    IsPolyTheta (fun n => (Nat.ceil (X n) : ℝ)) e a b := by
  rcases hX with ⟨⟨C₁, hC₁, hL⟩, ⟨C₂, hC₂, hU⟩⟩
  refine ⟨⟨C₁, hC₁, ?_⟩, ⟨2 * C₂, by positivity, ?_⟩⟩
  · filter_upwards [hL] with n hn
    exact le_trans hn (Nat.le_ceil (X n))
  · filter_upwards [hU, hge1] with n hn h1
    have hlt : (Nat.ceil (X n) : ℝ) < X n + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith

private lemma IsPolyTheta.floor {X : ℕ → ℝ} {e a b : ℝ}
    (hX : IsPolyTheta X e a b) (hge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ X n) :
    IsPolyTheta (fun n => (Nat.floor (X n) : ℝ)) e a b := by
  rcases hX with ⟨⟨C₁, hC₁, hL⟩, ⟨C₂, hC₂, hU⟩⟩
  refine ⟨⟨C₁ / 2, by positivity, ?_⟩, ⟨C₂, hC₂, ?_⟩⟩
  · filter_upwards [hL, hge2] with n hn h2
    have hgt : X n - 1 < (Nat.floor (X n) : ℝ) := Nat.sub_one_lt_floor (X n)
    linarith
  · filter_upwards [hU, hge2] with n hn h2
    exact le_trans (Nat.floor_le (by linarith)) hn

private lemma IsPolyTheta.add_dom {X Y : ℕ → ℝ} {e a b e' a' b' : ℝ}
    (hX : IsPolyTheta X e a b) (hY : IsPolyUpper Y e' a' b')
    (hYnn : ∀ᶠ n : ℕ in atTop, 0 ≤ Y n)
    (hdom : e' < e ∨ (e' = e ∧ a' < a)) :
    IsPolyTheta (fun n => X n + Y n) e a b := by
  have hle := hY.eventually_mul_le hX.1 hdom 1 zero_le_one
  rcases hX with ⟨⟨C₁, hC₁, hL⟩, ⟨C₂, hC₂, hU⟩⟩
  refine ⟨⟨C₁, hC₁, ?_⟩, ⟨2 * C₂, by positivity, ?_⟩⟩
  · filter_upwards [hL, hYnn] with n hn hynn; linarith
  · filter_upwards [hU, hle] with n hn hlex; linarith

private lemma IsPolyTheta.add_same {X Y : ℕ → ℝ} {e a b : ℝ}
    (hX : IsPolyTheta X e a b) (hY : IsPolyTheta Y e a b) :
    IsPolyTheta (fun n => X n + Y n) e a b := by
  rcases hX with ⟨⟨C₁, hC₁, hXL⟩, ⟨D₁, hD₁, hXU⟩⟩
  rcases hY with ⟨⟨C₂, hC₂, hYL⟩, ⟨D₂, hD₂, hYU⟩⟩
  refine ⟨⟨C₁ + C₂, by positivity, ?_⟩, ⟨D₁ + D₂, by positivity, ?_⟩⟩
  · filter_upwards [hXL, hYL] with n h1 h2; linarith
  · filter_upwards [hXU, hYU] with n h1 h2; linarith

private lemma IsPolyTheta.max_dom_right {X Y : ℕ → ℝ} {e a b e' a' b' : ℝ}
    (hX : IsPolyUpper X e' a' b') (hY : IsPolyTheta Y e a b)
    (hdom : e' < e ∨ (e' = e ∧ a' < a)) :
    IsPolyTheta (fun n => max (X n) (Y n)) e a b := by
  have hle := hX.eventually_mul_le hY.1 hdom 1 zero_le_one
  exact hY.congr (by filter_upwards [hle] with n hn; exact (max_eq_right (by linarith)).symm)

end AsymptoticEngine

/-! ## 3. Table 1 Asymptotic Orders -/

section Table1Orders

private lemma theta_Dprime : IsPolyTheta (fun n => (Dprime n : ℝ)) 0 1 1 := by
  have hbase : IsPolyTheta (fun n => 2000 * psEll n * psLam n) 0 1 1 :=
    ((IsPolyTheta.ell.const_mul (by norm_num : (0 : ℝ) < 2000)).mul IsPolyTheta.lam).congr_exp
      (by norm_num) (by norm_num) (by norm_num)
  have hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ 2000 * psEll n * psLam n :=
    hbase.1.eventually_ge_const (Or.inr ⟨rfl, by norm_num⟩) 1 zero_le_one
  exact (hbase.ceil hge1).congr (Eventually.of_forall fun _ => rfl)

private lemma theta_Daux : IsPolyTheta (fun n => (Daux n : ℝ)) 0 1 1 := by
  have hbase : IsPolyTheta (fun n => 100 * psEll n * psLam n) 0 1 1 :=
    ((IsPolyTheta.ell.const_mul (by norm_num : (0 : ℝ) < 100)).mul IsPolyTheta.lam).congr_exp
      (by norm_num) (by norm_num) (by norm_num)
  have hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ 100 * psEll n * psLam n :=
    hbase.1.eventually_ge_const (Or.inr ⟨rfl, by norm_num⟩) 1 zero_le_one
  exact (hbase.ceil hge1).congr (Eventually.of_forall fun _ => rfl)

private lemma theta_sStarPrime : IsPolyTheta (fun n => (sStarPrime n : ℝ)) 0 2 2 := by
  have hsq : IsPolyTheta (fun n => (Dprime n : ℝ) ^ 2) 0 2 2 :=
    (theta_Dprime.pow 2).congr_exp (by norm_num) (by norm_num) (by norm_num)
  have h2sq : IsPolyTheta (fun n => 2 * (Dprime n : ℝ) ^ 2) 0 2 2 :=
    hsq.const_mul (by norm_num)
  have h4d : IsPolyTheta (fun n => 4 * (Dprime n : ℝ)) 0 1 1 :=
    theta_Dprime.const_mul (by norm_num)
  have hsum1 : IsPolyTheta (fun n => 2 * (Dprime n : ℝ) ^ 2 + 4 * (Dprime n : ℝ)) 0 2 2 :=
    h2sq.add_dom h4d.2 (Eventually.of_forall fun n => by positivity) (Or.inr ⟨rfl, by norm_num⟩)
  have h2 : IsPolyTheta (fun _ => (2 : ℝ)) 0 0 0 :=
    (IsPolyTheta.one.const_mul (by norm_num : (0 : ℝ) < 2)).congr
      (Eventually.of_forall fun _ => by norm_num)
  have hsum2 := hsum1.add_dom h2.2 (Eventually.of_forall fun _ => by norm_num)
    (Or.inr ⟨rfl, by norm_num⟩)
  exact hsum2.congr (Eventually.of_forall fun n => by simp [sStarPrime, s0])

private lemma theta_srest : IsPolyTheta (fun n => (srest (Daux n) : ℝ)) 0 2 2 :=
  ((theta_Daux.pow 2).congr (Eventually.of_forall fun n => by simp [srest])).congr_exp
    (by norm_num) (by norm_num) (by norm_num)

private lemma theta_shyb : IsPolyTheta (fun n => (shyb (Daux n) : ℝ)) 0 2 2 :=
  (theta_srest.const_mul (by norm_num : (0 : ℝ) < 4)).congr
    (Eventually.of_forall fun n => by simp [shyb, srest])

private lemma theta_sDoubleStar : IsPolyTheta (fun n => (sDoubleStar n : ℝ)) 0 4 4 :=
  (((theta_Daux.pow 2).mul (theta_Dprime.pow 2)).congr
    (Eventually.of_forall fun n => by simp [sDoubleStar])).congr_exp
    (by norm_num) (by norm_num) (by norm_num)

private lemma theta_psK : IsPolyTheta (fun n => (psK n : ℝ)) 0 0 1 := by
  have hlogb : IsPolyTheta (fun n => Real.logb 2 (psEll n)) 0 0 1 := by
    refine ⟨⟨1, one_pos, ?_⟩, ⟨2, by norm_num, ?_⟩⟩
    · filter_upwards [eventually_ell_gt_one] with n hEll
      simpa [psLam] using log_le_logb_two (le_of_lt hEll)
    · filter_upwards [eventually_ell_gt_one] with n hEll
      simpa [psLam] using logb_two_le_two_mul_log (le_of_lt hEll)
  have hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.logb 2 (psEll n) := by
    filter_upwards [eventually_ell_gt_one, eventually_lam_gt_one] with n hEll hLam
    have h := log_le_logb_two (le_of_lt hEll)
    dsimp only [psLam] at hLam
    linarith
  exact (hlogb.ceil hge1).congr (Eventually.of_forall fun _ => rfl)

private lemma theta_psP0 : IsPolyTheta psP0 0 0 (-1) := by
  have hden : IsPolyTheta (fun n => (psK n : ℝ) + 3) 0 0 1 := by
    rcases theta_psK with ⟨⟨C₁, hC₁, hL⟩, ⟨C₂, hC₂, hU⟩⟩
    refine ⟨⟨C₁, hC₁, ?_⟩, ⟨C₂ + 3, by positivity, ?_⟩⟩
    · filter_upwards [hL] with n hn; linarith
    · filter_upwards [hU, eventually_lam_gt_one] with n hn hLam
      simp only [Real.rpow_zero, mul_one, Real.rpow_one] at hn ⊢
      nlinarith
  exact (hden.inv.congr (Eventually.of_forall fun n => by simp [psP0])).congr_exp
    (by norm_num) (by norm_num) (by norm_num)

private lemma theta_psA1 {η₁ : ℝ} (hη₁ : 0 < η₁) : IsPolyTheta (psA1 η₁) 0 0 (-2) :=
  (((theta_psP0.pow 2).const_mul hη₁).congr (Eventually.of_forall fun _ => rfl)).congr_exp
    (by norm_num) (by norm_num) (by norm_num)

private lemma theta_logb2_nat : IsPolyTheta (fun n => Real.logb 2 (n : ℝ)) 0 1 0 := by
  refine ⟨⟨1, one_pos, ?_⟩, ⟨2, by norm_num, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    simpa [psEll] using log_le_logb_two h1
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    simpa [psEll] using logb_two_le_two_mul_log h1

private lemma theta_psMlay : IsPolyTheta (fun n => (psMlay n : ℝ)) 0 1 0 := by
  have hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.logb 2 (n : ℝ) :=
    theta_logb2_nat.1.eventually_ge_const (Or.inr ⟨rfl, by norm_num⟩) 1 zero_le_one
  have hceil := theta_logb2_nat.ceil hge1
  have hadd := hceil.add_dom IsPolyTheta.one.2 (Eventually.of_forall fun _ => zero_le_one)
    (Or.inr ⟨rfl, by norm_num⟩)
  exact hadd.congr (Eventually.of_forall fun n => by simp [psMlay])

private lemma theta_psPsmall : IsPolyTheta psPsmall (-(1 : ℝ) / 2) ((1 : ℝ) / 2) ((1 : ℝ) / 2) :=
  ((((IsPolyTheta.ell.mul IsPolyTheta.lam).div IsPolyTheta.t).sqrt).congr
    (Eventually.of_forall fun _ => rfl)).congr_exp (by norm_num) (by norm_num) (by norm_num)

private lemma theta_psRho : IsPolyTheta psRho (-(1 : ℝ) / 2) ((3 : ℝ) / 2) ((1 : ℝ) / 2) :=
  ((theta_psMlay.mul theta_psPsmall).congr (Eventually.of_forall fun _ => rfl)).congr_exp
    (by norm_num) (by norm_num) (by norm_num)

private lemma theta_psQr : IsPolyTheta psQr (-(1 : ℝ) / 2) ((3 : ℝ) / 2) ((3 : ℝ) / 2) :=
  ((theta_psRho.div theta_psP0).congr (Eventually.of_forall fun _ => rfl)).congr_exp
    (by norm_num) (by norm_num) (by norm_num)

private lemma theta_psR : IsPolyTheta (fun n => (psR n : ℝ)) 0 1 0 := by
  have h2 := theta_logb2_nat.const_mul (by norm_num : (0 : ℝ) < 2)
  have hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ 2 * Real.logb 2 (n : ℝ) :=
    h2.1.eventually_ge_const (Or.inr ⟨rfl, by norm_num⟩) 1 zero_le_one
  exact (h2.ceil hge1).congr (Eventually.of_forall fun _ => rfl)

private lemma theta_psM : IsPolyTheta (fun n => (psM n : ℝ)) 0 5 5 := by
  have hbase : IsPolyTheta (fun n => 1200 * (psK n : ℝ) * (sDoubleStar n : ℝ) * psEll n) 0 5 5 :=
    (((theta_psK.const_mul (by norm_num : (0 : ℝ) < 1200)).mul theta_sDoubleStar).mul
      IsPolyTheta.ell).congr_exp (by norm_num) (by norm_num) (by norm_num)
  have hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ 1200 * (psK n : ℝ) * (sDoubleStar n : ℝ) * psEll n :=
    hbase.1.eventually_ge_const (Or.inr ⟨rfl, by norm_num⟩) 1 zero_le_one
  exact (hbase.ceil hge1).congr (Eventually.of_forall fun _ => rfl)

private lemma theta_psQs : IsPolyTheta psQs 0 (-9) (-8) :=
  ((((theta_psR.const_mul (by norm_num : (0 : ℝ) < 1000)).mul
    (theta_sDoubleStar.pow 2)).inv).congr (Eventually.of_forall fun n => by simp [psQs])).congr_exp
    (by norm_num) (by norm_num) (by norm_num)

private lemma theta_psP : IsPolyTheta psP 0 (-9) (-9) :=
  ((theta_psP0.mul theta_psQs).congr (Eventually.of_forall fun _ => rfl)).congr_exp
    (by norm_num) (by norm_num) (by norm_num)

private lemma theta_psTroute {η₁ : ℝ} (hη₁ : 0 < η₁) :
    IsPolyTheta (psTroute η₁) 1 (-18) (-18) :=
  ((((theta_psP.pow 2).const_mul hη₁).mul IsPolyTheta.t).congr
    (Eventually.of_forall fun _ => rfl)).congr_exp (by norm_num) (by norm_num) (by norm_num)

private lemma theta_psG : IsPolyTheta (fun n => (psG n : ℝ)) 0 7 7 :=
  ((theta_psM.mul theta_sStarPrime).congr (Eventually.of_forall fun n => by simp [psG])).congr_exp
    (by norm_num) (by norm_num) (by norm_num)

private lemma theta_psFhyb : IsPolyTheta (fun n => (psFhyb n : ℝ)) 0 7 7 := by
  have h1 : IsPolyTheta (fun n => (psM n : ℝ) * (srest (Daux n) : ℝ)) 0 7 7 :=
    (theta_psM.mul theta_srest).congr_exp (by norm_num) (by norm_num) (by norm_num)
  have h2 := h1.add_dom theta_shyb.2 (Eventually.of_forall fun n => Nat.cast_nonneg _)
    (Or.inr ⟨rfl, by norm_num⟩)
  exact h2.congr (Eventually.of_forall fun n => by simp [psFhyb])

private lemma theta_psF0 : IsPolyTheta (fun n => (psF0 n : ℝ)) 0 9 9 :=
  ((theta_psM.mul theta_sDoubleStar).congr
    (Eventually.of_forall fun n => by simp [psF0])).congr_exp
    (by norm_num) (by norm_num) (by norm_num)

private lemma theta_psF0_add_one : IsPolyTheta (fun n => ((psF0 n + 1 : ℕ) : ℝ)) 0 9 9 := by
  have h := theta_psF0.add_dom IsPolyTheta.one.2 (Eventually.of_forall fun _ => zero_le_one)
    (Or.inr ⟨rfl, by norm_num⟩)
  exact h.congr (Eventually.of_forall fun n => by push_cast; rfl)

private lemma theta_psF : IsPolyTheta (fun n => (psF n : ℝ)) 0 9 9 := by
  have h1 := theta_psF0.add_dom theta_sDoubleStar.2 (Eventually.of_forall fun n => Nat.cast_nonneg _)
    (Or.inr ⟨rfl, by norm_num⟩)
  have h2 := h1.add_dom IsPolyTheta.one.2 (Eventually.of_forall fun _ => zero_le_one)
    (Or.inr ⟨rfl, by norm_num⟩)
  exact h2.congr (Eventually.of_forall fun n => by simp [psF])

private lemma theta_psLmax :
    IsPolyTheta (fun n => (psLmax n : ℝ)) ((1 : ℝ) / 2) (-(1 : ℝ) / 2) (-(3 : ℝ) / 2) := by
  have hbase : IsPolyTheta (fun n => 5 * psEll n / psQr n)
      ((1 : ℝ) / 2) (-(1 : ℝ) / 2) (-(3 : ℝ) / 2) :=
    ((IsPolyTheta.ell.const_mul (by norm_num : (0 : ℝ) < 5)).div theta_psQr).congr_exp
      (by norm_num) (by norm_num) (by norm_num)
  have hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ 5 * psEll n / psQr n :=
    hbase.1.eventually_ge_const (Or.inl (by norm_num)) 1 zero_le_one
  exact (hbase.ceil hge1).congr (Eventually.of_forall fun _ => rfl)

private lemma theta_psM0 {η₁ : ℝ} (hη₁ : 0 < η₁) : IsPolyTheta (psM0 η₁) 0 25 28 :=
  (((((theta_psG.const_mul (by norm_num : (0 : ℝ) < 4000)).mul
      theta_psF0_add_one).mul theta_psF).div
      ((theta_psP0.pow 3).const_mul (pow_pos hη₁ 2))).congr
    (Eventually.of_forall fun _ => rfl)).congr_exp (by norm_num) (by norm_num) (by norm_num)

private lemma theta_psKhered : IsPolyTheta psKhered 0 8 7 :=
  (((theta_psR.const_mul (by norm_num : (0 : ℝ) < 6)).mul theta_psG).congr
    (Eventually.of_forall fun _ => rfl)).congr_exp (by norm_num) (by norm_num) (by norm_num)

private lemma theta_psA : IsPolyTheta psA 0 18 16 :=
  (((theta_psR.mul theta_psKhered).div theta_psP).congr
    (Eventually.of_forall fun _ => rfl)).congr_exp (by norm_num) (by norm_num) (by norm_num)

private lemma theta_psC1 : IsPolyTheta psC1 0 25 23 :=
  ((((theta_psA.const_mul (by norm_num : (0 : ℝ) < 16)).mul theta_psM).mul theta_srest).congr
    (Eventually.of_forall fun _ => rfl)).congr_exp (by norm_num) (by norm_num) (by norm_num)

private lemma theta_psC2 {η₁ : ℝ} (hη₁ : 0 < η₁) : IsPolyTheta (psC2 η₁) 0 35 32 :=
  (((((theta_psA.const_mul (by norm_num : (0 : ℝ) < 19200)).mul theta_psFhyb).mul
      IsPolyTheta.ell).div (theta_psP.const_mul hη₁)).congr
    (Eventually.of_forall fun _ => rfl)).congr_exp (by norm_num) (by norm_num) (by norm_num)

private lemma theta_psC3 {η₁ : ℝ} (hη₁ : 0 < η₁) : IsPolyTheta (psC3 η₁) 0 34 36 :=
  ((((theta_psA.const_mul (by norm_num : (0 : ℝ) < 17)).mul theta_psQs).mul
    (theta_psM0 hη₁)).congr (Eventually.of_forall fun _ => rfl)).congr_exp
    (by norm_num) (by norm_num) (by norm_num)

private lemma theta_psMstar {η₁ : ℝ} (hη₁ : 0 < η₁) : IsPolyTheta (psMstar η₁) 0 60 55 := by
  have hC1C2 : IsPolyTheta (fun n => 20 * psC1 n * psC2 η₁ n) 0 60 55 :=
    ((theta_psC1.const_mul (by norm_num : (0 : ℝ) < 20)).mul (theta_psC2 hη₁)).congr_exp
      (by norm_num) (by norm_num) (by norm_num)
  have h4C3 := (theta_psC3 hη₁).const_mul (by norm_num : (0 : ℝ) < 4)
  have h4C3_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ 4 * psC3 η₁ n := by
    filter_upwards [h4C3.1.eventually_pos] with n hn; exact le_of_lt hn
  have hrhs := hC1C2.add_dom h4C3.2 h4C3_nn (Or.inr ⟨rfl, by norm_num⟩)
  have h := IsPolyTheta.max_dom_right (theta_psM0 hη₁).2 hrhs (Or.inr ⟨rfl, by norm_num⟩)
  exact h.congr (Eventually.of_forall fun n => by simp [psMstar, fpMstar])

private lemma theta_psHbad {η₁ : ℝ} : IsPolyTheta (fun n => (psHbad η₁ n : ℝ)) 1 (-17) (-16) := by
  have hbase : IsPolyTheta (fun n => psP n * psT n / (2 * psKhered n)) 1 (-17) (-16) :=
    ((theta_psP.mul IsPolyTheta.t).div
      (theta_psKhered.const_mul (by norm_num : (0 : ℝ) < 2))).congr_exp
      (by norm_num) (by norm_num) (by norm_num)
  have hge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ psP n * psT n / (2 * psKhered n) :=
    hbase.1.eventually_ge_const (Or.inl (by norm_num)) 2 (by norm_num)
  exact (hbase.floor hge2).congr (Eventually.of_forall fun _ => rfl)

private lemma theta_psR0 {η₁ : ℝ} (hη₁ : 0 < η₁) :
    IsPolyTheta (fun n => (psR0 η₁ n : ℝ)) 1 (-18) (-18) := by
  have hge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ psTroute η₁ n :=
    (theta_psTroute hη₁).1.eventually_ge_const (Or.inl (by norm_num)) 2 (by norm_num)
  exact ((theta_psTroute hη₁).floor hge2).congr (Eventually.of_forall fun _ => rfl)

private lemma theta_beta_rest :
    IsPolyTheta (fun n => ((psM n * sDoubleStar n : ℝ) / (psLmax n : ℝ)))
      (-(1 : ℝ) / 2) ((19 : ℝ) / 2) ((21 : ℝ) / 2) :=
  (((theta_psM.mul theta_sDoubleStar).div theta_psLmax).congr
    (Eventually.of_forall fun _ => rfl)).congr_exp (by norm_num) (by norm_num) (by norm_num)

private lemma theta_bad_pass1 {η₁ : ℝ} (hη₁ : 0 < η₁) :
    IsPolyTheta (fun n => 2 * psC1 n * psM0 η₁ n + psC2 η₁ n + psC3 η₁ n) 0 50 51 := by
  have h1 : IsPolyTheta (fun n => 2 * psC1 n * psM0 η₁ n) 0 50 51 :=
    ((theta_psC1.const_mul (by norm_num : (0 : ℝ) < 2)).mul (theta_psM0 hη₁)).congr_exp
      (by norm_num) (by norm_num) (by norm_num)
  have hC2_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ psC2 η₁ n := by
    filter_upwards [(theta_psC2 hη₁).1.eventually_pos] with n hn; exact le_of_lt hn
  have hC3_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ psC3 η₁ n := by
    filter_upwards [(theta_psC3 hη₁).1.eventually_pos] with n hn; exact le_of_lt hn
  have h12 := h1.add_dom (theta_psC2 hη₁).2 hC2_nn (Or.inr ⟨rfl, by norm_num⟩)
  exact h12.add_dom (theta_psC3 hη₁).2 hC3_nn (Or.inr ⟨rfl, by norm_num⟩)

private lemma theta_fpScaleReal_two {η₁ : ℝ} (hη₁ : 0 < η₁) :
    IsPolyTheta
      (fun n => fpScaleReal (psT n) (psM0 η₁ n) (psC1 n) (psC2 η₁ n) (psC3 η₁ n) 2)
      ((3 : ℝ) / 4) (-25) (-23) :=
  ((((((theta_psC2 hη₁).div (theta_psC1.mul (theta_psMstar hη₁))).sqrt).mul
      (IsPolyTheta.t.rpow (r := (3 : ℝ) / 4) (by norm_num)))).congr
    (Eventually.of_forall fun n => by
      unfold fpScaleReal psMstar
      have hexp : (fpAlpha (2 - 1) - 1) / 2 = (3 : ℝ) / 4 := by
        simp [fpAlpha_one]; norm_num
      rw [hexp])).congr_exp (by norm_num) (by norm_num) (by norm_num)

end Table1Orders

/-! ## 4. Bundled Parameter Validity Structure -/

/-- Bundled finite and asymptotic parameter validity inequalities for Table 1 at `(η₁, n)`. -/
structure ParamScheduleValid (η₁ : ℝ) (n : ℕ) : Prop where
  -- 1. Basic order & integer lower bounds
  hn8 : 8 ≤ n
  hEll_gt1 : 1 < psEll n
  hLam_pos : 0 < psLam n
  hk_ge2 : 2 ≤ psK n
  hMlay_ge2 : 2 ≤ psMlay n
  hr_ge7 : 7 ≤ psR n
  hm_ge1 : 1 ≤ psM n
  hLmax_ge1 : 1 ≤ psLmax n
  hLmaxBad_ge1 : 1 ≤ psLmaxBad n
  hsDD_ge1 : 1 ≤ sDoubleStar n
  hsrest_le_sDD : srest (Daux n) ≤ sDoubleStar n
  hP0_pos : 0 < psP0 n
  hA1_pos : 0 < psA1 η₁ n
  hT_pos : 0 < psT n
  hT_le_n : psT n ≤ (n : ℝ)
  hQs_pos : 0 < psQs n
  hQr_pos : 0 < psQr n
  hP_pos : 0 < psP n
  hTroute_pos : 0 < psTroute η₁ n
  hK_pos : 0 < psKhered n
  hM0_pos : 0 < psM0 η₁ n
  hC1_pos : 0 < psC1 n
  hC2_pos : 0 < psC2 η₁ n
  hC3_pos : 0 < psC3 η₁ n
  -- 2. Complete-host, Haxell, and S4 cardinality inequalities
  hm_paper : 1200 * (psK n : ℝ) * (sDoubleStar n : ℝ) * psEll n ≤ (psM n : ℝ)
  h2rho_le_half : 2 * psRho n ≤ 1 / 2
  hStage1_complete : (2 * psM n + 1 : ℝ) ≤ (1 / 2) * psP0 n * (n : ℝ)
  hMid_haxell_margin :
    (2 * sDoubleStar n - 1) *
      Nat.floor (8 * (psM n : ℝ) / (1000 * (sDoubleStar n : ℝ)) + 10 * psEll n) <
    Nat.ceil ((psM n : ℝ) / 4)
  -- 3. Tier-0 Bootstrap Cascade (Lemma 3.2) inequalities
  hTier0_a1t :
    max (100 * ((psF0 n + 1 : ℕ) : ℝ) * (psF n : ℝ)) (12 * (psG n : ℝ)) ≤ psA1 η₁ n * psT n
  hTier0_delta :
    660 * (psG n : ℝ) * ((psF0 n + 1 : ℕ) : ℝ) * (psF n : ℝ) * (2 * psP0 n * (n : ℝ)) /
      (psA1 η₁ n * psT n) ^ 2 ≤
    (1 / 3) * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2
  hBeta_rest : ((psM n * sDoubleStar n : ℝ) / (psLmax n : ℝ)) ≤ 1 / 2
  hHbd_rest :
    (2 * ((psM n * sDoubleStar n : ℝ) / (psLmax n : ℝ))) ^ 5 * (2 * psP0 n * (n : ℝ)) +
      ((1 / 3) * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) *
        (∑ i ∈ Finset.range 5, (2 * ((psM n * sDoubleStar n : ℝ) / (psLmax n : ℝ))) ^ i) ≤
    psM0 η₁ n * (n : ℝ) / (psT n) ^ 2
  hPhase2_rest :
    ((psM n * sDoubleStar n : ℝ) / (psLmax n : ℝ)) ^ 7 *
      (psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) < 1
  hHbd_bad :
    (2 * ((psM n * sDoubleStar n : ℝ) / (psLmaxBad n : ℝ))) ^ (psR n) * (2 * psP0 n * (n : ℝ)) +
      ((1 / 3) * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) *
        (∑ i ∈ Finset.range (psR n), (2 * ((psM n * sDoubleStar n : ℝ) / (psLmaxBad n : ℝ))) ^ i) ≤
    psM0 η₁ n * (n : ℝ) / (psT n) ^ 2
  hPhase2_bad :
    ((psM n * sDoubleStar n : ℝ) / (psLmaxBad n : ℝ)) ^ (psR n) * (n : ℝ) < 1
  -- 4. Hybrid pass (Lemma 4.3) and Proposition 4.4 inequalities
  hPt_ge_160fhyb : 160 * (psFhyb n : ℝ) ≤ psP n * psT n
  hTroute_ge_80fhyb : 80 * (psFhyb n : ℝ) ≤ psTroute η₁ n
  ht_ge_120ell_sq : (120 * psEll n) ^ 2 ≤ psT n
  hM_init : 2 * psC1 n * psM0 η₁ n + psC2 η₁ n + psC3 η₁ n ≤ psMstar η₁ n
  hx2_ge_120ell :
    120 * psEll n ≤ fpScaleReal (psT n) (psM0 η₁ n) (psC1 n) (psC2 η₁ n) (psC3 η₁ n) 2
  hExtra_absorb :
    80 * psEll n + 160 * (psFhyb n : ℝ) ≤ psQs n * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2
  -- 5. Stage 3 & Theorem 1.1 eqs. (9)-(10) margins
  hHbad_ge4 : 4 ≤ psHbad η₁ n
  hR0_ge4 : 4 ≤ psR0 η₁ n
  hEq9_link :
    2000 * (2 * Real.exp 1 * psQr n * psMstar η₁ n * (n : ℝ) / (psT n) ^ 3 + 10 * psEll n) ≤
      psTroute η₁ n
  hEq9_budget_qk :
    (2 * Real.exp 1 * psQr n * psMstar η₁ n * (n : ℝ) / (psT n) ^ 3 + 10 * psEll n) *
      ((psHbad η₁ n : ℝ) + 2) ≤
    (1 / 20) * (psHbad η₁ n : ℝ) * (psR0 η₁ n : ℝ)
  hEq10_budget_zbad :
    2 * psQs n * (2 * psC1 n * psM0 η₁ n + psC2 η₁ n + psC3 η₁ n) * (n : ℝ) /
      (psT n) ^ ((5 : ℝ) / 2) + 10 * psEll n ≤
    (1 / 20) * (psHbad η₁ n : ℝ) * (psR0 η₁ n : ℝ)

/-! ## 5. Exact Finite & Asymptotic Proofs of `ParamScheduleValid` -/

section ValidityProof

/-- Exact algebraic verification of `hTier0_delta` (`1320 ≤ 4000 / 3`). -/
private lemma tier0_delta_exact {η₁ : ℝ} {n : ℕ}
    (hη₁ : 0 < η₁) (hP0 : 0 < psP0 n) (hT : 0 < psT n) :
    660 * (psG n : ℝ) * ((psF0 n + 1 : ℕ) : ℝ) * (psF n : ℝ) * (2 * psP0 n * (n : ℝ)) /
      (psA1 η₁ n * psT n) ^ 2 ≤
    (1 / 3) * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2 := by
  have hη₁_ne : η₁ ≠ 0 := ne_of_gt hη₁
  have hP0_ne : psP0 n ≠ 0 := ne_of_gt hP0
  have hT_ne : psT n ≠ 0 := ne_of_gt hT
  have hnum_nn : 0 ≤ (psG n : ℝ) * ((psF0 n + 1 : ℕ) : ℝ) * (psF n : ℝ) * (n : ℝ) := by
    positivity
  have hden_pos : 0 < η₁ ^ 2 * (psP0 n) ^ 3 * (psT n) ^ 2 := by positivity
  have hlhs :
      660 * (psG n : ℝ) * ((psF0 n + 1 : ℕ) : ℝ) * (psF n : ℝ) * (2 * psP0 n * (n : ℝ)) /
        (psA1 η₁ n * psT n) ^ 2 =
      1320 * ((psG n : ℝ) * ((psF0 n + 1 : ℕ) : ℝ) * (psF n : ℝ) * (n : ℝ)) /
        (η₁ ^ 2 * (psP0 n) ^ 3 * (psT n) ^ 2) := by
    unfold psA1
    field_simp [hη₁_ne, hP0_ne, hT_ne]
    ring
  have hrhs :
      (1 / 3) * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2 =
      (4000 / 3 : ℝ) * ((psG n : ℝ) * ((psF0 n + 1 : ℕ) : ℝ) * (psF n : ℝ) * (n : ℝ)) /
        (η₁ ^ 2 * (psP0 n) ^ 3 * (psT n) ^ 2) := by
    unfold psM0
    field_simp [hη₁_ne, hP0_ne, hT_ne]
  rw [hlhs, hrhs]
  apply div_le_div_of_nonneg_right _ (le_of_lt hden_pos)
  nlinarith

/-- Finite Haxell margin for middle pre-absorption, deduced from `haxell_margin_bad_of_paper_bounds`. -/
private lemma mid_haxell_margin_of_bounds {n : ℕ}
    (hsDD : 1 ≤ sDoubleStar n) (hk : 2 ≤ psK n) (hEll : 0 < psEll n) :
    (2 * sDoubleStar n - 1) *
      Nat.floor (8 * (psM n : ℝ) / (1000 * (sDoubleStar n : ℝ)) + 10 * psEll n) <
    Nat.ceil ((psM n : ℝ) / 4) := by
  have harg_nn : 0 ≤ 8 * (psM n : ℝ) / (1000 * (sDoubleStar n : ℝ)) + 10 * psEll n := by
    positivity
  have hL :
      (Nat.floor (8 * (psM n : ℝ) / (1000 * (sDoubleStar n : ℝ)) + 10 * psEll n) : ℝ) ≤
      16 * (psM n : ℝ) / (1000 * (sDoubleStar n : ℝ)) + 21 * psEll n := by
    have hfl := Nat.floor_le harg_nn
    have hfrac_nn : 0 ≤ (psM n : ℝ) / (1000 * (sDoubleStar n : ℝ)) := by positivity
    have h8 : 8 * (psM n : ℝ) / (1000 * (sDoubleStar n : ℝ)) ≤
        16 * (psM n : ℝ) / (1000 * (sDoubleStar n : ℝ)) := by
      have : 8 * ((psM n : ℝ) / (1000 * (sDoubleStar n : ℝ))) ≤
          16 * ((psM n : ℝ) / (1000 * (sDoubleStar n : ℝ))) := by linarith
      simpa only [mul_div_assoc] using this
    linarith
  exact haxell_margin_bad_of_paper_bounds hsDD hk hEll (Nat.le_ceil _) hL (Nat.le_ceil _)

/-- Geometric-series bound `∑_{i < k} (1/2)^i ≤ 2`. -/
private lemma geom_sum_half_le_two (k : ℕ) :
    (∑ i ∈ Finset.range k, ((1 : ℝ) / 2) ^ i) ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ k := by positivity
  have heq : (((1 : ℝ) / 2) ^ k - 1) / ((1 : ℝ) / 2 - 1) = 2 - 2 * ((1 : ℝ) / 2) ^ k := by ring
  linarith

/-- Lower bound `n² ≤ 2^{psR n}` from `psR n = ⌈2 log₂ n⌉`. -/
private lemma sq_le_two_pow_psR {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ 2) ≤ (2 : ℝ) ^ (psR n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hceil : 2 * Real.logb 2 (n : ℝ) ≤ (psR n : ℝ) := Nat.le_ceil _
  have hrpow : (2 : ℝ) ^ (2 * Real.logb 2 (n : ℝ)) ≤ (2 : ℝ) ^ (psR n : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
  have hlhs : (2 : ℝ) ^ (2 * Real.logb 2 (n : ℝ)) = (n : ℝ) ^ 2 := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
    norm_cast
  rw [hlhs, Real.rpow_natCast] at hrpow
  exact hrpow

/-- Exact algebraic deduction of `hEq9_budget_qk` from `hEq9_link`, `hHbad_ge4`, `hR0_ge4`. -/
private lemma eq9_budget_qk_of_eq9_link {η₁ : ℝ} {n : ℕ}
    (hHbad : 4 ≤ psHbad η₁ n) (hR0 : 4 ≤ psR0 η₁ n)
    (hlink :
      2000 * (2 * Real.exp 1 * psQr n * psMstar η₁ n * (n : ℝ) / (psT n) ^ 3 + 10 * psEll n) ≤
        psTroute η₁ n) :
    (2 * Real.exp 1 * psQr n * psMstar η₁ n * (n : ℝ) / (psT n) ^ 3 + 10 * psEll n) *
      ((psHbad η₁ n : ℝ) + 2) ≤
    (1 / 20) * (psHbad η₁ n : ℝ) * (psR0 η₁ n : ℝ) := by
  set Q : ℝ := 2 * Real.exp 1 * psQr n * psMstar η₁ n * (n : ℝ) / (psT n) ^ 3 + 10 * psEll n
  have hHbadR : (4 : ℝ) ≤ (psHbad η₁ n : ℝ) := by exact_mod_cast hHbad
  have hR0R : (4 : ℝ) ≤ (psR0 η₁ n : ℝ) := by exact_mod_cast hR0
  have hTr_lt : psTroute η₁ n < (psR0 η₁ n : ℝ) + 1 := Nat.lt_floor_add_one (psTroute η₁ n)
  have hQ_le : Q ≤ (psR0 η₁ n : ℝ) / 1000 := by linarith
  have hH_le : (psHbad η₁ n : ℝ) + 2 ≤ 2 * (psHbad η₁ n : ℝ) := by linarith
  nlinarith

private lemma eventually_basic_bounds :
    ∀ᶠ n : ℕ in atTop,
      8 ≤ n ∧ 1 < psEll n ∧ 0 < psLam n ∧
      2 ≤ psK n ∧ 2 ≤ psMlay n ∧ 7 ≤ psR n ∧
      1 ≤ psM n ∧ 1 ≤ psLmax n ∧ 1 ≤ Dprime n ∧ 1 ≤ Daux n ∧
      psT n ≤ (n : ℝ) ∧ 2 * psRho n ≤ 1 / 2 ∧
      (2 * psM n + 1 : ℝ) ≤ (1 / 2) * psP0 n * (n : ℝ) := by
  have hk2 : ∀ᶠ n : ℕ in atTop, 2 ≤ psK n := by
    filter_upwards [eventually_ell_gt_one,
      tendsto_psLam_atTop.eventually (eventually_ge_atTop (2 : ℝ))] with n hEll hLam
    have hlogb : (2 : ℝ) ≤ Real.logb 2 (psEll n) :=
      le_trans hLam (by simpa [psLam] using log_le_logb_two (le_of_lt hEll))
    have hceil : (2 : ℝ) ≤ (psK n : ℝ) := le_trans hlogb (Nat.le_ceil _)
    exact_mod_cast hceil
  have hMlay2 : ∀ᶠ n : ℕ in atTop, 2 ≤ psMlay n := by
    have h := theta_psMlay.1.eventually_ge_const (Or.inr ⟨rfl, by norm_num⟩) 2 (by norm_num)
    filter_upwards [h] with n hn; exact_mod_cast hn
  have hr7 : ∀ᶠ n : ℕ in atTop, 7 ≤ psR n := by
    have h := theta_psR.1.eventually_ge_const (Or.inr ⟨rfl, by norm_num⟩) 7 (by norm_num)
    filter_upwards [h] with n hn; exact_mod_cast hn
  have hm1 : ∀ᶠ n : ℕ in atTop, 1 ≤ psM n := by
    have h := theta_psM.1.eventually_ge_const (Or.inr ⟨rfl, by norm_num⟩) 1 zero_le_one
    filter_upwards [h] with n hn; exact_mod_cast hn
  have hLmax1 : ∀ᶠ n : ℕ in atTop, 1 ≤ psLmax n := by
    have h := theta_psLmax.1.eventually_ge_const (Or.inl (by norm_num)) 1 zero_le_one
    filter_upwards [h] with n hn; exact_mod_cast hn
  have hDp1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Dprime n := by
    have h := theta_Dprime.1.eventually_ge_const (Or.inr ⟨rfl, by norm_num⟩) 1 zero_le_one
    filter_upwards [h] with n hn; exact_mod_cast hn
  have hDa1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Daux n := by
    have h := theta_Daux.1.eventually_ge_const (Or.inr ⟨rfl, by norm_num⟩) 1 zero_le_one
    filter_upwards [h] with n hn; exact_mod_cast hn
  have hT_le_n : ∀ᶠ n : ℕ in atTop, psT n ≤ (n : ℝ) := by
    have h := IsPolyTheta.t.2.eventually_mul_le IsPolyTheta.natCast.1
      (Or.inl (by norm_num)) 1 zero_le_one
    filter_upwards [h] with n hn; simpa using hn
  have h2rho : ∀ᶠ n : ℕ in atTop, 2 * psRho n ≤ 1 / 2 := by
    have h := theta_psRho.2.eventually_mul_le IsPolyTheta.one.1
      (Or.inl (by norm_num)) 4 (by norm_num)
    filter_upwards [h] with n hn; linarith
  have hStage1 : ∀ᶠ n : ℕ in atTop, (2 * psM n + 1 : ℝ) ≤ (1 / 2) * psP0 n * (n : ℝ) := by
    have hlhs : IsPolyTheta (fun n => (2 * psM n + 1 : ℝ)) 0 5 5 :=
      (theta_psM.const_mul (by norm_num : (0 : ℝ) < 2)).add_dom IsPolyTheta.one.2
        (Eventually.of_forall fun _ => zero_le_one) (Or.inr ⟨rfl, by norm_num⟩)
    have hrhs := theta_psP0.mul IsPolyTheta.natCast
    have h := hlhs.2.eventually_mul_le hrhs.1 (Or.inl (by norm_num)) 2 (by norm_num)
    filter_upwards [h] with n hn; linarith
  filter_upwards [eventually_ge_atTop 8, eventually_ell_gt_one, eventually_lam_gt_one,
    hk2, hMlay2, hr7, hm1, hLmax1, hDp1, hDa1, hT_le_n, h2rho, hStage1] with
    n hn8 hEll hLam hk hMl hr hm hLm hDp hDa hTn hrho hS1
  exact ⟨hn8, hEll, by linarith, hk, hMl, hr, hm, hLm, hDp, hDa, hTn, hrho, hS1⟩

private lemma eventually_tier0_bounds {η₁ : ℝ} (hη₁ : 0 < η₁) :
    ∀ᶠ n : ℕ in atTop,
      max (100 * ((psF0 n + 1 : ℕ) : ℝ) * (psF n : ℝ)) (12 * (psG n : ℝ)) ≤ psA1 η₁ n * psT n ∧
      ((psM n * sDoubleStar n : ℝ) / (psLmax n : ℝ)) ≤ 1 / 2 ∧
      (2 * ((psM n * sDoubleStar n : ℝ) / (psLmax n : ℝ))) ^ 5 * (2 * psP0 n * (n : ℝ)) +
        ((1 / 3) * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) *
          (∑ i ∈ Finset.range 5, (2 * ((psM n * sDoubleStar n : ℝ) / (psLmax n : ℝ))) ^ i) ≤
        psM0 η₁ n * (n : ℝ) / (psT n) ^ 2 ∧
      ((psM n * sDoubleStar n : ℝ) / (psLmax n : ℝ)) ^ 7 *
        (psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) < 1 ∧
      (2 * ((psM n * sDoubleStar n : ℝ) / (psLmaxBad n : ℝ))) ^ (psR n) * (2 * psP0 n * (n : ℝ)) +
        ((1 / 3) * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) *
          (∑ i ∈ Finset.range (psR n),
            (2 * ((psM n * sDoubleStar n : ℝ) / (psLmaxBad n : ℝ))) ^ i) ≤
        psM0 η₁ n * (n : ℝ) / (psT n) ^ 2 ∧
      ((psM n * sDoubleStar n : ℝ) / (psLmaxBad n : ℝ)) ^ (psR n) * (n : ℝ) < 1 := by
  have ha1t := (theta_psA1 hη₁).mul IsPolyTheta.t
  have h100 : ∀ᶠ n : ℕ in atTop, 100 * ((psF0 n + 1 : ℕ) : ℝ) * (psF n : ℝ) ≤ psA1 η₁ n * psT n := by
    have hlhs := (theta_psF0_add_one.const_mul (by norm_num : (0 : ℝ) < 100)).mul theta_psF
    have h := hlhs.2.eventually_mul_le ha1t.1 (Or.inl (by norm_num)) 1 zero_le_one
    filter_upwards [h] with n hn; simpa using hn
  have h12 : ∀ᶠ n : ℕ in atTop, 12 * (psG n : ℝ) ≤ psA1 η₁ n * psT n := by
    have hlhs := theta_psG.const_mul (by norm_num : (0 : ℝ) < 12)
    have h := hlhs.2.eventually_mul_le ha1t.1 (Or.inl (by norm_num)) 1 zero_le_one
    filter_upwards [h] with n hn; simpa using hn
  have hbeta_quarter :
      ∀ᶠ n : ℕ in atTop, ((psM n * sDoubleStar n : ℝ) / (psLmax n : ℝ)) ≤ 1 / 4 := by
    have h := theta_beta_rest.2.eventually_mul_le IsPolyTheta.one.1
      (Or.inl (by norm_num)) 4 (by norm_num)
    filter_upwards [h] with n hn; linarith
  have hM0nt2 : IsPolyTheta (fun n => psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) ((5 : ℝ) / 2) (-56) 28 :=
    (((theta_psM0 hη₁).mul IsPolyTheta.natCast).div (IsPolyTheta.t.pow 2)).congr_exp
      (by norm_num) (by norm_num) (by norm_num)
  have hterm5 :
      ∀ᶠ n : ℕ in atTop,
        (2 * ((psM n * sDoubleStar n : ℝ) / (psLmax n : ℝ))) ^ 5 * (2 * psP0 n * (n : ℝ)) ≤
          (1 / 3) * (psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) := by
    have hlhs := ((theta_beta_rest.const_mul (by norm_num : (0 : ℝ) < 2)).pow 5).mul
      ((theta_psP0.const_mul (by norm_num : (0 : ℝ) < 2)).mul IsPolyTheta.natCast)
    have h := hlhs.2.eventually_mul_le hM0nt2.1 (Or.inl (by norm_num)) 3 (by norm_num)
    filter_upwards [h] with n hn; linarith
  have hphase2_rest :
      ∀ᶠ n : ℕ in atTop,
        ((psM n * sDoubleStar n : ℝ) / (psLmax n : ℝ)) ^ 7 *
          (psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) < 1 := by
    have hlhs := (theta_beta_rest.pow 7).mul hM0nt2
    exact hlhs.2.eventually_lt IsPolyTheta.one.1 (Or.inl (by norm_num))
  have hbad_dom :
      ∀ᶠ n : ℕ in atTop, 2 / (n : ℝ) ≤ (1 / 3) * (psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) := by
    have hlhs := (IsPolyTheta.one.const_mul (by norm_num : (0 : ℝ) < 2)).div IsPolyTheta.natCast
    have h := hlhs.2.eventually_mul_le hM0nt2.1 (Or.inl (by norm_num)) 3 (by norm_num)
    filter_upwards [h] with n hn
    have heq : (2 * (1 : ℝ) / (n : ℝ)) = 2 / (n : ℝ) := by ring
    rw [heq] at hn
    linarith
  have hm_pos : ∀ᶠ n : ℕ in atTop, 0 < (psM n : ℝ) := theta_psM.1.eventually_pos
  have hsDD_pos : ∀ᶠ n : ℕ in atTop, 0 < (sDoubleStar n : ℝ) := theta_sDoubleStar.1.eventually_pos
  have hM0nt2_pos : ∀ᶠ n : ℕ in atTop, 0 < psM0 η₁ n * (n : ℝ) / (psT n) ^ 2 :=
    hM0nt2.1.eventually_pos
  have hP0_le1 : ∀ᶠ n : ℕ in atTop, psP0 n ≤ 1 := by
    filter_upwards with n
    unfold psP0
    have hpos : (0 : ℝ) < (psK n : ℝ) + 3 := by positivity
    rw [div_le_one hpos]
    have hkn : (0 : ℝ) ≤ (psK n : ℝ) := Nat.cast_nonneg _
    linarith
  filter_upwards [eventually_ge_atTop 2, h100, h12, hbeta_quarter, hterm5, hphase2_rest,
    hbad_dom, hm_pos, hsDD_pos, hM0nt2_pos, hP0_le1] with
    n hn2 h100n h12n hbq ht5 hp2r hbd hmp hsDDp hM0p hP01
  have hbeta_nn : 0 ≤ ((psM n * sDoubleStar n : ℝ) / (psLmax n : ℝ)) := by positivity
  have hsum5 :
      (∑ i ∈ Finset.range 5, (2 * ((psM n * sDoubleStar n : ℝ) / (psLmax n : ℝ))) ^ i) ≤ 2 := by
    calc ∑ i ∈ Finset.range 5, (2 * ((psM n * sDoubleStar n : ℝ) / (psLmax n : ℝ))) ^ i
        ≤ ∑ i ∈ Finset.range 5, ((1 : ℝ) / 2) ^ i := by
          apply Finset.sum_le_sum
          intro i _
          exact pow_le_pow_left₀ (by positivity) (by linarith) i
      _ ≤ 2 := geom_sum_half_le_two 5
  have hbad_ratio : ((psM n * sDoubleStar n : ℝ) / (psLmaxBad n : ℝ)) = 1 / 4 := by
    unfold psLmaxBad
    push_cast
    have h1 : (psM n : ℝ) ≠ 0 := ne_of_gt hmp
    have h2 : (sDoubleStar n : ℝ) ≠ 0 := ne_of_gt hsDDp
    field_simp [h1, h2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2r : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (psR n) := sq_le_two_pow_psR (by omega)
  have hhalf_r : ((1 : ℝ) / 2) ^ (psR n) ≤ 1 / (n : ℝ) ^ 2 := by
    rw [one_div_pow, one_div, one_div]
    exact inv_anti₀ (by positivity) h2r
  have hHbd_bad :
      (2 * ((psM n * sDoubleStar n : ℝ) / (psLmaxBad n : ℝ))) ^ (psR n) * (2 * psP0 n * (n : ℝ)) +
        ((1 / 3) * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) *
          (∑ i ∈ Finset.range (psR n),
            (2 * ((psM n * sDoubleStar n : ℝ) / (psLmaxBad n : ℝ))) ^ i) ≤
      psM0 η₁ n * (n : ℝ) / (psT n) ^ 2 := by
    rw [hbad_ratio]
    have h24 : (2 : ℝ) * (1 / 4) = 1 / 2 := by norm_num
    rw [h24]
    have hsumr := geom_sum_half_le_two (psR n)
    have hfirst : ((1 : ℝ) / 2) ^ (psR n) * (2 * psP0 n * (n : ℝ)) ≤ 2 / (n : ℝ) := by
      have hP0_nn : 0 ≤ psP0 n := by unfold psP0; positivity
      calc ((1 : ℝ) / 2) ^ (psR n) * (2 * psP0 n * (n : ℝ))
          ≤ (1 / (n : ℝ) ^ 2) * (2 * 1 * (n : ℝ)) := by
            apply mul_le_mul hhalf_r (by nlinarith) (by positivity) (by positivity)
        _ = 2 / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
    have hcoeff_eq :
        (1 / 3) * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2 =
        (1 / 3) * (psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) := by ring
    nlinarith
  have hPhase2_bad :
      ((psM n * sDoubleStar n : ℝ) / (psLmaxBad n : ℝ)) ^ (psR n) * (n : ℝ) < 1 := by
    rw [hbad_ratio]
    have hq : ((1 : ℝ) / 4) ^ (psR n) = (((1 : ℝ) / 2) ^ (psR n)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hq]
    have hsq : (((1 : ℝ) / 2) ^ (psR n)) ^ 2 ≤ (1 / (n : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf_r 2
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlt : (1 / (n : ℝ) ^ 2) ^ 2 * (n : ℝ) < 1 := by
      have heq : (1 / (n : ℝ) ^ 2) ^ 2 * (n : ℝ) = 1 / (n : ℝ) ^ 3 := by
        field_simp [ne_of_gt hn_pos]
      rw [heq, div_lt_one (by positivity)]
      nlinarith
    calc (((1 : ℝ) / 2) ^ (psR n)) ^ 2 * (n : ℝ)
        ≤ (1 / (n : ℝ) ^ 2) ^ 2 * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hsq (le_of_lt hn_pos)
      _ < 1 := hlt
  have hHbd_rest :
      (2 * ((psM n * sDoubleStar n : ℝ) / (psLmax n : ℝ))) ^ 5 * (2 * psP0 n * (n : ℝ)) +
        ((1 / 3) * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) *
          (∑ i ∈ Finset.range 5, (2 * ((psM n * sDoubleStar n : ℝ) / (psLmax n : ℝ))) ^ i) ≤
      psM0 η₁ n * (n : ℝ) / (psT n) ^ 2 := by
    have hcoeff_eq :
        (1 / 3) * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2 =
        (1 / 3) * (psM0 η₁ n * (n : ℝ) / (psT n) ^ 2) := by ring
    nlinarith
  exact ⟨max_le h100n h12n, by linarith, hHbd_rest, hp2r, hHbd_bad, hPhase2_bad⟩

private lemma eventually_hybrid_and_stage3_bounds {η₁ : ℝ} (hη₁ : 0 < η₁) :
    ∀ᶠ n : ℕ in atTop,
      160 * (psFhyb n : ℝ) ≤ psP n * psT n ∧
      80 * (psFhyb n : ℝ) ≤ psTroute η₁ n ∧
      (120 * psEll n) ^ 2 ≤ psT n ∧
      2 * psC1 n * psM0 η₁ n + psC2 η₁ n + psC3 η₁ n ≤ psMstar η₁ n ∧
      120 * psEll n ≤ fpScaleReal (psT n) (psM0 η₁ n) (psC1 n) (psC2 η₁ n) (psC3 η₁ n) 2 ∧
      80 * psEll n + 160 * (psFhyb n : ℝ) ≤ psQs n * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2 ∧
      4 ≤ psHbad η₁ n ∧
      4 ≤ psR0 η₁ n ∧
      2000 * (2 * Real.exp 1 * psQr n * psMstar η₁ n * (n : ℝ) / (psT n) ^ 3 + 10 * psEll n) ≤
        psTroute η₁ n ∧
      2 * psQs n * (2 * psC1 n * psM0 η₁ n + psC2 η₁ n + psC3 η₁ n) * (n : ℝ) /
        (psT n) ^ ((5 : ℝ) / 2) + 10 * psEll n ≤
      (1 / 20) * (psHbad η₁ n : ℝ) * (psR0 η₁ n : ℝ) := by
  have hPt : ∀ᶠ n : ℕ in atTop, 160 * (psFhyb n : ℝ) ≤ psP n * psT n := by
    have hrhs := theta_psP.mul IsPolyTheta.t
    exact theta_psFhyb.2.eventually_mul_le hrhs.1 (Or.inl (by norm_num)) 160 (by norm_num)
  have hTr : ∀ᶠ n : ℕ in atTop, 80 * (psFhyb n : ℝ) ≤ psTroute η₁ n :=
    theta_psFhyb.2.eventually_mul_le (theta_psTroute hη₁).1 (Or.inl (by norm_num)) 80 (by norm_num)
  have h120sq : ∀ᶠ n : ℕ in atTop, (120 * psEll n) ^ 2 ≤ psT n := by
    have hlhs := (IsPolyTheta.ell.const_mul (by norm_num : (0 : ℝ) < 120)).pow 2
    have h := hlhs.2.eventually_mul_le IsPolyTheta.t.1 (Or.inl (by norm_num)) 1 zero_le_one
    filter_upwards [h] with n hn; simpa using hn
  have hMinit : ∀ᶠ n : ℕ in atTop,
      2 * psC1 n * psM0 η₁ n + psC2 η₁ n + psC3 η₁ n ≤ psMstar η₁ n := by
    have h := (theta_bad_pass1 hη₁).2.eventually_mul_le (theta_psMstar hη₁).1
      (Or.inr ⟨rfl, by norm_num⟩) 1 zero_le_one
    filter_upwards [h] with n hn; simpa using hn
  have hx2 : ∀ᶠ n : ℕ in atTop,
      120 * psEll n ≤ fpScaleReal (psT n) (psM0 η₁ n) (psC1 n) (psC2 η₁ n) (psC3 η₁ n) 2 :=
    IsPolyTheta.ell.2.eventually_mul_le (theta_fpScaleReal_two hη₁).1
      (Or.inl (by norm_num)) 120 (by norm_num)
  have hExtra : ∀ᶠ n : ℕ in atTop,
      80 * psEll n + 160 * (psFhyb n : ℝ) ≤ psQs n * psM0 η₁ n * (n : ℝ) / (psT n) ^ 2 := by
    have hlhs : IsPolyTheta (fun n => 80 * psEll n + 160 * (psFhyb n : ℝ)) 0 7 7 :=
      ((theta_psFhyb.const_mul (by norm_num : (0 : ℝ) < 160)).add_dom
        (IsPolyTheta.ell.const_mul (by norm_num : (0 : ℝ) < 80)).2
        (by filter_upwards [eventually_ell_gt_one] with n hEll; linarith)
        (Or.inr ⟨rfl, by norm_num⟩)).congr (Eventually.of_forall fun n => by ring)
    have hrhs := ((theta_psQs.mul (theta_psM0 hη₁)).mul IsPolyTheta.natCast).div
      (IsPolyTheta.t.pow 2)
    have h := hlhs.2.eventually_mul_le hrhs.1 (Or.inl (by norm_num)) 1 zero_le_one
    filter_upwards [h] with n hn; simpa using hn
  have hHbad4 : ∀ᶠ n : ℕ in atTop, 4 ≤ psHbad η₁ n := by
    have h := (theta_psHbad (η₁ := η₁)).1.eventually_ge_const (Or.inl (by norm_num)) 4 (by norm_num)
    filter_upwards [h] with n hn; exact_mod_cast hn
  have hR04 : ∀ᶠ n : ℕ in atTop, 4 ≤ psR0 η₁ n := by
    have h := (theta_psR0 hη₁).1.eventually_ge_const (Or.inl (by norm_num)) 4 (by norm_num)
    filter_upwards [h] with n hn; exact_mod_cast hn
  -- Eq. (9): `2000 * (2 e q_R M_* n / t^3 + 10 ℓ) ≤ T_route`
  -- Exact exponents: `q_R M_* n / t^3 = Θ(t^1 * ℓ^{-39/2} * λ^{113/2})` vs `T_route = Θ(t^1 * ℓ^{-18} * λ^{-18})`,
  -- giving `ℓ^{-3/2} * λ^{149/2} → 0`!
  have hEq9_term1 :
      ∀ᶠ n : ℕ in atTop,
        4000 * (2 * Real.exp 1 * psQr n * psMstar η₁ n * (n : ℝ) / (psT n) ^ 3) ≤ psTroute η₁ n := by
    have hterm := (((theta_psQr.const_mul (by positivity : 0 < 2 * Real.exp 1)).mul
      (theta_psMstar hη₁)).mul IsPolyTheta.natCast).div (IsPolyTheta.t.pow 3)
    exact hterm.2.eventually_mul_le (theta_psTroute hη₁).1
      (Or.inr ⟨by norm_num, by norm_num⟩) 4000 (by norm_num)
  have hEq9_term2 : ∀ᶠ n : ℕ in atTop, 40000 * psEll n ≤ psTroute η₁ n :=
    IsPolyTheta.ell.2.eventually_mul_le (theta_psTroute hη₁).1
      (Or.inl (by norm_num)) 40000 (by norm_num)
  -- Eq. (10): `2 q_s (2 C₁ M₀ + C₂ + C₃) n / t^{5/2} + 10 ℓ ≤ (1/20) h_bad r₀`
  -- Exact exponents: `q_s (2 C₁ M₀ + C₂ + C₃) n / t^{5/2} = Θ(t^2 * ℓ^{-40} * λ^{43})`
  -- vs `h_bad r₀ = Θ(t^2 * ℓ^{-35} * λ^{-34})`, giving `ℓ^{-5} * λ^{77} → 0`!
  have hHbadR0 : IsPolyTheta (fun n => (psHbad η₁ n : ℝ) * (psR0 η₁ n : ℝ)) 2 (-35) (-34) :=
    ((theta_psHbad (η₁ := η₁)).mul (theta_psR0 hη₁)).congr_exp
      (by norm_num) (by norm_num) (by norm_num)
  have hEq10_term1 :
      ∀ᶠ n : ℕ in atTop,
        40 * (2 * psQs n * (2 * psC1 n * psM0 η₁ n + psC2 η₁ n + psC3 η₁ n) * (n : ℝ) /
          (psT n) ^ ((5 : ℝ) / 2)) ≤ (psHbad η₁ n : ℝ) * (psR0 η₁ n : ℝ) := by
    have hterm := (((theta_psQs.const_mul (by norm_num : (0 : ℝ) < 2)).mul
      (theta_bad_pass1 hη₁)).mul IsPolyTheta.natCast).div
      (IsPolyTheta.t.rpow (r := (5 : ℝ) / 2) (by norm_num))
    exact hterm.2.eventually_mul_le hHbadR0.1 (Or.inr ⟨by norm_num, by norm_num⟩) 40 (by norm_num)
  have hEq10_term2 :
      ∀ᶠ n : ℕ in atTop, 400 * psEll n ≤ (psHbad η₁ n : ℝ) * (psR0 η₁ n : ℝ) :=
    IsPolyTheta.ell.2.eventually_mul_le hHbadR0.1 (Or.inl (by norm_num)) 400 (by norm_num)
  filter_upwards [hPt, hTr, h120sq, hMinit, hx2, hExtra, hHbad4, hR04,
    hEq9_term1, hEq9_term2, hEq10_term1, hEq10_term2] with
    n h1 h2 h3 h4 h5 h6 h7 h8 h9a h9b h10a h10b
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by linarith, by linarith⟩

/-- **Main Parameter Validity Theorem (Table 1):**
For any `η₁ ∈ (0, 1]`, there exists a threshold `n₀ ≥ 8` such that every `n ≥ n₀`
satisfies all finite and asymptotic inequalities in `ParamScheduleValid η₁ n`. -/
theorem exists_param_schedule_valid {η₁ : ℝ} (hη₁_pos : 0 < η₁) (hη₁_le : η₁ ≤ 1) :
    ∃ n₀ : ℕ, 8 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ParamScheduleValid η₁ n := by
  have _ := hη₁_le
  have hall : ∀ᶠ n : ℕ in atTop, ParamScheduleValid η₁ n := by
    filter_upwards [eventually_basic_bounds, eventually_tier0_bounds hη₁_pos,
      eventually_hybrid_and_stage3_bounds hη₁_pos] with n hB hT0 hHS
    rcases hB with ⟨hn8, hEll, hLam, hk2, hMlay2, hr7, hm1, hLmax1, hDp1, hDa1,
      hT_le_n, h2rho, hStage1⟩
    rcases hT0 with ⟨hTier0_a1t, hBeta_rest, hHbd_rest, hPhase2_rest, hHbd_bad, hPhase2_bad⟩
    rcases hHS with ⟨hPt, hTr, h120sq, hMinit, hx2, hExtra, hHbad4, hR04, hEq9_link, hEq10⟩
    have hsDD_ge1 : 1 ≤ sDoubleStar n := by
      unfold sDoubleStar
      exact Nat.mul_pos (pow_pos (by omega) 2) (pow_pos (by omega) 2)
    have hsrest_le_sDD : srest (Daux n) ≤ sDoubleStar n := by
      unfold srest sDoubleStar
      exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2)
    have hLmaxBad_ge1 : 1 ≤ psLmaxBad n := by
      unfold psLmaxBad
      exact Nat.mul_pos (Nat.mul_pos (by omega) hm1) hsDD_ge1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hEll_pos : 0 < psEll n := by linarith
    have hP0_pos : 0 < psP0 n := by unfold psP0; positivity
    have hA1_pos : 0 < psA1 η₁ n := by unfold psA1; positivity
    have hT_pos : 0 < psT n := by unfold psT; positivity
    have hR_pos : (0 : ℝ) < (psR n : ℝ) := by exact_mod_cast (by omega : 0 < psR n)
    have hsDD_pos : (0 : ℝ) < (sDoubleStar n : ℝ) := by exact_mod_cast (by omega : 0 < sDoubleStar n)
    have hQs_pos : 0 < psQs n := by unfold psQs; positivity
    have hMlay_pos : (0 : ℝ) < (psMlay n : ℝ) := by exact_mod_cast (by omega : 0 < psMlay n)
    have hPsmall_pos : 0 < psPsmall n := by unfold psPsmall; exact Real.sqrt_pos.mpr (by positivity)
    have hRho_pos : 0 < psRho n := by unfold psRho; positivity
    have hQr_pos : 0 < psQr n := by unfold psQr; positivity
    have hP_pos : 0 < psP n := by unfold psP; positivity
    have hTroute_pos : 0 < psTroute η₁ n := by unfold psTroute; positivity
    have hM_pos : (0 : ℝ) < (psM n : ℝ) := by exact_mod_cast (by omega : 0 < psM n)
    have hsStar_pos : (0 : ℝ) < (sStarPrime n : ℝ) := by
      unfold sStarPrime s0; positivity
    have hG_pos : (0 : ℝ) < (psG n : ℝ) := by unfold psG; push_cast; positivity
    have hF_pos : (0 : ℝ) < (psF n : ℝ) := by unfold psF; push_cast; positivity
    have hK_pos : 0 < psKhered n := by unfold psKhered; positivity
    have hA_pos : 0 < psA n := by unfold psA; positivity
    have hM0_pos : 0 < psM0 η₁ n := by unfold psM0; positivity
    have hsrest_pos : (0 : ℝ) < (srest (Daux n) : ℝ) := by
      unfold srest
      have : 0 < Daux n := by omega
      exact_mod_cast pow_pos this 2
    have hFhyb_pos : (0 : ℝ) < (psFhyb n : ℝ) := by
      unfold psFhyb
      have h1 : 0 < psM n * srest (Daux n) :=
        Nat.mul_pos hm1 (pow_pos (by omega : 0 < Daux n) 2)
      exact_mod_cast Nat.add_pos_left h1 _
    have hC1_pos : 0 < psC1 n := by unfold psC1; positivity
    have hC2_pos : 0 < psC2 η₁ n := by unfold psC2; positivity
    have hC3_pos : 0 < psC3 η₁ n := by unfold psC3; positivity
    exact
      { hn8 := hn8
        hEll_gt1 := hEll
        hLam_pos := hLam
        hk_ge2 := hk2
        hMlay_ge2 := hMlay2
        hr_ge7 := hr7
        hm_ge1 := hm1
        hLmax_ge1 := hLmax1
        hLmaxBad_ge1 := hLmaxBad_ge1
        hsDD_ge1 := hsDD_ge1
        hsrest_le_sDD := hsrest_le_sDD
        hP0_pos := hP0_pos
        hA1_pos := hA1_pos
        hT_pos := hT_pos
        hT_le_n := hT_le_n
        hQs_pos := hQs_pos
        hQr_pos := hQr_pos
        hP_pos := hP_pos
        hTroute_pos := hTroute_pos
        hK_pos := hK_pos
        hM0_pos := hM0_pos
        hC1_pos := hC1_pos
        hC2_pos := hC2_pos
        hC3_pos := hC3_pos
        hm_paper := Nat.le_ceil _
        h2rho_le_half := h2rho
        hStage1_complete := hStage1
        hMid_haxell_margin := mid_haxell_margin_of_bounds hsDD_ge1 hk2 hEll_pos
        hTier0_a1t := hTier0_a1t
        hTier0_delta := tier0_delta_exact hη₁_pos hP0_pos hT_pos
        hBeta_rest := hBeta_rest
        hHbd_rest := hHbd_rest
        hPhase2_rest := hPhase2_rest
        hHbd_bad := hHbd_bad
        hPhase2_bad := hPhase2_bad
        hPt_ge_160fhyb := hPt
        hTroute_ge_80fhyb := hTr
        ht_ge_120ell_sq := h120sq
        hM_init := hMinit
        hx2_ge_120ell := hx2
        hExtra_absorb := hExtra
        hHbad_ge4 := hHbad4
        hR0_ge4 := hR04
        hEq9_link := hEq9_link
        hEq9_budget_qk := eq9_budget_qk_of_eq9_link hHbad4 hR04 hEq9_link
        hEq10_budget_zbad := hEq10 }
  rcases Filter.eventually_atTop.mp hall with ⟨n₀, hn₀⟩
  exact ⟨max 8 n₀, le_max_left 8 n₀, fun n hn => hn₀ n (le_trans (le_max_right 8 n₀) hn)⟩

/-- Threshold choice for Corollary 1.2: since `twoNinthsThreshold n → ∞`, for every `n_main : ℕ`
there exists `n₀ ≥ 3` with `n_main ≤ 2 * twoNinthsThreshold n₀ + 2`. -/
theorem exists_n0_for_corollary_1_2 (n_main : ℕ) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ (n_main : ℝ) ≤ 2 * twoNinthsThreshold n₀ + 2 := by
  refine ⟨max 3 (n_main ^ 9), le_max_left 3 _, ?_⟩
  set n₀ : ℕ := max 3 (n_main ^ 9)
  have h3 : (3 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast le_max_left 3 (n_main ^ 9)
  have hpow9 : ((n_main : ℝ) ^ 9) ≤ (n₀ : ℝ) := by
    have h := le_max_right 3 (n_main ^ 9)
    exact_mod_cast h
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    have h56 : Real.log (5 / 6 : ℝ) ≤ 5 / 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h65 : Real.log (6 / 5 : ℝ) = -Real.log (5 / 6 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    have hlt := Real.log_lt_log (by positivity : (0 : ℝ) < (6 / 5 : ℝ) ^ 6) (by norm_num : ((6 / 5 : ℝ) ^ 6) < 3)
    rw [Real.log_pow] at hlt
    push_cast at hlt
    linarith
  have hlogn : (1 : ℝ) ≤ Real.log (n₀ : ℝ) :=
    le_of_lt (lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) h3))
  have hlog18 : (1 : ℝ) ≤ (Real.log (n₀ : ℝ)) ^ 18 := one_le_pow₀ hlogn
  have hrpow : (n_main : ℝ) ^ 2 ≤ (n₀ : ℝ) ^ ((2 : ℝ) / 9) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg n_main) 9) hpow9 (by norm_num : (0 : ℝ) ≤ 2 / 9)
    rw [← Real.rpow_natCast (n_main : ℝ) 9, ← Real.rpow_mul (Nat.cast_nonneg n_main)] at h1
    have hexp : ((9 : ℕ) : ℝ) * ((2 : ℝ) / 9) = (2 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast] at h1
    exact h1
  have hnm_le_sq : (n_main : ℝ) ≤ (n_main : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n_main with rfl | hpos
    · norm_num
    · have h1 : (1 : ℝ) ≤ (n_main : ℝ) := by exact_mod_cast hpos
      nlinarith
  have ht_ge : (n_main : ℝ) ≤ (n₀ : ℝ) ^ ((2 : ℝ) / 9) * (Real.log (n₀ : ℝ)) ^ 18 := by
    have hnn : (0 : ℝ) ≤ (n₀ : ℝ) ^ ((2 : ℝ) / 9) := Real.rpow_nonneg (Nat.cast_nonneg n₀) _
    nlinarith
  unfold twoNinthsThreshold
  linarith

/-- **Probabilistic-Stage Concentration Arithmetic Margins (Lemma 5.4 Claims 2–3):**
Machine-checks the parameter inequalities connecting the deterministic pre-sampling bounds of
`Tier0Output` and `Stage2DetOutput` to the Stage 2 (`EmidEvent`) and Stage 3 (`Stage3Event`)
concentration thresholds:
1. `q_R ≤ 1`, `q_R * s_{**} ≤ 1/2`, and `q_s * s_{**} ≤ 1/2` (survival probability `≥ 1/2`);
2. Exact middle-host load identity `2 * q_s * (r * L_max^bad) = 8 * m / (1000 * s_{**})`;
3. Aggregate S6 ordinary-region load bound `2 * q_R * (12 L_max + 4 k r m s_rest) + 10 ℓ ≤ 142 k ℓ`;
4. Aggregate S8 bad-region load bound `2 * q_s * (2 r L_max^bad + 4 r m s_rest) + 10 ℓ ≤ 16 m / (1000 s_{**}) + 21 ℓ`. -/
theorem exists_probabilistic_stage_margins :
    ∃ n₀ : ℕ, 8 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      psQr n ≤ 1 ∧
      psQr n * (sDoubleStar n : ℝ) ≤ 1 / 2 ∧
      psQs n * (sDoubleStar n : ℝ) ≤ 1 / 2 ∧
      2 * psQs n * ((psR n * psLmaxBad n : ℕ) : ℝ) =
        8 * (psM n : ℝ) / (1000 * (sDoubleStar n : ℝ)) ∧
      2 * psQr n * ((12 * psLmax n + 4 * psK n * psR n * psM n * srest (Daux n) : ℕ) : ℝ) +
          10 * psEll n ≤
        142 * (psK n : ℝ) * psEll n ∧
      2 * psQs n * ((2 * psR n * psLmaxBad n + 4 * psR n * psM n * srest (Daux n) : ℕ) : ℝ) +
          10 * psEll n ≤
        16 * (psM n : ℝ) / (1000 * (sDoubleStar n : ℝ)) + 21 * psEll n := by
  have hQr1 : ∀ᶠ n : ℕ in atTop, 24 * psQr n ≤ 1 :=
    theta_psQr.2.eventually_mul_le IsPolyTheta.one.1 (Or.inl (by norm_num)) 24 (by norm_num)
  have hQr_sDD : ∀ᶠ n : ℕ in atTop, 2 * (psQr n * (sDoubleStar n : ℝ)) ≤ 1 := by
    have hprod := theta_psQr.mul theta_sDoubleStar
    exact hprod.2.eventually_mul_le IsPolyTheta.one.1 (Or.inl (by norm_num)) 2 (by norm_num)
  have hQs_sDD : ∀ᶠ n : ℕ in atTop, 2 * (psQs n * (sDoubleStar n : ℝ)) ≤ 1 := by
    have hprod := theta_psQs.mul theta_sDoubleStar
    exact hprod.2.eventually_mul_le IsPolyTheta.one.1 (Or.inr ⟨by norm_num, by norm_num⟩) 2 (by norm_num)
  have hS6_tail : ∀ᶠ n : ℕ in atTop,
      8 * (psQr n * (psK n : ℝ) * (psR n : ℝ) * (psM n : ℝ) * (srest (Daux n) : ℝ)) ≤ 1 := by
    have hprod := (((theta_psQr.mul theta_psK).mul theta_psR).mul theta_psM).mul theta_srest
    exact hprod.2.eventually_mul_le IsPolyTheta.one.1 (Or.inl (by norm_num)) 8 (by norm_num)
  have hS8_tail : ∀ᶠ n : ℕ in atTop,
      8 * (psQs n * (psR n : ℝ) * (psM n : ℝ) * (srest (Daux n) : ℝ)) ≤ 11 * psEll n := by
    have hprod := ((theta_psQs.mul theta_psR).mul theta_psM).mul theta_srest
    have hrhs := IsPolyTheta.ell.const_mul (by norm_num : (0 : ℝ) < 11)
    exact hprod.2.eventually_mul_le hrhs.1 (Or.inr ⟨by norm_num, by norm_num⟩) 8 (by norm_num)
  have hall : ∀ᶠ n : ℕ in atTop,
      psQr n ≤ 1 ∧
      psQr n * (sDoubleStar n : ℝ) ≤ 1 / 2 ∧
      psQs n * (sDoubleStar n : ℝ) ≤ 1 / 2 ∧
      2 * psQs n * ((psR n * psLmaxBad n : ℕ) : ℝ) =
        8 * (psM n : ℝ) / (1000 * (sDoubleStar n : ℝ)) ∧
      2 * psQr n * ((12 * psLmax n + 4 * psK n * psR n * psM n * srest (Daux n) : ℕ) : ℝ) +
          10 * psEll n ≤
        142 * (psK n : ℝ) * psEll n ∧
      2 * psQs n * ((2 * psR n * psLmaxBad n + 4 * psR n * psM n * srest (Daux n) : ℕ) : ℝ) +
          10 * psEll n ≤
        16 * (psM n : ℝ) / (1000 * (sDoubleStar n : ℝ)) + 21 * psEll n := by
    filter_upwards [eventually_basic_bounds, hQr1, hQr_sDD, hQs_sDD, hS6_tail, hS8_tail,
      theta_psQr.1.eventually_pos, theta_psR.1.eventually_pos, theta_sDoubleStar.1.eventually_pos] with
      n hB hqr1 hqrS hqsS hs6t hs8t hQr_pos hR_pos hsDD_pos
    rcases hB with ⟨_, hEll, _, hk2, _, _, _, _, _, _, _, _, _⟩
    have hR_ne : (psR n : ℝ) ≠ 0 := ne_of_gt hR_pos
    have hsDD_ne : (sDoubleStar n : ℝ) ≠ 0 := ne_of_gt hsDD_pos
    have hQr_ne : psQr n ≠ 0 := ne_of_gt hQr_pos
    have hmid_eq :
        2 * psQs n * ((psR n * psLmaxBad n : ℕ) : ℝ) =
          8 * (psM n : ℝ) / (1000 * (sDoubleStar n : ℝ)) := by
      unfold psQs psLmaxBad
      push_cast
      field_simp [hR_ne, hsDD_ne]
      ring
    have hLmax_lt : (psLmax n : ℝ) < 5 * psEll n / psQr n + 1 := by
      unfold psLmax
      exact Nat.ceil_lt_add_one (by positivity)
    have h24_Lmax : 24 * psQr n * (psLmax n : ℝ) ≤ 120 * psEll n + 24 * psQr n := by
      have h1 : 24 * psQr n * (psLmax n : ℝ) ≤ 24 * psQr n * (5 * psEll n / psQr n + 1) :=
        mul_le_mul_of_nonneg_left (le_of_lt hLmax_lt) (by positivity)
      have h2 : 24 * psQr n * (5 * psEll n / psQr n + 1) = 120 * psEll n + 24 * psQr n := by
        field_simp [hQr_ne]
        ring
      linarith
    have hkR : (2 : ℝ) ≤ (psK n : ℝ) := by exact_mod_cast hk2
    have hS6 :
        2 * psQr n * ((12 * psLmax n + 4 * psK n * psR n * psM n * srest (Daux n) : ℕ) : ℝ) +
            10 * psEll n ≤
          142 * (psK n : ℝ) * psEll n := by
      push_cast
      have hsplit :
          2 * psQr n * (12 * (psLmax n : ℝ) + 4 * (psK n : ℝ) * (psR n : ℝ) * (psM n : ℝ) * (srest (Daux n) : ℝ)) =
          24 * psQr n * (psLmax n : ℝ) +
            8 * (psQr n * (psK n : ℝ) * (psR n : ℝ) * (psM n : ℝ) * (srest (Daux n) : ℝ)) := by ring
      nlinarith
    have hS8 :
        2 * psQs n * ((2 * psR n * psLmaxBad n + 4 * psR n * psM n * srest (Daux n) : ℕ) : ℝ) +
            10 * psEll n ≤
          16 * (psM n : ℝ) / (1000 * (sDoubleStar n : ℝ)) + 21 * psEll n := by
      push_cast
      have h16 : 2 * psQs n * (2 * (psR n : ℝ) * (psLmaxBad n : ℝ)) =
          16 * (psM n : ℝ) / (1000 * (sDoubleStar n : ℝ)) := by
        have hcast : ((psR n * psLmaxBad n : ℕ) : ℝ) = (psR n : ℝ) * (psLmaxBad n : ℝ) := by push_cast; rfl
        rw [hcast] at hmid_eq
        calc 2 * psQs n * (2 * (psR n : ℝ) * (psLmaxBad n : ℝ))
            = 2 * (2 * psQs n * ((psR n : ℝ) * (psLmaxBad n : ℝ))) := by ring
          _ = 2 * (8 * (psM n : ℝ) / (1000 * (sDoubleStar n : ℝ))) := by rw [hmid_eq]
          _ = 16 * (psM n : ℝ) / (1000 * (sDoubleStar n : ℝ)) := by ring
      have hsplit :
          2 * psQs n * (2 * (psR n : ℝ) * (psLmaxBad n : ℝ) + 4 * (psR n : ℝ) * (psM n : ℝ) * (srest (Daux n) : ℝ)) =
          2 * psQs n * (2 * (psR n : ℝ) * (psLmaxBad n : ℝ)) +
            8 * (psQs n * (psR n : ℝ) * (psM n : ℝ) * (srest (Daux n) : ℝ)) := by ring
      linarith
    exact ⟨by linarith, by linarith, by linarith, hmid_eq, hS6, hS8⟩
  rcases Filter.eventually_atTop.mp hall with ⟨n₀, hn₀⟩
  exact ⟨max 8 n₀, le_max_left 8 n₀, fun n hn => hn₀ n (le_trans (le_max_right 8 n₀) hn)⟩

end ValidityProof

end SubSqrtToughness
