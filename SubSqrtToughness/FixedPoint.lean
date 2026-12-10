import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SubSqrtToughness.Defs

/-!
# Hierarchical Fixed-Point Contraction (Proposition 4.4)

Formalizes Proposition 4.4 of the paper for `SubSqrtToughness`:

1. **Schedule definitions and monotonicity:** `fpAlpha`, `fpMstar`, `fpScaleReal`, `fpScale`,
   together with recurrence/monotonicity lemmas for the exponent schedule `α_j = 3 - 2^{-j}` and
   the diameter schedule `D_j`.
2. **Proposition 4.4 (`hierarchical_fixed_point_contraction`):**
   Given a nonnegative sequence `b : ℕ → ℝ` satisfying `b 0 ≤ M₀ n / t²` and the hybrid-pass
   recurrence `b j ≤ C₁ b (j - 1) D_j / t + C₂ n / (t² D_j) + C₃ n / t³` for `1 ≤ j ≤ k₀`, proves:
   - (1) `120 ln n ≤ D_j` for all `1 ≤ j ≤ k₀`;
   - (2) `b 1 ≤ (2 C₁ M₀ + C₂ + C₃) n / t^{5/2} ≤ M_* n / t^{5/2}`;
   - (3) `b j ≤ M_* n / t^{α_j}` for all `1 ≤ j ≤ k₀`;
   - (4) if `k₀ = ⌈log₂ (ln n)⌉` and `t ≤ n`, then `b k₀ ≤ e M_* n / t³`.
3. **Finset specialization (`hierarchical_fixed_point_contraction_finset`):**
   Direct specialization to `b j := ((B j).card : ℝ)` for a sequence `B : ℕ → Finset V`.
-/

namespace SubSqrtToughness

/-! ## 1. Schedule Definitions and Elementary Properties -/

section ScheduleDefs

/-- Contraction exponent schedule `α_j := 3 - 2^{-j}` (`j ≥ 0`) of Proposition 4.4. -/
noncomputable def fpAlpha (j : ℕ) : ℝ :=
  3 - (2 : ℝ) ^ (-(j : ℤ))

/-- Fixed-point contraction constant `M_* := max M₀ (20 * C₁ * C₂ + 4 * C₃)` of
Proposition 4.4. -/
noncomputable def fpMstar (M₀ C₁ C₂ C₃ : ℝ) : ℝ :=
  max M₀ (20 * C₁ * C₂ + 4 * C₃)

/-- Real diameter scale `x_j := √(C₂ / (C₁ M_*)) * t^{(α_{j-1} - 1) / 2}` (`j ≥ 2`) of
Proposition 4.4. -/
noncomputable def fpScaleReal (t M₀ C₁ C₂ C₃ : ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (C₂ / (C₁ * fpMstar M₀ C₁ C₂ C₃)) * t ^ ((fpAlpha (j - 1) - 1) / 2)

/-- Integer diameter schedule `D_1 := ⌈√t⌉` and `D_j := ⌈x_j⌉` (`j ≥ 2`) of Proposition 4.4. -/
noncomputable def fpScale (t M₀ C₁ C₂ C₃ : ℝ) (j : ℕ) : ℕ :=
  if j ≤ 1 then Nat.ceil (Real.sqrt t) else Nat.ceil (fpScaleReal t M₀ C₁ C₂ C₃ j)

lemma fpAlpha_zero : fpAlpha 0 = 2 := by
  simp [fpAlpha]
  norm_num

lemma fpAlpha_one : fpAlpha 1 = (5 : ℝ) / 2 := by
  simp [fpAlpha]
  norm_num

lemma fpAlpha_succ (j : ℕ) : fpAlpha (j + 1) = (fpAlpha j + 3) / 2 := by
  unfold fpAlpha
  have hexp : (-((j + 1 : ℕ) : ℤ)) = -(j : ℤ) + (-1 : ℤ) := by omega
  rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num
  ring

lemma fpAlpha_lt_three (j : ℕ) : fpAlpha j < 3 := by
  unfold fpAlpha
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := by positivity
  linarith

lemma fpAlpha_mono {i j : ℕ} (hij : i ≤ j) : fpAlpha i ≤ fpAlpha j := by
  unfold fpAlpha
  have hle : -(j : ℤ) ≤ -(i : ℤ) := by omega
  have hpow : (2 : ℝ) ^ (-(j : ℤ)) ≤ (2 : ℝ) ^ (-(i : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
  linarith

lemma fpMstar_pos {M₀ C₁ C₂ C₃ : ℝ} (hM₀ : 0 < M₀) : 0 < fpMstar M₀ C₁ C₂ C₃ :=
  lt_of_lt_of_le hM₀ (le_max_left _ _)

lemma fpScale_one (t M₀ C₁ C₂ C₃ : ℝ) :
    fpScale t M₀ C₁ C₂ C₃ 1 = Nat.ceil (Real.sqrt t) := by
  simp [fpScale]

lemma fpScale_of_two_le (t M₀ C₁ C₂ C₃ : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    fpScale t M₀ C₁ C₂ C₃ j = Nat.ceil (fpScaleReal t M₀ C₁ C₂ C₃ j) := by
  have hnot : ¬ j ≤ 1 := by omega
  simp [fpScale, hnot]

lemma fpScaleReal_mono {t M₀ C₁ C₂ C₃ : ℝ} (ht1 : 1 ≤ t) {i j : ℕ} (hij : i ≤ j) :
    fpScaleReal t M₀ C₁ C₂ C₃ i ≤ fpScaleReal t M₀ C₁ C₂ C₃ j := by
  unfold fpScaleReal
  have hα : fpAlpha (i - 1) ≤ fpAlpha (j - 1) := fpAlpha_mono (Nat.sub_le_sub_right hij 1)
  have hexp : (fpAlpha (i - 1) - 1) / 2 ≤ (fpAlpha (j - 1) - 1) / 2 := by linarith
  have hpow : t ^ ((fpAlpha (i - 1) - 1) / 2) ≤ t ^ ((fpAlpha (j - 1) - 1) / 2) :=
    Real.rpow_le_rpow_of_exponent_le ht1 hexp
  exact mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)

end ScheduleDefs

/-! ## 2. Elementary Analytic Helpers -/

section AnalyticHelpers

/-- Elementary lower bound `4 / 5 ≤ ln n` for `n ≥ 5`, via `1 - x⁻¹ ≤ ln x`. -/
private lemma log_ge_four_fifths_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    (4 / 5 : ℝ) ≤ Real.log (n : ℝ) := by
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hinv : ((n : ℝ))⁻¹ ≤ (5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hnR
  have hlog : 1 - ((n : ℝ))⁻¹ ≤ Real.log (n : ℝ) := Real.one_sub_inv_le_log_of_pos hn_pos
  linarith

/-- Two-sided ceiling bound `y ≤ ⌈y⌉ ≤ 2 y` whenever `1 ≤ y`. -/
private lemma ceil_two_sided {y : ℝ} (hy : 1 ≤ y) :
    y ≤ (Nat.ceil y : ℝ) ∧ (Nat.ceil y : ℝ) ≤ 2 * y := by
  refine ⟨Nat.le_ceil y, ?_⟩
  have hlt : (Nat.ceil y : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

/-- Square-root balancing identities for `c = √(C₂ / (C₁ M))`. -/
private lemma sqrt_balance_identities {C₁ C₂ M : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hM : 0 < M) :
    C₁ * M * Real.sqrt (C₂ / (C₁ * M)) = Real.sqrt (C₁ * C₂ * M) ∧
    C₂ / Real.sqrt (C₂ / (C₁ * M)) = Real.sqrt (C₁ * C₂ * M) := by
  set c := Real.sqrt (C₂ / (C₁ * M))
  have hratio_pos : 0 < C₂ / (C₁ * M) := div_pos hC₂ (mul_pos hC₁ hM)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hratio_pos
  have hc_sq : c ^ 2 = C₂ / (C₁ * M) := Real.sq_sqrt (le_of_lt hratio_pos)
  constructor
  · have h1sq : (C₁ * M * c) ^ 2 = C₁ * C₂ * M := by
      rw [mul_pow, hc_sq]
      field_simp
    rw [← h1sq, Real.sqrt_sq (by positivity)]
  · have h2sq : (C₂ / c) ^ 2 = C₁ * C₂ * M := by
      rw [div_pow, hc_sq]
      field_simp
    rw [← h2sq, Real.sqrt_sq (by positivity)]

/-- Contraction coefficient bound `3 √(C₁ C₂ M_*) + C₃ ≤ M_*`. -/
private lemma fp_step_coeff_bound {M₀ C₁ C₂ C₃ : ℝ}
    (hM₀ : 0 < M₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) :
    3 * Real.sqrt (C₁ * C₂ * fpMstar M₀ C₁ C₂ C₃) + C₃ ≤ fpMstar M₀ C₁ C₂ C₃ := by
  set M := fpMstar M₀ C₁ C₂ C₃
  have hM_pos : 0 < M := fpMstar_pos hM₀
  have hM_ge : 20 * C₁ * C₂ + 4 * C₃ ≤ M := le_max_right _ _
  have hC1C2_pos : 0 < C₁ * C₂ := mul_pos hC₁ hC₂
  have hC3_le : C₃ ≤ M / 4 := by nlinarith
  have hsq : C₁ * C₂ * M ≤ (M / 4) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (C₁ * C₂ * M) ≤ M / 4 := by
    calc Real.sqrt (C₁ * C₂ * M) ≤ Real.sqrt ((M / 4) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = M / 4 := Real.sqrt_sq (by linarith)
  linarith

/-- Terminal exponent bound `t ^ (2 ^ (-k₀)) ≤ e` when `k₀ = ⌈log₂ (ln n)⌉` and `t ≤ n`. -/
private lemma rpow_two_neg_k_le_exp_one {n k₀ : ℕ} {t : ℝ}
    (hn : 5 ≤ n) (ht : 0 < t) (htn : t ≤ (n : ℝ))
    (hk₀_eq : k₀ = Nat.ceil (Real.logb 2 (Real.log (n : ℝ)))) :
    t ^ ((2 : ℝ) ^ (-(k₀ : ℤ))) ≤ Real.exp 1 := by
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hℓ_ge : (4 / 5 : ℝ) ≤ Real.log (n : ℝ) := log_ge_four_fifths_of_five_le hn
  have hℓ_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogb : Real.logb 2 (Real.log (n : ℝ)) ≤ (k₀ : ℝ) := by
    rw [hk₀_eq]
    exact Nat.le_ceil _
  have h2pow : Real.log (n : ℝ) ≤ (2 : ℝ) ^ k₀ := by
    calc Real.log (n : ℝ)
        = (2 : ℝ) ^ (Real.logb 2 (Real.log (n : ℝ))) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hℓ_pos).symm
      _ ≤ (2 : ℝ) ^ (k₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlogb
      _ = (2 : ℝ) ^ k₀ := Real.rpow_natCast 2 k₀
  have hε_eq : (2 : ℝ) ^ (-(k₀ : ℤ)) = ((2 : ℝ) ^ k₀)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hε_le : (2 : ℝ) ^ (-(k₀ : ℤ)) ≤ (Real.log (n : ℝ))⁻¹ := by
    rw [hε_eq]
    exact inv_anti₀ hℓ_pos h2pow
  have hε_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(k₀ : ℤ)) := by positivity
  calc t ^ ((2 : ℝ) ^ (-(k₀ : ℤ)))
      ≤ (n : ℝ) ^ ((2 : ℝ) ^ (-(k₀ : ℤ))) := Real.rpow_le_rpow (le_of_lt ht) htn hε_nn
    _ ≤ (n : ℝ) ^ ((Real.log (n : ℝ))⁻¹) := Real.rpow_le_rpow_of_exponent_le hn1 hε_le
    _ = Real.exp (Real.log (n : ℝ) * (Real.log (n : ℝ))⁻¹) := Real.rpow_def_of_pos hn_pos _
    _ = Real.exp 1 := by rw [mul_inv_cancel₀ (ne_of_gt hℓ_pos)]

end AnalyticHelpers

/-! ## 3. Proposition 4.4: Hierarchical Fixed-Point Contraction -/

section MainTheorem

/-- **Proposition 4.4 (Hierarchical fixed-point contraction):**
For integers `n ≥ 5`, `k₀ ≥ 1`, positive reals `t, M₀, C₁, C₂, C₃`, and a nonnegative sequence
`b : ℕ → ℝ` satisfying `b 0 ≤ M₀ n / t²` and the one-pass recurrence
`b j ≤ C₁ b (j - 1) D_j / t + C₂ n / (t² D_j) + C₃ n / t³` (`1 ≤ j ≤ k₀`) with
`M_* = fpMstar M₀ C₁ C₂ C₃`, `α_j = fpAlpha j`, `x_j = fpScaleReal t M₀ C₁ C₂ C₃ j`,
and `D_j = fpScale t M₀ C₁ C₂ C₃ j`:
1. `120 ln n ≤ D_j` for all `1 ≤ j ≤ k₀`;
2. `b 1 ≤ (2 C₁ M₀ + C₂ + C₃) n / t^{5/2} ≤ M_* n / t^{5/2}`;
3. `b j ≤ M_* n / t^{α_j}` for all `1 ≤ j ≤ k₀`;
4. if `k₀ = ⌈log₂ (ln n)⌉` and `t ≤ n`, then `b k₀ ≤ e M_* n / t³`. -/
theorem hierarchical_fixed_point_contraction
    (n k₀ : ℕ) (t M₀ C₁ C₂ C₃ : ℝ) (b : ℕ → ℝ)
    (hn : 5 ≤ n) (hk₀ : 1 ≤ k₀)
    (ht : 0 < t) (hM₀ : 0 < M₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (ht_lb : (120 * Real.log (n : ℝ)) ^ 2 ≤ t)
    (hM_init : 2 * C₁ * M₀ + C₂ + C₃ ≤ fpMstar M₀ C₁ C₂ C₃)
    (hx2 : 2 ≤ k₀ → 120 * Real.log (n : ℝ) ≤ fpScaleReal t M₀ C₁ C₂ C₃ 2)
    (hb_nn : ∀ j, 0 ≤ b j)
    (hb0 : b 0 ≤ M₀ * (n : ℝ) / t ^ 2)
    (hrec : ∀ j, 1 ≤ j → j ≤ k₀ →
      b j ≤
        C₁ * b (j - 1) * (fpScale t M₀ C₁ C₂ C₃ j : ℝ) / t +
        C₂ * (n : ℝ) / (t ^ 2 * (fpScale t M₀ C₁ C₂ C₃ j : ℝ)) +
        C₃ * (n : ℝ) / t ^ 3) :
    (∀ j, 1 ≤ j → j ≤ k₀ → 120 * Real.log (n : ℝ) ≤ (fpScale t M₀ C₁ C₂ C₃ j : ℝ)) ∧
    (b 1 ≤ (2 * C₁ * M₀ + C₂ + C₃) * (n : ℝ) / t ^ ((5 : ℝ) / 2) ∧
      b 1 ≤ fpMstar M₀ C₁ C₂ C₃ * (n : ℝ) / t ^ ((5 : ℝ) / 2)) ∧
    (∀ j, 1 ≤ j → j ≤ k₀ →
      b j ≤ fpMstar M₀ C₁ C₂ C₃ * (n : ℝ) / t ^ (fpAlpha j)) ∧
    (k₀ = Nat.ceil (Real.logb 2 (Real.log (n : ℝ))) → t ≤ (n : ℝ) →
      b k₀ ≤ Real.exp 1 * fpMstar M₀ C₁ C₂ C₃ * (n : ℝ) / t ^ 3) := by
  set ℓ := Real.log (n : ℝ)
  set M := fpMstar M₀ C₁ C₂ C₃
  set D := fpScale t M₀ C₁ C₂ C₃
  set x := fpScaleReal t M₀ C₁ C₂ C₃
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hℓ_ge : (4 / 5 : ℝ) ≤ ℓ := log_ge_four_fifths_of_five_le hn
  have h120ℓ_ge1 : (1 : ℝ) ≤ 120 * ℓ := by linarith
  have ht1 : (1 : ℝ) ≤ t := by nlinarith
  have hM_pos : 0 < M := fpMstar_pos hM₀
  have hsqrt_ge_120ℓ : 120 * ℓ ≤ Real.sqrt t := by
    calc 120 * ℓ = Real.sqrt ((120 * ℓ) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht_lb
  have hsqrt_ge1 : 1 ≤ Real.sqrt t := le_trans h120ℓ_ge1 hsqrt_ge_120ℓ
  have hsqrt_pos : 0 < Real.sqrt t := by linarith
  -- Two-sided bounds for D 1 = ⌈√t⌉
  have hD1_bounds : Real.sqrt t ≤ (D 1 : ℝ) ∧ (D 1 : ℝ) ≤ 2 * Real.sqrt t := by
    rw [show D 1 = Nat.ceil (Real.sqrt t) from fpScale_one t M₀ C₁ C₂ C₃]
    exact ceil_two_sided hsqrt_ge1
  -- Two-sided bounds for D j = ⌈x j⌉ (2 ≤ j ≤ k₀)
  have hx_ge_120ℓ : ∀ j, 2 ≤ j → j ≤ k₀ → 120 * ℓ ≤ x j := fun j hj2 hjk => by
    have hk2 : 2 ≤ k₀ := le_trans hj2 hjk
    exact le_trans (hx2 hk2) (fpScaleReal_mono ht1 hj2)
  have hDj_bounds : ∀ j, 2 ≤ j → j ≤ k₀ → x j ≤ (D j : ℝ) ∧ (D j : ℝ) ≤ 2 * x j :=
    fun j hj2 hjk => by
      rw [show D j = Nat.ceil (x j) from fpScale_of_two_le t M₀ C₁ C₂ C₃ hj2]
      exact ceil_two_sided (le_trans h120ℓ_ge1 (hx_ge_120ℓ j hj2 hjk))
  -- Conclusion (1): 120 ℓ ≤ D j for all 1 ≤ j ≤ k₀
  have hpart1 : ∀ j, 1 ≤ j → j ≤ k₀ → 120 * ℓ ≤ (D j : ℝ) := by
    intro j hj1 hjk
    by_cases hj : j = 1
    · subst hj
      exact le_trans hsqrt_ge_120ℓ hD1_bounds.1
    · have hj2 : 2 ≤ j := by omega
      exact le_trans (hx_ge_120ℓ j hj2 hjk) (hDj_bounds j hj2 hjk).1
  -- Conclusion (2): base step j = 1
  have ht52_eq : t ^ ((5 : ℝ) / 2) = t ^ 2 * Real.sqrt t := by
    rw [show ((5 : ℝ) / 2) = (2 : ℝ) + (1 : ℝ) / 2 by norm_num, Real.rpow_add ht,
      Real.rpow_two, Real.sqrt_eq_rpow]
  have ht52_mul_sqrt : t ^ ((5 : ℝ) / 2) * Real.sqrt t = t ^ 3 := by
    rw [ht52_eq]
    calc t ^ 2 * Real.sqrt t * Real.sqrt t = t ^ 2 * (Real.sqrt t * Real.sqrt t) := by ring
      _ = t ^ 2 * t := by rw [Real.mul_self_sqrt (le_of_lt ht)]
      _ = t ^ 3 := by ring
  have ht52_pos : 0 < t ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos ht _
  have hpart2a : b 1 ≤ (2 * C₁ * M₀ + C₂ + C₃) * (n : ℝ) / t ^ ((5 : ℝ) / 2) := by
    have h1 := hrec 1 le_rfl hk₀
    simp only [Nat.sub_self] at h1
    have hterm1 :
        C₁ * b 0 * (D 1 : ℝ) / t ≤ (2 * C₁ * M₀) * (n : ℝ) / t ^ ((5 : ℝ) / 2) := by
      have hmul1 : b 0 * (D 1 : ℝ) ≤ b 0 * (2 * Real.sqrt t) :=
        mul_le_mul_of_nonneg_left hD1_bounds.2 (hb_nn 0)
      have hmul2 : b 0 * (2 * Real.sqrt t) ≤ (M₀ * (n : ℝ) / t ^ 2) * (2 * Real.sqrt t) :=
        mul_le_mul_of_nonneg_right hb0 (by positivity)
      have hstep :
          C₁ * b 0 * (D 1 : ℝ) / t ≤
            C₁ * ((M₀ * (n : ℝ) / t ^ 2) * (2 * Real.sqrt t)) / t := by
        rw [mul_assoc C₁ (b 0) (D 1 : ℝ)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_trans hmul1 hmul2) (le_of_lt hC₁)) (le_of_lt ht)
      have heq :
          C₁ * ((M₀ * (n : ℝ) / t ^ 2) * (2 * Real.sqrt t)) / t =
            (2 * C₁ * M₀) * (n : ℝ) / t ^ ((5 : ℝ) / 2) := by
        have htsq : t ^ 3 = t ^ ((5 : ℝ) / 2) * Real.sqrt t := ht52_mul_sqrt.symm
        field_simp
        nlinarith [htsq]
      exact heq ▸ hstep
    have hterm2 :
        C₂ * (n : ℝ) / (t ^ 2 * (D 1 : ℝ)) ≤ C₂ * (n : ℝ) / t ^ ((5 : ℝ) / 2) := by
      rw [ht52_eq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hD1_bounds.1 (by positivity))
    have hterm3 :
        C₃ * (n : ℝ) / t ^ 3 ≤ C₃ * (n : ℝ) / t ^ ((5 : ℝ) / 2) := by
      have ht52_le3 : t ^ ((5 : ℝ) / 2) ≤ t ^ 3 := by
        calc t ^ ((5 : ℝ) / 2) = t ^ ((5 : ℝ) / 2) * 1 := (mul_one _).symm
          _ ≤ t ^ ((5 : ℝ) / 2) * Real.sqrt t :=
            mul_le_mul_of_nonneg_left hsqrt_ge1 (le_of_lt ht52_pos)
          _ = t ^ 3 := ht52_mul_sqrt
      exact div_le_div_of_nonneg_left (by positivity) ht52_pos ht52_le3
    have hsum :
        (2 * C₁ * M₀) * (n : ℝ) / t ^ ((5 : ℝ) / 2) +
        C₂ * (n : ℝ) / t ^ ((5 : ℝ) / 2) +
        C₃ * (n : ℝ) / t ^ ((5 : ℝ) / 2) =
          (2 * C₁ * M₀ + C₂ + C₃) * (n : ℝ) / t ^ ((5 : ℝ) / 2) := by
      ring
    linarith
  have hpart2b : b 1 ≤ M * (n : ℝ) / t ^ ((5 : ℝ) / 2) := by
    refine le_trans hpart2a ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM_init (le_of_lt hn_pos)) (le_of_lt ht52_pos)
  -- Conclusion (3): induction on j ∈ [1, k₀]
  have hpart3 : ∀ j, 1 ≤ j → j ≤ k₀ → b j ≤ M * (n : ℝ) / t ^ (fpAlpha j) := by
    intro j
    induction j with
    | zero =>
      intro hj1 _
      omega
    | succ m ih =>
      intro _ hmk
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simpa [fpAlpha_one] using hpart2b
      · have hj2 : 2 ≤ m + 1 := by omega
        have hrec_j := hrec (m + 1) (by omega) hmk
        simp only [Nat.add_sub_cancel] at hrec_j
        have hih : b m ≤ M * (n : ℝ) / t ^ (fpAlpha m) := ih hm_pos (by omega)
        have hD_bd := hDj_bounds (m + 1) hj2 hmk
        set c := Real.sqrt (C₂ / (C₁ * M))
        set e := (fpAlpha m - 1) / 2
        have hx_eq : x (m + 1) = c * t ^ e := by
          simp [x, fpScaleReal, c, e, M]
        have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hC₂ (mul_pos hC₁ hM_pos))
        have hte_pos : 0 < t ^ e := Real.rpow_pos_of_pos ht e
        have hta_pos : 0 < t ^ (fpAlpha m) := Real.rpow_pos_of_pos ht _
        have hta'_pos : 0 < t ^ (fpAlpha (m + 1)) := Real.rpow_pos_of_pos ht _
        have hα_step : fpAlpha (m + 1) = (fpAlpha m + 3) / 2 := fpAlpha_succ m
        have hpow1 : t ^ (fpAlpha (m + 1)) * t ^ e = t ^ (fpAlpha m) * t := by
          rw [← Real.rpow_add ht,
            show fpAlpha (m + 1) + e = fpAlpha m + 1 by rw [hα_step]; dsimp only [e]; ring,
            Real.rpow_add ht, Real.rpow_one]
        have hpow2 : t ^ 2 * t ^ e = t ^ (fpAlpha (m + 1)) := by
          rw [← Real.rpow_two t, ← Real.rpow_add ht]
          congr 1
          rw [hα_step]
          dsimp only [e]
          ring
        have hbal := sqrt_balance_identities hC₁ hC₂ hM_pos
        have hterm1 :
            C₁ * b m * (D (m + 1) : ℝ) / t ≤
              (2 * Real.sqrt (C₁ * C₂ * M)) * (n : ℝ) / t ^ (fpAlpha (m + 1)) := by
          have hmul1 : b m * (D (m + 1) : ℝ) ≤ b m * (2 * (c * t ^ e)) :=
            mul_le_mul_of_nonneg_left (hx_eq ▸ hD_bd.2) (hb_nn m)
          have hmul2 :
              b m * (2 * (c * t ^ e)) ≤ (M * (n : ℝ) / t ^ (fpAlpha m)) * (2 * (c * t ^ e)) :=
            mul_le_mul_of_nonneg_right hih (by positivity)
          have hstep :
              C₁ * b m * (D (m + 1) : ℝ) / t ≤
                C₁ * ((M * (n : ℝ) / t ^ (fpAlpha m)) * (2 * (c * t ^ e))) / t := by
            rw [mul_assoc C₁ (b m) (D (m + 1) : ℝ)]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_trans hmul1 hmul2) (le_of_lt hC₁)) (le_of_lt ht)
          have heq :
              C₁ * ((M * (n : ℝ) / t ^ (fpAlpha m)) * (2 * (c * t ^ e))) / t =
                (2 * Real.sqrt (C₁ * C₂ * M)) * (n : ℝ) / t ^ (fpAlpha (m + 1)) := by
            have hbal1 : C₁ * M * c = Real.sqrt (C₁ * C₂ * M) := hbal.1
            rw [← hbal1]
            have hta_ne : t ^ (fpAlpha m) ≠ 0 := ne_of_gt hta_pos
            have hta'_ne : t ^ (fpAlpha (m + 1)) ≠ 0 := ne_of_gt hta'_pos
            have ht_ne : t ≠ 0 := ne_of_gt ht
            field_simp
            linarith [hpow1]
          exact heq ▸ hstep
        have hterm2 :
            C₂ * (n : ℝ) / (t ^ 2 * (D (m + 1) : ℝ)) ≤
              Real.sqrt (C₁ * C₂ * M) * (n : ℝ) / t ^ (fpAlpha (m + 1)) := by
          have hden_le : c * t ^ (fpAlpha (m + 1)) ≤ t ^ 2 * (D (m + 1) : ℝ) := by
            calc c * t ^ (fpAlpha (m + 1))
                = c * (t ^ 2 * t ^ e) := by rw [hpow2]
              _ = t ^ 2 * (c * t ^ e) := by ring
              _ = t ^ 2 * x (m + 1) := by rw [hx_eq]
              _ ≤ t ^ 2 * (D (m + 1) : ℝ) := mul_le_mul_of_nonneg_left hD_bd.1 (by positivity)
          have hstep :
              C₂ * (n : ℝ) / (t ^ 2 * (D (m + 1) : ℝ)) ≤
                C₂ * (n : ℝ) / (c * t ^ (fpAlpha (m + 1))) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hc_pos hta'_pos) hden_le
          have heq :
              C₂ * (n : ℝ) / (c * t ^ (fpAlpha (m + 1))) =
                Real.sqrt (C₁ * C₂ * M) * (n : ℝ) / t ^ (fpAlpha (m + 1)) := by
            have hbal2 : C₂ / c = Real.sqrt (C₁ * C₂ * M) := hbal.2
            rw [← hbal2]
            have hc_ne : c ≠ 0 := ne_of_gt hc_pos
            have hta'_ne : t ^ (fpAlpha (m + 1)) ≠ 0 := ne_of_gt hta'_pos
            field_simp
          exact heq ▸ hstep
        have hterm3 :
            C₃ * (n : ℝ) / t ^ 3 ≤ C₃ * (n : ℝ) / t ^ (fpAlpha (m + 1)) := by
          have hta'_le3 : t ^ (fpAlpha (m + 1)) ≤ t ^ 3 := by
            calc t ^ (fpAlpha (m + 1))
                ≤ t ^ (3 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le ht1 (le_of_lt (fpAlpha_lt_three (m + 1)))
              _ = t ^ 3 := by norm_cast
          exact div_le_div_of_nonneg_left (by positivity) hta'_pos hta'_le3
        have hcomb :
            b (m + 1) ≤
              (3 * Real.sqrt (C₁ * C₂ * M) + C₃) * (n : ℝ) / t ^ (fpAlpha (m + 1)) := by
          have hsum :
              (2 * Real.sqrt (C₁ * C₂ * M)) * (n : ℝ) / t ^ (fpAlpha (m + 1)) +
              Real.sqrt (C₁ * C₂ * M) * (n : ℝ) / t ^ (fpAlpha (m + 1)) +
              C₃ * (n : ℝ) / t ^ (fpAlpha (m + 1)) =
                (3 * Real.sqrt (C₁ * C₂ * M) + C₃) * (n : ℝ) / t ^ (fpAlpha (m + 1)) := by
            ring
          linarith
        refine le_trans hcomb ?_
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (fp_step_coeff_bound hM₀ hC₁ hC₂ hC₃) (le_of_lt hn_pos))
          (le_of_lt hta'_pos)
  -- Conclusion (4): terminal bound at k₀ = ⌈log₂ (ln n)⌉ when t ≤ n
  have hpart4 :
      k₀ = Nat.ceil (Real.logb 2 ℓ) → t ≤ (n : ℝ) →
        b k₀ ≤ Real.exp 1 * M * (n : ℝ) / t ^ 3 := by
    intro hk₀_eq htn
    have hbk := hpart3 k₀ hk₀ le_rfl
    have hε_bound : t ^ ((2 : ℝ) ^ (-(k₀ : ℤ))) ≤ Real.exp 1 :=
      rpow_two_neg_k_le_exp_one hn ht htn hk₀_eq
    have hpow_split : t ^ (fpAlpha k₀) * t ^ ((2 : ℝ) ^ (-(k₀ : ℤ))) = t ^ 3 := by
      rw [← Real.rpow_add ht]
      have hexp : fpAlpha k₀ + (2 : ℝ) ^ (-(k₀ : ℤ)) = (3 : ℝ) := by
        unfold fpAlpha
        ring
      rw [hexp]
      norm_cast
    have hrew :
        M * (n : ℝ) / t ^ (fpAlpha k₀) =
          t ^ ((2 : ℝ) ^ (-(k₀ : ℤ))) * M * (n : ℝ) / t ^ 3 := by
      have h1 : t ^ (fpAlpha k₀) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ht _)
      have h2 : t ^ 3 ≠ 0 := ne_of_gt (pow_pos ht 3)
      rw [div_eq_div_iff h1 h2]
      calc M * (n : ℝ) * t ^ 3
          = M * (n : ℝ) * (t ^ (fpAlpha k₀) * t ^ ((2 : ℝ) ^ (-(k₀ : ℤ)))) := by
            rw [hpow_split]
        _ = t ^ ((2 : ℝ) ^ (-(k₀ : ℤ))) * M * (n : ℝ) * t ^ (fpAlpha k₀) := by ring
    calc b k₀ ≤ M * (n : ℝ) / t ^ (fpAlpha k₀) := hbk
      _ = t ^ ((2 : ℝ) ^ (-(k₀ : ℤ))) * M * (n : ℝ) / t ^ 3 := hrew
      _ ≤ Real.exp 1 * M * (n : ℝ) / t ^ 3 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hε_bound (le_of_lt hM_pos)) (le_of_lt hn_pos))
            (le_of_lt (pow_pos ht 3))
  exact ⟨hpart1, ⟨hpart2a, hpart2b⟩, hpart3, hpart4⟩

/-- **Proposition 4.4 (`Finset` cardinality specialization):**
Direct specialization of `hierarchical_fixed_point_contraction` to a sequence of finite vertex sets
`B : ℕ → Finset V` with `b j := ((B j).card : ℝ)`. -/
theorem hierarchical_fixed_point_contraction_finset {V : Type*}
    (n k₀ : ℕ) (t M₀ C₁ C₂ C₃ : ℝ) (B : ℕ → Finset V)
    (hn : 5 ≤ n) (hk₀ : 1 ≤ k₀)
    (ht : 0 < t) (hM₀ : 0 < M₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (ht_lb : (120 * Real.log (n : ℝ)) ^ 2 ≤ t)
    (hM_init : 2 * C₁ * M₀ + C₂ + C₃ ≤ fpMstar M₀ C₁ C₂ C₃)
    (hx2 : 2 ≤ k₀ → 120 * Real.log (n : ℝ) ≤ fpScaleReal t M₀ C₁ C₂ C₃ 2)
    (hB0 : ((B 0).card : ℝ) ≤ M₀ * (n : ℝ) / t ^ 2)
    (hrec : ∀ j, 1 ≤ j → j ≤ k₀ →
      ((B j).card : ℝ) ≤
        C₁ * ((B (j - 1)).card : ℝ) * (fpScale t M₀ C₁ C₂ C₃ j : ℝ) / t +
        C₂ * (n : ℝ) / (t ^ 2 * (fpScale t M₀ C₁ C₂ C₃ j : ℝ)) +
        C₃ * (n : ℝ) / t ^ 3) :
    (∀ j, 1 ≤ j → j ≤ k₀ → 120 * Real.log (n : ℝ) ≤ (fpScale t M₀ C₁ C₂ C₃ j : ℝ)) ∧
    (((B 1).card : ℝ) ≤ (2 * C₁ * M₀ + C₂ + C₃) * (n : ℝ) / t ^ ((5 : ℝ) / 2) ∧
      ((B 1).card : ℝ) ≤ fpMstar M₀ C₁ C₂ C₃ * (n : ℝ) / t ^ ((5 : ℝ) / 2)) ∧
    (∀ j, 1 ≤ j → j ≤ k₀ →
      ((B j).card : ℝ) ≤ fpMstar M₀ C₁ C₂ C₃ * (n : ℝ) / t ^ (fpAlpha j)) ∧
    (k₀ = Nat.ceil (Real.logb 2 (Real.log (n : ℝ))) → t ≤ (n : ℝ) →
      ((B k₀).card : ℝ) ≤ Real.exp 1 * fpMstar M₀ C₁ C₂ C₃ * (n : ℝ) / t ^ 3) :=
  hierarchical_fixed_point_contraction n k₀ t M₀ C₁ C₂ C₃ (fun j => ((B j).card : ℝ))
    hn hk₀ ht hM₀ hC₁ hC₂ hC₃ ht_lb hM_init hx2
    (fun _ => Nat.cast_nonneg _) hB0 hrec

end MainTheorem

end SubSqrtToughness
