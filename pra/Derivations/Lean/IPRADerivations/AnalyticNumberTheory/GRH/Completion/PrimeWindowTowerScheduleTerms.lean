import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerScheduleUniform

/-!
# The terms of the parameter schedule and their inequalities

`PrimeWindowTowerPrincipalClassSum.class_sum_through_log_derivatives` has hypotheses that are
inequalities between a cutoff, a mesh, precisions, clocks and stages. This module defines the
building blocks of one explicit choice of these parameters and derives each inequality that is not
a comparison of a sum with one of its summands.

The choice, for an accuracy `ρ`, a gap `g` and a disk denominator `N`:

* `payment M J ρ` (the precisions `w` and `r`), `accuracy q J N ρ` (the precision `σ`),
  `eulerScale q N ρ` (the scale `E`): the smallest dyadic exponents that pay the constants of the
  error with `2^ρ` to spare;
* `meshExponent q J g σ` (the mesh exponent `β`);
* `cutoffFloor σ b g E w`: the sum of the four lower bounds for the cutoff exponent that do not
  depend on it;
* `cutoffLog t₀ g w μ` (`τ`, the cutoff exponent is `t = 2^τ` and the cutoff is `2^(t·g)`),
  `stepLog τ g w μ` (`δ`, the forward step is `1/D` with `D = 2^δ`), `valuePrecision δ w` (`v`).

The exponent `t` has to satisfy `2^t ≥ (8·2^g + 2)·2^v`, where `v` grows like `3·log t`. With
`t = 2^τ` this is the linear inequality `shell_exponent` in `τ`, which holds because `2^(κ+5) ≥
32·(κ+1)`.

All statements are object derivations over arbitrary terms in an arbitrary context.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerScheduleTerms

open_ipra
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDyadicHyperbolaTail (highScaleAt lowScaleAt thresholdAt)
open GaussianDyadicRowTail (cutoff)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderPrincipalRealLogDerivative (poleDenominator)
open PrincipalPrescribedCofinalComparison (length shell)
open PrincipalRightUniformDerivative (derivativeCap)
open RawCharacterFractionalLogName (tailIndex)
open RawCharacterFractionalLogTail (stage)
open RawCharacterFractionalLogWeight (stride)
open RetainedTaylorDegreeBudget (magnitude outerNumerator)
open RetainedVaryingEulerLogTail (mass rate)
open RetainedVaryingEulerProduct (threshold)
open PrimeWindowTowerIncrementMeshThreshold (meshThreshold)
open PrimeWindowTowerPrincipalValue (tailCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Powers of two -/

theorem le_unit (x : PTm n) : Γ ⊢[PRAAx] le x (unit x) :=
  le_trans (le_succ_self x) (RationalClosure.succ_le_two_pow x)

theorem succ_le_unit (x : PTm n) : Γ ⊢[PRAAx] le (succ x) (unit x) :=
  RationalClosure.succ_le_two_pow x

theorem unit_sum (a b : PTm n) : Γ ⊢[PRAAx] unit (a+b) ≐ unit a*unit b := pw_add two a b

theorem unit_sum₃ (a b c : PTm n) : Γ ⊢[PRAAx] unit (a+b+c) ≐ unit a*unit b*unit c :=
  (unit_sum (a+b) c).eqTrans (congrMul (unit_sum a b) (.eqRefl _))

theorem unit_sum₄ (a b c d : PTm n) :
    Γ ⊢[PRAAx] unit (a+b+c+d) ≐ unit a*unit b*unit c*unit d :=
  (unit_sum (a+b+c) d).eqTrans (congrMul (unit_sum₃ a b c) (.eqRefl _))

theorem unit_sum₅ (a b c d e : PTm n) :
    Γ ⊢[PRAAx] unit (a+b+c+d+e) ≐ unit a*unit b*unit c*unit d*unit e :=
  (unit_sum (a+b+c+d) e).eqTrans (congrMul (unit_sum₄ a b c d) (.eqRefl _))

theorem unit_two : Γ ⊢[PRAAx] unit (two : PTm n) ≐ num 4 := pw_numeral 2 2

theorem le_unit_length (x : PTm n) : Γ ⊢[PRAAx] le x (unit (binaryLength x)) :=
  (binary_length_correct x).andE₁

/-- `x·2^ρ ≤ 2^(ρ + binaryLength x)`. -/
theorem paid (x ρ : PTm n) : Γ ⊢[PRAAx] le (x*unit ρ) (unit (ρ+binaryLength x)) :=
  le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (unit_sum ρ (binaryLength x)).eqSymm)
    (mul_le_mul_right (unit ρ) (le_unit_length x))

/-! ## The terms -/

/-- The sum of the two coefficients of the error of the principal column. -/
def principalCost (M J : PTm n) : PTm n :=
  (num 12*(two*poleDenominator M)+
      derivativeCap M J*((two*poleDenominator M)*poleDenominator M*num 4))+
    (two*poleDenominator M)*num 3

/-- The precision `w = r` of the principal column. -/
def payment (M J ρ : PTm n) : PTm n := ρ+binaryLength (principalCost M J)

/-- The coefficient of `1/2^σ` in the error of the nonprincipal columns. -/
def taylorCost (q J N : PTm n) : PTm n :=
  count q*(num 7*(two*N)+
    RetainedTaylorUniformDerivativeBound.derivativeCap q J*((two*N)*N*num 4))

/-- The precision `σ`. -/
def accuracy (q J N ρ : PTm n) : PTm n := ρ+binaryLength (num 8*N+taylorCost q J N)

/-- The scale `E` of the Euler comparison. -/
def eulerScale (q N ρ : PTm n) : PTm n := succ (unit ρ*(count q*(two*N)*two))

/-- The mesh exponent `β`. -/
def meshExponent (q J g σ : PTm n) : PTm n :=
  meshThreshold σ g+
    (σ+binaryLength (magnitude q J*outerNumerator J*outerNumerator J*outerNumerator J))+g

/-- The exponent of the dyadic threshold `thresholdAt R A B E`. -/
def scaleSum (R A B E : PTm n) : PTm n := highScaleAt R A B E*R+lowScaleAt R A B E*R

/-- The sum of the lower bounds for the cutoff exponent that do not depend on it. -/
def cutoffFloor (σ b g E w : PTm n) : PTm n :=
  tailIndex σ zero b*stride zero b+tailIndex σ one g*stride one g+
    scaleSum (stride one b) (stride one b*num 17) (stride one b*num 17) E+
    scaleSum (rate b zero) (mass b zero) (mass b zero) (unit w)

/-- The part of the shell inequality that does not depend on the cutoff exponent. -/
def slack (g w μ : PTm n) : PTm n := num 4*g+two*w+μ+num 9

/-- The binary logarithm `τ` of the cutoff exponent. -/
def cutoffLog (t₀ g w μ : PTm n) : PTm n := t₀+slack g w μ+num 5

/-- The binary logarithm `δ` of the denominator of the forward step. -/
def stepLog (τ g w μ : PTm n) : PTm n := num 3*(τ+g)+w+μ+num 3

/-- The precision `v` of the values of the principal table. -/
def valuePrecision (δ w : PTm n) : PTm n := δ+w+two

/-! ## The mesh -/

theorem mesh_large (q J g σ : PTm n) :
    Γ ⊢[PRAAx] le (meshThreshold σ g) (meshExponent q J g σ) :=
  le_trans (le_add_right _ _) (le_add_right _ _)

theorem mesh_taylor (q J g σ : PTm n) :
    Γ ⊢[PRAAx] le (magnitude q J*outerNumerator J*outerNumerator J*outerNumerator J*unit σ)
      (unit (meshExponent q J g σ)) :=
  le_trans (paid (magnitude q J*outerNumerator J*outerNumerator J*outerNumerator J) σ)
    (unit_monotone (le_trans (le_add_left _ (meshThreshold σ g)) (le_add_right _ g)))

theorem mesh_gap (q J g σ : PTm n) : Γ ⊢[PRAAx] le g (unit (meshExponent q J g σ)) :=
  le_trans (le_unit g) (unit_monotone (le_add_left g _))

/-! ## The cutoff above its floors -/

/-- `2^x ≤ 2^(t·g)` for `x ≤ t` and `1 ≤ g`. -/
theorem below_cutoff (g t x : PTm n) (hg : Γ ⊢[PRAAx] le one g) (h : Γ ⊢[PRAAx] le x t) :
    Γ ⊢[PRAAx] le (unit x) (cutoff g t) :=
  unit_monotone (le_trans h (le_congr (Common.mul_one_right t) (.eqRefl _) (mul_le_mul_left t hg)))

theorem threshold_at_eq (R A B E : PTm n) :
    Γ ⊢[PRAAx] thresholdAt R A B E ≐ unit (scaleSum R A B E) :=
  (unit_sum (highScaleAt R A B E*R) (lowScaleAt R A B E*R)).eqSymm

theorem cutoff_stage_zero (σ b g E w t : PTm n) (hg : Γ ⊢[PRAAx] le one g)
    (ht : Γ ⊢[PRAAx] le (cutoffFloor σ b g E w) t) :
    Γ ⊢[PRAAx] le (stage (tailIndex σ zero b) zero b) (cutoff g t) :=
  below_cutoff g t (tailIndex σ zero b*stride zero b) hg
    (le_trans (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _))) ht)

theorem cutoff_stage_one (σ b g E w t : PTm n) (hg : Γ ⊢[PRAAx] le one g)
    (ht : Γ ⊢[PRAAx] le (cutoffFloor σ b g E w) t) :
    Γ ⊢[PRAAx] le (stage (tailIndex σ one g) one g) (cutoff g t) :=
  below_cutoff g t (tailIndex σ one g*stride one g) hg
    (le_trans (le_trans (le_add_left _ (tailIndex σ zero b*stride zero b))
      (le_trans (le_add_right _ _) (le_add_right _ _))) ht)

theorem cutoff_threshold (σ b g E w t : PTm n) (hg : Γ ⊢[PRAAx] le one g)
    (ht : Γ ⊢[PRAAx] le (cutoffFloor σ b g E w) t) :
    Γ ⊢[PRAAx] le (threshold b E) (cutoff g t) :=
  le_congr (threshold_at_eq _ _ _ _).eqSymm (.eqRefl _)
    (below_cutoff g t (scaleSum (stride one b) (stride one b*num 17) (stride one b*num 17) E) hg
      (le_trans (le_trans
        (le_add_left _ (tailIndex σ zero b*stride zero b+tailIndex σ one g*stride one g))
        (le_add_right _ _)) ht))

theorem cutoff_moment (σ b g E w t : PTm n) (hg : Γ ⊢[PRAAx] le one g)
    (ht : Γ ⊢[PRAAx] le (cutoffFloor σ b g E w) t) :
    Γ ⊢[PRAAx] le (thresholdAt (rate b zero) (mass b zero) (mass b zero) (unit w)) (cutoff g t) :=
  le_congr (threshold_at_eq _ _ _ _).eqSymm (.eqRefl _)
    (below_cutoff g t (scaleSum (rate b zero) (mass b zero) (mass b zero) (unit w)) hg
      (le_trans (le_add_left _ _) ht))

/-- The floor is below the cutoff exponent `2^τ`. -/
theorem floor_le_exponent (t₀ g w μ : PTm n) : Γ ⊢[PRAAx] le t₀ (unit (cutoffLog t₀ g w μ)) :=
  le_trans (le_trans (le_add_right t₀ (slack g w μ)) (le_add_right _ (num 5))) (le_unit _)

/-! ## The shell -/

/-- The linear inequality behind the shell: `4 + g + v ≤ 2^τ`. -/
theorem shell_exponent (t₀ g w μ : PTm n) :
    Γ ⊢[PRAAx] le (num 4+(g+valuePrecision (stepLog (cutoffLog t₀ g w μ) g w μ) w))
      (unit (cutoffLog t₀ g w μ)) :=
  le_trans (by ipra_le 29 * 𝔞 t₀ + 28 * 𝔞 (slack g w μ) + 17
      using (dsimp only [valuePrecision, stepLog, cutoffLog, slack]; ipra_simps; ring))
    (le_congr (.eqRefl _) (pw_add_numeral 2 5 (t₀+slack g w μ)).eqSymm
      (mul_le_mul_right (num 32) (succ_le_unit (t₀+slack g w μ))))

/-- The shell hypothesis from the linear inequality. -/
theorem shell_pay (g v t : PTm n) (h : Γ ⊢[PRAAx] le (num 4+(g+v)) t) :
    Γ ⊢[PRAAx] le (tailCost (one+one) g*unit v) (unit t) := by
  dsimp only [tailCost]
  ipra_le sl (unit_monotone h) + (2 * sl (unit_positive g) + 6 * 𝔞 (unit g)) * 𝔞 (unit v)
    with natEq ((unit_sum (num 4) (g+v)).eqTrans
      (congrMul (show Γ ⊢[PRAAx] unit (num 4) ≐ num 16 from pw_numeral 2 4) (unit_sum g v)))

/-! ## The payments of the forward step -/

/-- `2·B·(1+B)·U ≤ 4·Y²·U` for `B ≤ Y` and `1 ≤ Y`. -/
theorem square_core (B Y U : PTm n) (hB : Γ ⊢[PRAAx] le B Y) (hY : Γ ⊢[PRAAx] le one Y) :
    Γ ⊢[PRAAx] le ((two*B*(one+B))*U) ((num 4*Y*Y)*U) := by
  ipra_le (2 * 𝔞 B * sl hY + 2 * (2 * 𝔞 Y + 𝔞 B) * sl hB) * 𝔞 U

/-- `2·B²·(1+B)·U ≤ 4·Y³·U` for `B ≤ Y` and `1 ≤ Y`. -/
theorem cube_core (B Y U : PTm n) (hB : Γ ⊢[PRAAx] le B Y) (hY : Γ ⊢[PRAAx] le one Y) :
    Γ ⊢[PRAAx] le ((two*(B*B)*(one+B))*U) ((num 4*Y*Y*Y)*U) := by
  ipra_le (2 * 𝔞 B ^ 2 * sl hY + 2 * (2 * 𝔞 Y ^ 2 + 2 * 𝔞 Y * 𝔞 B + 𝔞 B ^ 2) * sl hB) * 𝔞 U

/-- `34·X + 28·(1+B) ≤ 64·X` for `1+B ≤ X`. -/
theorem sum_core (B X : PTm n) (h : Γ ⊢[PRAAx] le (one+B) X) :
    Γ ⊢[PRAAx] le (num 34*X+num 28*(one+B)) (num 64*X) := by
  ipra_le 28 * sl h + 2 * 𝔞 X

/-- The payment of the increment from its two parts. -/
theorem delta_core (B D X U P : PTm n)
    (first : Γ ⊢[PRAAx] le ((two*(B*B)*(one+B))*U) D)
    (second : Γ ⊢[PRAAx] le ((num 34*X+num 28*(one+B))*(D*U)) P) :
    Γ ⊢[PRAAx] le ((num 34*(D*D)*X+(two*((B*B)*P+num 14*(D*D)))*(one+B))*U) (two*(D*P)) := by
  ipra_le 𝔞 D * sl second + 𝔞 P * sl first

/-- The cap `B = 2^τ·g` is at most `2^(τ+g)`. -/
theorem cap_le (τ g : PTm n) : Γ ⊢[PRAAx] le (unit τ*g) (unit (τ+g)) :=
  le_congr (.eqRefl _) (unit_sum τ g).eqSymm (mul_le_mul_left (unit τ) (le_unit g))

/-- `B ≤ D`. -/
theorem cap_le_step (τ g w μ : PTm n) : Γ ⊢[PRAAx] le (unit τ*g) (unit (stepLog τ g w μ)) :=
  le_trans (cap_le τ g)
    (unit_monotone (le_of_eq_add (d := two*(τ+g)+w+μ+num 3) (by dsimp only [stepLog]; ipra_ring)))

/-- The payment of the logarithm: `2·B·(1+B)·2^w ≤ D`. -/
theorem log_pay (τ g w μ : PTm n) :
    Γ ⊢[PRAAx] le ((two*(unit τ*g)*(one+unit τ*g))*unit w) (unit (stepLog τ g w μ)) :=
  le_trans (square_core (unit τ*g) (unit (τ+g)) (unit w) (cap_le τ g) (unit_positive _))
    (le_congr ((unit_sum₄ two (τ+g) (τ+g) w).eqTrans
      (congrMul (congrMul (congrMul unit_two (.eqRefl _)) (.eqRefl _)) (.eqRefl _))) (.eqRefl _)
      (unit_monotone (le_of_eq_add (d := (τ+g)+μ+one) (by dsimp only [stepLog]; ipra_ring))))

/-- The payment of the mesh: `x·2^w ≤ D` for `x ≤ 2^μ`. -/
theorem mesh_pay (τ g w μ x : PTm n) (hx : Γ ⊢[PRAAx] le x (unit μ)) :
    Γ ⊢[PRAAx] le (x*unit w) (unit (stepLog τ g w μ)) :=
  le_trans (mul_le_mul_right (unit w) hx)
    (le_congr (unit_sum μ w) (.eqRefl _)
      (unit_monotone (le_of_eq_add (d := num 3*(τ+g)+num 3)
        (by dsimp only [stepLog]; ipra_ring))))

/-- The payment of the values: `8·D·2^w = 2·2^v`. -/
theorem value_pay (δ w : PTm n) :
    Γ ⊢[PRAAx] le ((unit δ*(num 4+num 4))*unit w) (two*unit (valuePrecision δ w)) := by
  dsimp only [valuePrecision]
  ipra_le 0 with 2 * natEq ((unit_sum (δ+w) two).eqTrans (congrMul (unit_sum δ w) unit_two))

theorem value_precision_le (δ w : PTm n) : Γ ⊢[PRAAx] le w (valuePrecision δ w) :=
  le_trans (le_add_left w δ) (le_add_right _ two)

/-- The payment of the increment, for a precision `p ≥ 6 + B + δ + w`. -/
theorem delta_pay (τ g w μ p : PTm n)
    (hp : Γ ⊢[PRAAx] le (num 6+(unit τ*g+stepLog τ g w μ+w)) p) :
    Γ ⊢[PRAAx] le
      ((num 34*(unit (stepLog τ g w μ)*unit (stepLog τ g w μ))*cutoff g (unit τ)+
          (two*(((unit τ*g)*(unit τ*g))*unit p+
            num 14*(unit (stepLog τ g w μ)*unit (stepLog τ g w μ))))*(one+unit τ*g))*unit w)
      (two*(unit (stepLog τ g w μ)*unit p)) :=
  delta_core (unit τ*g) (unit (stepLog τ g w μ)) (unit (unit τ*g)) (unit w) (unit p)
    (le_trans (cube_core (unit τ*g) (unit (τ+g)) (unit w) (cap_le τ g) (unit_positive _))
      (le_congr ((unit_sum₅ two (τ+g) (τ+g) (τ+g) w).eqTrans
        (congrMul (congrMul (congrMul (congrMul unit_two (.eqRefl _)) (.eqRefl _)) (.eqRefl _))
          (.eqRefl _))) (.eqRefl _)
        (unit_monotone (le_of_eq_add (d := μ+one) (by dsimp only [stepLog]; ipra_ring)))))
    (by ipra_le sl (unit_monotone hp) +
          (28 * sl (succ_le_unit (unit τ*g)) + 2 * 𝔞 (unit (unit τ*g))) *
            𝔞 (unit (stepLog τ g w μ)*unit w)
        with natEq ((unit_sum (num 6) (unit τ*g+stepLog τ g w μ+w)).eqTrans
          (congrMul (show Γ ⊢[PRAAx] unit (num 6) ≐ num 64 from pw_numeral 2 6)
            (unit_sum₃ (unit τ*g) (stepLog τ g w μ) w))))

/-! ## The precisions of the error -/

theorem pay_floor (M J ρ : PTm n) :
    Γ ⊢[PRAAx] le (num 4*(two*poleDenominator M)) (unit (payment M J ρ)) :=
  le_trans (le_trans (by ipra_le 8 * 𝔞 (two*poleDenominator M))
      (le_trans (le_add_right _ _) (le_add_right _ _)))
    (le_trans (le_unit_length (principalCost M J)) (unit_monotone (le_add_left _ ρ)))

theorem accuracy_floor (q J N ρ : PTm n) :
    Γ ⊢[PRAAx] le (num 8*N) (unit (accuracy q J N ρ)) :=
  le_trans (le_add_right (num 8*N) (taylorCost q J N))
    (le_trans (le_unit_length _) (unit_monotone (le_add_left _ ρ)))

theorem euler_scale_positive (q N ρ : PTm n) : Γ ⊢[PRAAx] le one (eulerScale q N ρ) :=
  Common.one_le_succ _

/-! ## The length of the principal prefix -/

/-- `2^steps ≤ length q J L steps` for every witness length `L`. -/
theorem length_lower (q J L steps : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (unit steps) (length q J L steps) :=
  le_trans (unit_monotone (by ipra_le 2 * 𝔞 (shell q J L) + 𝔞 steps))
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hq))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerScheduleTerms
