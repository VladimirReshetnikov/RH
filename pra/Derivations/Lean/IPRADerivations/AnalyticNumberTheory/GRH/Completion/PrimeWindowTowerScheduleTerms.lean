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
      (unit (cutoffLog t₀ g w μ)) := by
  have grow : Γ ⊢[PRAAx] le (succ (t₀+slack g w μ)*num 32) (unit (t₀+slack g w μ+num 5)) :=
    le_congr (.eqRefl _) (pw_add_numeral 2 5 (t₀+slack g w μ)).eqSymm
      (mul_le_mul_right (num 32) (succ_le_unit (t₀+slack g w μ)))
  have linear : Γ ⊢[PRAAx]
      le (num 4+(g+valuePrecision (stepLog (cutoffLog t₀ g w μ) g w μ) w))
        (succ (t₀+slack g w μ)*num 32) := by
    refine le_of_eq_add (d := num 29*t₀+num 28*slack g w μ+num 17) ?_
    dsimp only [valuePrecision, stepLog, cutoffLog, slack]
    ipra_ring
  exact le_trans linear grow

/-- The shell hypothesis from the linear inequality. -/
theorem shell_pay (g v t : PTm n) (h : Γ ⊢[PRAAx] le (num 4+(g+v)) t) :
    Γ ⊢[PRAAx] le (tailCost (one+one) g*unit v) (unit t) := by
  have two_le : Γ ⊢[PRAAx] le two (two*unit g) :=
    le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two (unit_positive g))
  have widen : Γ ⊢[PRAAx]
      le ((one+one)*(two*(two*unit g))+two*unit g) (num 16*unit g) :=
    le_of_eq_add (d := num 6*unit g) (by ipra_ring)
  have cost : Γ ⊢[PRAAx] le (tailCost (one+one) g) (num 16*unit g) :=
    le_trans (add_le_add_left ((one+one)*(two*(two*unit g))) two_le) widen
  have sixteen : Γ ⊢[PRAAx] unit (num 4+(g+v)) ≐ num 16*(unit g*unit v) :=
    (pw_add two (num 4) (g+v)).eqTrans (congrMul (pw_numeral 2 4) (unit_sum g v))
  have assoc : Γ ⊢[PRAAx] num 16*(unit g*unit v) ≐ (num 16*unit g)*unit v := by ipra_ring
  exact le_trans (mul_le_mul_right (unit v) cost)
    (le_congr (sixteen.eqTrans assoc) (.eqRefl _) (unit_monotone h))

/-! ## The payments of the forward step -/

/-- `2·B·(1+B)·U ≤ 4·Y²·U` for `B ≤ Y` and `1 ≤ Y`. -/
theorem square_core (B Y U : PTm n) (hB : Γ ⊢[PRAAx] le B Y) (hY : Γ ⊢[PRAAx] le one Y) :
    Γ ⊢[PRAAx] le ((two*B*(one+B))*U) ((num 4*Y*Y)*U) := by
  have product : Γ ⊢[PRAAx] le (two*B*(one+B)) (two*Y*(Y+Y)) :=
    Common.mul_le_mul (mul_le_mul_left two hB) (Common.add_le_add hY hB)
  have shape : Γ ⊢[PRAAx] two*Y*(Y+Y) ≐ num 4*Y*Y := by ipra_ring
  exact mul_le_mul_right U (le_congr (.eqRefl _) shape product)

/-- `2·B²·(1+B)·U ≤ 4·Y³·U` for `B ≤ Y` and `1 ≤ Y`. -/
theorem cube_core (B Y U : PTm n) (hB : Γ ⊢[PRAAx] le B Y) (hY : Γ ⊢[PRAAx] le one Y) :
    Γ ⊢[PRAAx] le ((two*(B*B)*(one+B))*U) ((num 4*Y*Y*Y)*U) := by
  have product : Γ ⊢[PRAAx] le (two*(B*B)*(one+B)) (two*(Y*Y)*(Y+Y)) :=
    Common.mul_le_mul (mul_le_mul_left two (Common.mul_le_mul hB hB)) (Common.add_le_add hY hB)
  have shape : Γ ⊢[PRAAx] two*(Y*Y)*(Y+Y) ≐ num 4*Y*Y*Y := by ipra_ring
  exact mul_le_mul_right U (le_congr (.eqRefl _) shape product)

/-- `34·X + 28·(1+B) ≤ 64·X` for `1+B ≤ X`. -/
theorem sum_core (B X : PTm n) (h : Γ ⊢[PRAAx] le (one+B) X) :
    Γ ⊢[PRAAx] le (num 34*X+num 28*(one+B)) (num 64*X) := by
  have widen : Γ ⊢[PRAAx] le (num 34*X+num 28*X) (num 64*X) :=
    le_of_eq_add (d := two*X) (by ipra_ring)
  exact le_trans (add_le_add_left (num 34*X) (mul_le_mul_left (num 28) h)) widen

/-- The payment of the increment from its two parts. -/
theorem delta_core (B D X U P : PTm n)
    (first : Γ ⊢[PRAAx] le ((two*(B*B)*(one+B))*U) D)
    (second : Γ ⊢[PRAAx] le ((num 34*X+num 28*(one+B))*(D*U)) P) :
    Γ ⊢[PRAAx] le ((num 34*(D*D)*X+(two*((B*B)*P+num 14*(D*D)))*(one+B))*U) (two*(D*P)) := by
  have split : Γ ⊢[PRAAx]
      (num 34*(D*D)*X+(two*((B*B)*P+num 14*(D*D)))*(one+B))*U ≐
        D*((num 34*X+num 28*(one+B))*(D*U))+((two*(B*B)*(one+B))*U)*P := by ipra_ring
  have total : Γ ⊢[PRAAx] D*P+D*P ≐ two*(D*P) := by ipra_ring
  exact le_congr split.eqSymm total
    (Common.add_le_add (mul_le_mul_left D second) (mul_le_mul_right P first))

/-- The cap `B = 2^τ·g` is at most `2^(τ+g)`. -/
theorem cap_le (τ g : PTm n) : Γ ⊢[PRAAx] le (unit τ*g) (unit (τ+g)) :=
  le_congr (.eqRefl _) (unit_sum τ g).eqSymm (mul_le_mul_left (unit τ) (le_unit g))

/-- `B ≤ D`. -/
theorem cap_le_step (τ g w μ : PTm n) : Γ ⊢[PRAAx] le (unit τ*g) (unit (stepLog τ g w μ)) :=
  le_trans (cap_le τ g)
    (unit_monotone (le_of_eq_add (d := two*(τ+g)+w+μ+num 3) (by dsimp only [stepLog]; ipra_ring)))

/-- The payment of the logarithm: `2·B·(1+B)·2^w ≤ D`. -/
theorem log_pay (τ g w μ : PTm n) :
    Γ ⊢[PRAAx] le ((two*(unit τ*g)*(one+unit τ*g))*unit w) (unit (stepLog τ g w μ)) := by
  have power : Γ ⊢[PRAAx]
      unit (two+(τ+g)+(τ+g)+w) ≐ (num 4*unit (τ+g)*unit (τ+g))*unit w :=
    (unit_sum₄ two (τ+g) (τ+g) w).eqTrans
      (congrMul (congrMul (congrMul unit_two (.eqRefl _)) (.eqRefl _)) (.eqRefl _))
  have exponent : Γ ⊢[PRAAx] le (two+(τ+g)+(τ+g)+w) (stepLog τ g w μ) :=
    le_of_eq_add (d := (τ+g)+μ+one) (by dsimp only [stepLog]; ipra_ring)
  exact le_trans (square_core (unit τ*g) (unit (τ+g)) (unit w) (cap_le τ g) (unit_positive _))
    (le_congr power (.eqRefl _) (unit_monotone exponent))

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
  have power : Γ ⊢[PRAAx] unit (valuePrecision δ w) ≐ unit δ*unit w*num 4 :=
    (pw_add_numeral 2 2 (δ+w)).eqTrans (congrMul (unit_sum δ w) (.eqRefl _))
  have same : Γ ⊢[PRAAx]
      two*(unit δ*unit w*num 4) ≐ (unit δ*(num 4+num 4))*unit w+zero := by ipra_ring
  exact le_congr (.eqRefl _) (congrMul (.eqRefl two) power.eqSymm) (le_of_eq_add (d := zero) same)

theorem value_precision_le (δ w : PTm n) : Γ ⊢[PRAAx] le w (valuePrecision δ w) :=
  le_trans (le_add_left w δ) (le_add_right _ two)

/-- The payment of the increment, for a precision `p ≥ 6 + B + δ + w`. -/
theorem delta_pay (τ g w μ p : PTm n)
    (hp : Γ ⊢[PRAAx] le (num 6+(unit τ*g+stepLog τ g w μ+w)) p) :
    Γ ⊢[PRAAx] le
      ((num 34*(unit (stepLog τ g w μ)*unit (stepLog τ g w μ))*cutoff g (unit τ)+
          (two*(((unit τ*g)*(unit τ*g))*unit p+
            num 14*(unit (stepLog τ g w μ)*unit (stepLog τ g w μ))))*(one+unit τ*g))*unit w)
      (two*(unit (stepLog τ g w μ)*unit p)) := by
  have power : Γ ⊢[PRAAx]
      unit (two+(τ+g)+(τ+g)+(τ+g)+w) ≐ (num 4*unit (τ+g)*unit (τ+g)*unit (τ+g))*unit w :=
    (unit_sum₅ two (τ+g) (τ+g) (τ+g) w).eqTrans
      (congrMul (congrMul (congrMul (congrMul unit_two (.eqRefl _)) (.eqRefl _)) (.eqRefl _))
        (.eqRefl _))
  have exponent : Γ ⊢[PRAAx] le (two+(τ+g)+(τ+g)+(τ+g)+w) (stepLog τ g w μ) :=
    le_of_eq_add (d := μ+one) (by dsimp only [stepLog]; ipra_ring)
  have first : Γ ⊢[PRAAx]
      le ((two*((unit τ*g)*(unit τ*g))*(one+unit τ*g))*unit w) (unit (stepLog τ g w μ)) :=
    le_trans (cube_core (unit τ*g) (unit (τ+g)) (unit w) (cap_le τ g) (unit_positive _))
      (le_congr power (.eqRefl _) (unit_monotone exponent))
  have successor : Γ ⊢[PRAAx] succ (unit τ*g) ≐ one+unit τ*g := by ipra_ring
  have below : Γ ⊢[PRAAx] le (one+unit τ*g) (unit (unit τ*g)) :=
    le_congr successor (.eqRefl _) (succ_le_unit (unit τ*g))
  have sixtyfour : Γ ⊢[PRAAx]
      unit (num 6+(unit τ*g+stepLog τ g w μ+w)) ≐
        num 64*(unit (unit τ*g)*unit (stepLog τ g w μ)*unit w) :=
    (pw_add two (num 6) (unit τ*g+stepLog τ g w μ+w)).eqTrans
      (congrMul (pw_numeral 2 6) (unit_sum₃ (unit τ*g) (stepLog τ g w μ) w))
  have assoc : Γ ⊢[PRAAx]
      num 64*(unit (unit τ*g)*unit (stepLog τ g w μ)*unit w) ≐
        (num 64*unit (unit τ*g))*(unit (stepLog τ g w μ)*unit w) := by ipra_ring
  have second : Γ ⊢[PRAAx]
      le ((num 34*unit (unit τ*g)+num 28*(one+unit τ*g))*(unit (stepLog τ g w μ)*unit w))
        (unit p) :=
    le_trans (mul_le_mul_right _ (sum_core (unit τ*g) (unit (unit τ*g)) below))
      (le_congr (sixtyfour.eqTrans assoc) (.eqRefl _) (unit_monotone hp))
  exact delta_core (unit τ*g) (unit (stepLog τ g w μ)) (unit (unit τ*g)) (unit w) (unit p)
    first second

/-! ## The precisions of the error -/

theorem pay_floor (M J ρ : PTm n) :
    Γ ⊢[PRAAx] le (num 4*(two*poleDenominator M)) (unit (payment M J ρ)) := by
  have first : Γ ⊢[PRAAx]
      le (num 4*(two*poleDenominator M)) (num 12*(two*poleDenominator M)) :=
    le_of_eq_add (d := num 8*(two*poleDenominator M)) (by ipra_ring)
  have second : Γ ⊢[PRAAx] le (num 12*(two*poleDenominator M)) (principalCost M J) :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  exact le_trans (le_trans first second)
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
    Γ ⊢[PRAAx] le (unit steps) (length q J L steps) := by
  have exponent : Γ ⊢[PRAAx] le steps (two*(shell q J L+steps)) :=
    le_of_eq_add (d := two*shell q J L+steps) (by ipra_ring)
  have scale : Γ ⊢[PRAAx]
      le (unit (two*(shell q J L+steps))) (q*unit (two*(shell q J L+steps))) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hq)
  exact le_trans (unit_monotone exponent) scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerScheduleTerms
