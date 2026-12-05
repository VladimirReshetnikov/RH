import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogStability

/-! Compare two original finite Euler prefixes by the triangular recurrence
at the same named Dirichlet observations. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogCauchy

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianRationalQuotientPerturbation (quotient)
open RetainedMobiusRightStripLower (denominatorLinear)
open RetainedFractionalNameInverse (denominator_positive sample_lower)
open RetainedVaryingEulerCutoff (data)
open RetainedVaryingEulerCutoffClock (cutoffClock)
open RetainedVaryingEulerLogRecurrence (namedClock namedCutoff factorError)
open RetainedVaryingEulerLogQuotient (euler_moment_against_refined_quotient quotient_lower_part_distance)
open RetainedVaryingEulerLogStability (eulerHead eulerHeadBody eulerHeadData lowerError lower_fold_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original Euler sampling packet at the indicated cutoff and clock. -/
def sampleData (q o a b u v den floor X p : PTm n) : PTm n :=
  data q o (p+num 552) p (cutoffClock X (floor+p) p a b u v den) p a b u v den

/-- The quotient estimate for one cutoff after division by the common
strict-right denominator. -/
def recurrenceError (b k : PTm n) : PTm n :=
  (two*denominatorLinear b)*(succ k*factorError b k+two)

/-- The total radius numerator when the lower orders agree to A units. -/
def stepError (b k A : PTm n) : PTm n :=
  two*recurrenceError b k+(two*denominatorLinear b)*(k*lowerError b k A)

/-- At independently refined cutoffs and clocks, the first k Euler
moments control the comparison of the next moment. The Dirichlet
samples at both ends have exactly the same name and precision. -/
theorem distance_at_order (s q o a b u v den floor X Y p t k A : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hX : Γ ⊢[PRAAx] le (namedCutoff s b k) X)
    (hY : Γ ⊢[PRAAx] le (namedCutoff s b k) Y)
    (hp : Γ ⊢[PRAAx] le (namedClock s X b k) p)
    (ht : Γ ⊢[PRAAx] le (namedClock s Y b k) t)
    (hPrec : Γ ⊢[PRAAx] le (two*denominatorLinear b) (unit s)) :
    let x := sampleData q o a b u v den floor X p
    let y := sampleData q o a b u v den floor Y t
    (Γ ⊢[PRAAx] termsDistance eulerHeadBody eulerHeadBody k (eulerHeadData X p x) (eulerHeadData Y t y) A (unit s)) →
    (Γ ⊢[PRAAx] distanceBounded (eulerHead k X p x) (eulerHead k Y t y) (stepError b k A) (unit s)) := by
  intro x y h
  let D := two*denominatorLinear b
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ Common.one_le_two (denominator_positive b)
  have hb := hs.andE₂.andE₂.andE₁
  have ha := hs.andE₂.andE₂.andE₂.andE₁
  have gap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap b a b :=
    .andI (le_trans (le_succ_self b) ha) (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b ha))
  have lower := sample_lower s q o a b u v den b hs hb gap hPrec
  have hE := unit_positive (Γ := Γ) s
  have left := euler_moment_against_refined_quotient s q o a b u v den floor X k p hs hX hp hPrec
  have right := euler_moment_against_refined_quotient s q o a b u v den floor Y k t hs hY ht hPrec
  have fold := lower_fold_distance s q o a b u v den k X Y p t x y A (unit s) hs hE h
  let U := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den (succ k))
  have mid := quotient_lower_part_distance U _ _ _ _ _ D hE hD lower fold
  have path := distance_triangle_same _ _ _ _ _ _ hE
    (distance_triangle_same _ _ _ _ _ _ hE left mid)
    (distance_symmetric _ _ _ _ hE right)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold stepError recurrenceError D; ipra_ring) (.eqRefl _) path

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogCauchy
