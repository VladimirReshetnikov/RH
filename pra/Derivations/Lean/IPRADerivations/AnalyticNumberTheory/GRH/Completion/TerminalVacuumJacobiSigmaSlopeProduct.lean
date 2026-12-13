import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSlopePhase

/-! Bound the product of the origin quotient and the Hermitian
factor at the same small point. Both factors are evaluated at the
native multiplication clock. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFastValueCut (exponent name_canonical)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_at)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (canonical qmul_canonical)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalReciprocal (qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianReciprocalHorner (qmul_one_right)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiHermitianSection (factorData)
open TerminalVacuumJacobiSigmaUnweightedRate (radius clock unweighted_ratio)
open TerminalVacuumJacobiSigmaUnweightedRatio (quotientF quotient)
open TerminalVacuumJacobiSigmaWeightDecay (cost)
open TerminalVacuumJacobiSigmaWeightFactor (factor_close)
open TerminalVacuumJacobiSignedGeometry (size)
open private recode_fixed from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiQuotientName
open private factor_bound from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaWeightProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product (f g : PR 2) (x y j C A B t : PTm n) :
    let k := exponent (multiplyModulus f g x y) j
    (Γ ⊢[PRAAx] canonical (ap2 f k x)) →
    (Γ ⊢[PRAAx] bounded (ap2 f k x) C one) →
    (Γ ⊢[PRAAx] distanceBounded (ap2 f k x) qone A (unit t)) →
    (Γ ⊢[PRAAx] distanceBounded (ap2 g k y) qone B (unit t)) →
    (Γ ⊢[PRAAx] distanceBounded (ap2 (multiplyF f g) j (multiplyData f g x y)) qone (C*B+A) (unit t)) := by
  intro k can cap left right
  have hU := unit_positive (Γ := Γ) t
  have e := (multiply_at (Γ := Γ) f g x y j).eqTrans
    (recode_fixed _ (qmul_canonical (ap2 f k x) (ap2 g k y)))
  have h := distance_congr e.eqSymm (qmul_one_right _ can) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hU cap right)
  exact distance_triangle_same _ _ _ _ _ _ hU h left

abbrev innerF := multiplyF tF quotientF
def inner (m d H : PTm n) (a b : ZT n) :=
  multiplyData tF quotientF (factorData (two*m) d a b) (quotient m d H a b)

theorem inner_close (m d H t j : PTm n) (a b : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H)
    (step : Γ ⊢[PRAAx] le one (size a b))
    (s₀ : Γ ⊢[PRAAx] le (unit t*size a b) m)
    (s₁ : Γ ⊢[PRAAx] le (unit (radius d H t)*size a b) m)
    (h₀ : Γ ⊢[PRAAx] le t j) (h₁ : Γ ⊢[PRAAx] le (clock m d H t a b) j) :
    Γ ⊢[PRAAx] distanceBounded (ap2 innerF j (inner m d H a b)) qone (two*one+cost (one+d)) (unit t) := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hm
  refine product tF quotientF _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · exact name_canonical _ _ _ _
  · exact factor_bound _ _ _ _ _ hN hd
  · exact factor_close _ _ _ _ _ _ hm hd s₀ (le_trans h₀ (le_add_right _ _))
  exact unweighted_ratio _ _ _ _ _ _ _ hm hd hH step s₁ (le_trans h₁ (le_add_right _ _))

#print axioms product
#print axioms inner_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeProduct
