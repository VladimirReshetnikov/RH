import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaWeightProduct

/-! A uniform modulus at one for the compensating sigma weight.
Both the step radius and the minimum clock depend only on the
discriminant, the fixed band height and the requested precision. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaWeightRate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyModulus)
open GaussianNameBounds (subst_U)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiChartTransitionInverse (inverseF)
open TerminalVacuumJacobiSigmaChartModulus (subst_damping subst_undo subst_precision)
open TerminalVacuumJacobiSigmaNormalize (damping damping_name undo undo_name undo_damping weightF weight)
open TerminalVacuumJacobiSigmaUnitRate (precision normalized)
open TerminalVacuumJacobiSigmaWeightProduct (pairF pairData charge product_close)
open TerminalVacuumJacobiSignedGeometry (size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bits (d H t : PTm n) := precision inverseF tF (undo d H) (damping d H) t
def radius (d H t : PTm n) := bits d H t+binaryLength ((charge d H+two)*unit (bits d H t))

ipra_subst TerminalVacuumJacobiSigmaWeightDecay.cost
ipra_subst TerminalVacuumJacobiSigmaWeightGauge.error [TerminalVacuumJacobiSigmaWeightPhase.cost,
  TerminalVacuumJacobiSignedPhaseLinear.budget,TerminalVacuumJacobiPhaseLinear.budget,
  CharacterRootConjugateComplement.conjugateBudget,CharacterRootComplement.complementProductBudget,
  CharacterRootPhaseCutoffs.productBudget,GaussianRadiusExponentialLipschitzRate.subst_factor,
  TwistThetaPiFrozenArgument.subst_scaleRadius,pw]
ipra_subst charge
ipra_subst bits
ipra_subst radius

theorem weight_close (m d H t j : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (small : Γ ⊢[PRAAx] le (unit (radius d H t)*size u v) m)
    (late : Γ ⊢[PRAAx] le (radius d H t) j) :
    Γ ⊢[PRAAx] distanceBounded (ap2 weightF j (weight m d H u v)) qone one (unit t) := by
  let p := bits d H t
  let r := radius d H t
  let k := exponent (multiplyModulus inverseF pairF (undo d H) (pairData m d H u v)) j
  have near := product_close m d H r k u v hm hd small (le_trans late (le_add_right _ _))
  have paid : Γ ⊢[PRAAx] le ((charge d H+two)*unit p) (unit r) :=
    le_trans (binary_length_correct _).andE₁ (unit_monotone (le_add_left _ _))
  have fit : Γ ⊢[PRAAx] le ((charge d H+two)*unit p) ((one+two)*unit r) :=
    le_trans paid (by ipra_le!)
  exact normalized inverseF tF pairF (undo d H) (damping d H) (pairData m d H u v) t j
    (undo_name d H hd) (damping_name d H hd) (undo_damping d H hd)
    (le_trans (le_add_right _ _) late)
    (distance_radius_mono _ _ _ _ _ _ (unit_positive r) (unit_positive p) fit near)

#print axioms weight_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaWeightRate
