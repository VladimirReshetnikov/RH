import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSlopeAbsolute

/-! The translated difference quotient actually tends to the
signed reciprocal Hermitian factor. This gives an absolute dyadic
error bound at every sufficiently late sample. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeLimit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_canonical)
open GaussianNameEquivalence (crossEquivalent)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiHermitianSection (inverseF inverseData)
open TerminalVacuumJacobiNamedLattice (phaseF)
open TerminalVacuumJacobiNamedPhaseAdd (data)
open TerminalVacuumJacobiSigmaPeriodSign (signBit)
open TerminalVacuumJacobiSigmaSlopeAbsolute (precision absolute)
open TerminalVacuumJacobiSigmaSlopeQuotient (shifted shifted_name relativeF relative)
open TerminalVacuumJacobiSigmaSlopeTransfer (relative_close)
open TerminalVacuumJacobiSigmaSlopeValue (valueF value value_name dual_name value_unit)
open TerminalVacuumJacobiSigmaUnweightedRatio (quotientF)
open TerminalVacuumJacobiSignedGeometry (size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bits (d t : PTm n) (u v : ZT n) := precision valueF (value d u v) t
def radius (d H t : PTm n) (u v : ZT n) :=
  TerminalVacuumJacobiSigmaSlopeTransfer.radius d H (bits d t u v) u v
def clock (m d H t : PTm n) (a b u v : ZT n) :=
  let p := bits d t u v
  p+TerminalVacuumJacobiSigmaSlopeTransfer.clock m d H p a b u v

theorem quotient_limit (m d H t j : PTm n) (a b u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H)
    (step : Γ ⊢[PRAAx] le one (size a b))
    (small : Γ ⊢[PRAAx] le (unit (radius d H t u v)*size a b) m)
    (late : Γ ⊢[PRAAx] le (clock m d H t a b u v) j) :
    Γ ⊢[PRAAx] distanceBounded (ap2 quotientF j (shifted m d H a b u v))
      (ap2 valueF j (value d u v)) one (unit t) := by
  let x := value d u v
  let y := relative m d H a b u v
  let z := shifted m d H a b u v
  let k := exponent (multiplyModulus valueF relativeF x y) j
  have pair : Γ ⊢[PRAAx] crossEquivalent quotientF (multiplyF valueF relativeF)
      z (multiplyData valueF relativeF x y) := by
    ipra_name_ring with [value_name d u v hd,dual_name d u v hd,value_unit d u v hd,
      shifted_name m d H a b u v hm hd step] using [relativeF,relative,x,y,z]
  have can := multiply_canonical (Γ := Γ) phaseF inverseF (data two (ZT.ofNat (signBit u v)))
    (inverseData one d u v) k
  exact absolute valueF relativeF quotientF x y z t j (value_name _ _ _ hd) pair
    (le_trans (le_add_right _ _) late) can
    (relative_close m d H (bits d t u v) k a b u v hm hd hH step small
      (le_trans (le_trans (le_add_left _ _) late) (le_add_right _ _)))

#print axioms quotient_limit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeLimit
