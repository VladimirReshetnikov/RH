import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSlopeFactor

/-! The translated Hermitian factor divided by its value at the
lattice point tends to one. The radius is fixed before the choice
of grid and step. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeWeight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (oneF)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiChartOverlap (tF)
open TerminalVacuumJacobiHermitianSection (factorData inverseF inverseData factor_name)
open TerminalVacuumJacobiLatticeLaw (displace)
open TerminalVacuumJacobiSigmaPeriodFactor (inverse_name inverse_pair)
open TerminalVacuumJacobiSigmaSlopeFactor (charge factor_near)
open TerminalVacuumJacobiSigmaUnitRate (precision normalized)
open TerminalVacuumJacobiSignedGeometry (size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev weightF := multiplyF inverseF tF

def weight (N d : PTm n) (a b u v : ZT n) :=
  multiplyData inverseF tF (inverseData one d u v)
    (factorData N d (displace N a u) (displace N b v))

def bits (d t : PTm n) (u v : ZT n) :=
  precision inverseF tF (inverseData one d u v) (factorData one d u v) t

def radius (d t : PTm n) (u v : ZT n) :=
  bits d t u v+binaryLength (charge d u v*unit (bits d t u v))

theorem weight_close (N d t j : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (small : Γ ⊢[PRAAx] le (unit (radius d t u v)*size a b) N)
    (late : Γ ⊢[PRAAx] le (radius d t u v) j) :
    Γ ⊢[PRAAx] distanceBounded (ap2 weightF j (weight N d a b u v)) qone one (unit t) := by
  let p := bits d t u v
  let r := radius d t u v
  let x := inverseData one d u v
  let y := factorData one d u v
  let z := factorData N d (displace N a u) (displace N b v)
  let k := exponent (multiplyModulus inverseF tF x z) j
  have hx := inverse_name one d u v (le_refl _) hd
  have hy := factor_name one d u v (le_refl _) hd
  have pair : Γ ⊢[PRAAx] crossEquivalent (multiplyF inverseF tF) oneF
      (multiplyData inverseF tF x y) y := by
    ipra_name_ring with [hx,hy,inverse_pair one d u v (le_refl _) hd] using [x,y]
  have near := factor_near N d r k a b u v hN hd small (le_trans late (le_add_right _ _))
  have paid : Γ ⊢[PRAAx] le (charge d u v*unit p) (unit r) :=
    le_trans (binary_length_correct _).andE₁ (unit_monotone (le_add_left _ _))
  have fit : Γ ⊢[PRAAx] le (charge d u v*unit p) ((one+two)*unit r) := le_trans paid (by ipra_le!)
  exact normalized inverseF tF tF x y z t j hx hy pair (le_trans (le_add_right _ _) late)
    (distance_radius_mono _ _ _ _ _ _ (unit_positive r) (unit_positive p) fit near)

#print axioms weight_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeWeight
