import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityNested
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParitySampling

/-! A single outer precision pays every observation error in the square and identifies the result with the actual sample of the nested Plücker name. -/

set_option autoImplicit false
set_option maxHeartbeats 135000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityPaidTable

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalVacuumJacobiSigmaParitySampling (payment floorIndex)
open TerminalVacuumJacobiSigmaParityBudget (cutoff extent self_bound)
open TerminalVacuumJacobiSigmaParityRank (count)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaParityRectangle (rectangleF rectangle)
open TerminalVacuumJacobiSigmaParityNested (clock)
open TerminalVacuumJacobiSigmaParityGauged (scalarF scalar scalar_name)
open TerminalVacuumJacobiSigmaParityTableBudget (budget)
open TerminalVacuumJacobiSigmaParityObservations (observed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inner (T j : PTm n) := clock (count (cutoff T)) (count (cutoff T)) j

def reserve (B d T m : PTm n) (a b r s : ZT n) :=
  let L := cutoff T
  count L*(count L*budget B d L a b r s)+m

def finitePair (B d T : PTm n) (a b r s : ZT n) :=
  let L := cutoff T
  rectangle B d L L (count L) (count L) a b r s

def native (B d T h : PTm n) (a b r s : ZT n) :=
  observed (two*B) d (cutoff T) h (halfAddress B (a+r)) (b+s) (halfAddress B (a-r)) (b-s)

theorem later (T j : PTm n) : Γ ⊢[PRAAx] le j (inner T j) :=
  TerminalVacuumJacobiSigmaParityNested.after _ _ _

theorem paid (B d T m j : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hj : Γ ⊢[PRAAx] le (reserve B d T m a b r s) j) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (ap2 scalarF (inner T j) (scalar B b s)) (native B d T (inner T j) a b r s))
      (ap2 rectangleF j (finitePair B d T a b r s)) one (unit m) := by
  let L := cutoff T
  let x := TerminalVacuumJacobiSigmaParityTable.params B d L L a b r s
  have raw := TerminalVacuumJacobiSigmaParityTableSquare.square B d L (inner T j) a b r s hB hd
  have e := TerminalVacuumJacobiSigmaParityNested.nested (Γ := Γ) (count L) (count L) j x
  exact distance_congr (.eqRefl _) e (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ (unit_positive _) (unit_positive _)
      (payment _ m _ (le_trans hj (later T j))) raw)

#print axioms later
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityPaidTable
