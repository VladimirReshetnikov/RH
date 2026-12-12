import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSignedGeometry
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! Cancel the actual complex displacement in a signed increment. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul canonical)
open GaussianRationalLowerBounds (reciprocal_identity_of_lower)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open TerminalVacuumJacobiSignedGeometry (size displacement displacement_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Cancelling the actual complex displacement pays at most four times the
reciprocal of the summed absolute coordinates. -/
theorem signed_quotient (d h N A X Y D : PTm n) (u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (step : Γ ⊢[PRAAx] le one (size u v))
    (hD : Γ ⊢[PRAAx] canonical D)
    (inc : Γ ⊢[PRAAx] distanceBounded (qsub Y X) (qmul (displacement d h N u v) D)
      (A*((size u v)*(size u v))) (num 7*(N*N))) :
    Γ ⊢[PRAAx] distanceBounded (qmul (reciprocal (displacement d h N u v)) (qsub Y X)) D
      ((num 4*A)*(size u v)) (num 7*N) := by
  let Z := displacement d h N u v
  let V := reciprocal Z
  let m := size u v
  have fourN := Common.one_le_mul _ _ (by ipra_le! : Γ ⊢[PRAAx] le one (num 4)) hN
  have h7 : Γ ⊢[PRAAx] le one (num 7) := by ipra_le!
  have Q := Common.one_le_mul _ _ h7 (Common.one_le_mul _ _ hN hN)
  have lower := displacement_lower d h N u v hd hN
  have norm := GaussianRationalLowerBounds.inverse_bound Z m (num 4*N) step fourN lower
  have inverse := reciprocal_identity_of_lower Z m (num 4*N) step fourN lower
  have e : Γ ⊢[PRAAx] qmul V Z ≐ GaussianRationalReciprocal.qone := (qmul_commutative V Z).eqTrans inverse
  have cancel : Γ ⊢[PRAAx] qmul V (qmul Z D) ≐ D :=
    (qmul_associative V Z D).eqSymm.eqTrans ((qmul_congr e (.eqRefl D)).eqTrans
      ((qmul_commutative GaussianRationalReciprocal.qone D).eqTrans (qmul_one_right D hD)))
  have scaled := distance_congr (.eqRefl _) cancel (.eqRefl _) (.eqRefl _) (distance_mul_left step Q norm inc)
  exact distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ step Q) (Common.one_le_mul _ _ h7 hN)
    (le_congr (by ipra_ring) (.eqRefl _) (le_refl _)) scaled

#print axioms signed_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedQuotient
