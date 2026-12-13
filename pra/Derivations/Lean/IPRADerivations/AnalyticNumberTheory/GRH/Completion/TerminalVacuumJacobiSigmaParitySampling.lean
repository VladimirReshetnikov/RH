import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityObservationError
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityTransfer

/-! A common dyadic observation clock for the whole native parity sum, with independently cofinal angular, radial and coefficient precision. -/

set_option autoImplicit false
set_option maxHeartbeats 195000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParitySampling

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiWindow (window)
open TerminalVacuumJacobiSigmaParityRadius (margin)
open TerminalVacuumJacobiSigmaParityBudget (cutoff extent self_bound)
open TerminalVacuumJacobiSigmaParityPrecision (stage)
open TerminalVacuumJacobiSigmaParityObservationError (allowance square_error)
open TerminalVacuumJacobiSigmaParityObservations (observed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def floorIndex (N d T m : PTm n) (a b r s : ZT n) :=
  allowance N d (cutoff T) a b r s+succ m

theorem payment (A m j : PTm n) (hj : Γ ⊢[PRAAx] le (A+m) j) :
    Γ ⊢[PRAAx] le (A*unit m) (one*unit j) := by
  have paid := Common.mul_le_mul (self_bound (Γ := Γ) A) (le_refl (unit m))
  have ready := le_congr (.eqRefl _) (pw_add two A m).eqSymm paid
  exact le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans ready (unit_monotone hj))

theorem combine (x y z m : PTm n)
    (first : Γ ⊢[PRAAx] distanceBounded x y one (unit (succ m)))
    (last : Γ ⊢[PRAAx] distanceBounded z y one (unit (succ m))) :
    Γ ⊢[PRAAx] distanceBounded x z one (unit m) := by
  have h := unit_positive (Γ := Γ) (succ m)
  have both := distance_triangle_same _ _ _ _ _ _ h first (distance_symmetric _ _ _ _ h last)
  have size : Γ ⊢[PRAAx] le ((one+one)*unit m) (one*unit (succ m)) := by
    exact le_congr (.eqRefl _) (Prf.eqTrans (by ipra_ring : Γ ⊢[PRAAx] (one+one)*unit m ≐ unit m*two)
      ((pw_succ two m).eqSymm.eqTrans (one_mul _).eqSymm)) (le_refl _)
  exact distance_radius_mono _ _ _ _ _ _ h (unit_positive _) size both

theorem accuracy (N d p q k j T m : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor j) p)
    (hq : Γ ⊢[PRAAx] le j q) (hk : Γ ⊢[PRAAx] le j k)
    (hT : Γ ⊢[PRAAx] le (num 20) T) (late : Γ ⊢[PRAAx] le (T*T) q)
    (fit : Γ ⊢[PRAAx] lt (margin N b s) T) (hm : Γ ⊢[PRAAx] le (succ m) T)
    (hj : Γ ⊢[PRAAx] le (floorIndex N d T m a b r s) j) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (window p q N (numerator d k) (denominator k) (extent T) a b)
        (window p q N (numerator d k) (denominator k) (extent T) r s))
      (observed N d (cutoff T) j a b r s) one (unit m) := by
  have co := coefficient_range d k hd
  have scale := le_trans (by ipra_le! : Γ ⊢[PRAAx] le (denominator k) (two*denominator k)) co.andE₂.andE₁
  have first := TerminalVacuumJacobiSigmaParityTransfer.accuracy p q N _ _ T (succ m) a b r s
    hN co.andE₁ scale hT late fit hm
  have last := square_error N d p q k j (cutoff T) (extent T) a b r s hN hd hp hq hk
  exact combine _ _ _ m first (distance_radius_mono _ _ _ _ _ _ (unit_positive _)
    (unit_positive _) (payment _ _ _ hj) last)

#print axioms payment
#print axioms combine
#print axioms accuracy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParitySampling
