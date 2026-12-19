import IPRADerivations.Algebra.DividedPowers.ProjectedVelocity
import IPRADerivations.Algebra.DividedPowers.VelocityResidue
import IPRADerivations.Algebra.FiniteSeries.UnitReduction
import IPRADerivations.Algebra.FiniteSeries.VelocityLeading

/-! # The velocity residue at the first nonconstant index

Only the positive width, the relation bound and the coordinate test
are needed here. The period may be smaller than the width. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open LeanProofs.IPRA.Algebra.FiniteSeries
open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector subst_scalarVector scalar_vector_multiply scalar_residue_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open Coefficients CoordinateCoefficients

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree inert_square inert_degree)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [UnitReduction] {n : ℕ} {Γ : List (Fm PTm n)}

theorem projected_velocity_residue (p d D R S a C E : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (hm : Γ ⊢[PRAAx] le (p*p) d)
    (he : Γ ⊢[PRAAx] jetVanish (pw p (d+d)) D (succ d) E two)
    (change : let q := pw p (d+d)
      Γ ⊢[PRAAx] curveParameter p (d+d) D (inertDegree p) R S d a ≐
        evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a)
          (coordinateGenerator q D R S d E))
    (test : Γ ⊢[PRAAx] curveInputTest p d D (inertDegree p) R S a C) :
    let q := pw p (d+d)
    let I := inertDegree p
    Γ ⊢[PRAAx] scalarVector p D one (entry (projectedVelocity q D I R S d a E) I) ≐
      digitRows p D zero := by
  let k := d+d
  let q := pw p k
  let I := inertDegree p
  let T := curveParameter p k D I R S d a
  let B := projectedVelocity q D I R S d a E
  have hI := le_trans Common.one_le_two (inert_degree p hp.andE₁)
  have hi : Γ ⊢[PRAAx] lt I d := le_congr (inert_square p hp).eqSymm (.eqRefl _) hm
  have hd := le_trans hI (le_of_lt hi)
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
  have pos := le_trans Common.one_le_two hq
  have init := curve_parameter_initial p k D I R S d a hp hq hD hR hd
  have step := projected_velocity_step p k D I R S d a E I hp hq hD hR hd hI he change hi
  have lead := velocity_leading q D R S p d I T B hq hD hR hI (le_of_lt hi) init.andE₁ init.andE₂
    (congruence_part_support _ _ _ _ _ _) step
  have action := scalar_right_congr q D (pw p (succ I))
    (UnitReduction.unit_action q D R S (entry B I) hq hD hR)
  have row := (action.eqTrans (scale_mul q D (pw p (succ I)) one (entry B I) pos)).eqSymm.eqTrans lead
  rw [coordinate_scale, coordinate_scale] at row
  refine velocity_residue p d D I R S a C (entry B I) hp hi test (Prf.eqTrans ?_ (row.eqTrans ?_))
  · exact scalar_residue_congr _ _ _ _ _ pos
      (congrAp2 remF (Common.mul_one_right (pw p (succ I))).eqSymm (.eqRefl q))
  · have exp := (inert_square p hp).eqTrans (Common.pw_two p).eqSymm
    exact scalar_residue_congr _ _ _ _ _ pos (congrAp2 remF exp (.eqRefl q))

#print axioms projected_velocity_residue

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
