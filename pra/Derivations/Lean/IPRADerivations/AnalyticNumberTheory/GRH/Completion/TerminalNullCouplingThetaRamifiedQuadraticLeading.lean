import IPRADerivations.Algebra.FiniteSeries.LinearFrobeniusLeading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalBranches
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar

/-! # The quadratic row of the ramified series

With tangent one, multiplying the Frobenius square by 2A gives
a quadratic coefficient 2A. The half-prefix operation restores
the projection of A for every odd prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open ModularArithmetic (halfUnit twice_half_mod)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_raw_two (p I d A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le one I) (hj : Γ ⊢[PRAAx] lt two (succ d)) :
    let C := scalarVector p I two A
    let X := unit (monicPacket p I zero zero)
    Γ ⊢[PRAAx] entry (CurveBranch.ramified.rawSeries p I d C X) two ≐ C := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have hR := pw_one_le pos I
  refine (jet_act_at _ _ _ _ _ _ _ _ hj).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _)
    (linear_frobenius_square_leading p I zero zero d one hp hI hR (le_refl _) hj)).eqTrans ?_
  refine (coeff_mul_comm _ _ _ _ _ _ pos hI).eqTrans ?_
  refine (monic_unit_action _ _ _ _ _ hp.andE₁ hI hR).eqTrans ?_
  refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
  ipra_rw [one_mul] using [subst_scalarVector]

theorem ramified_reduced_two (p I d A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le one I)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (hj : Γ ⊢[PRAAx] lt two (succ d)) :
    let C := scalarVector p I two A
    let X := unit (monicPacket p I zero zero)
    Γ ⊢[PRAAx] entry (CurveBranch.ramified.reducedSeries p I zero zero d C X) two ≐
      scalarVector p I one A := by
  have pos := le_trans Common.one_le_two hp.andE₁
  refine (raw_series_two _ _ _ _ _ hj).eqTrans ?_
  refine (scalar_right_congr _ _ _ (ramified_raw_two _ _ _ _ hp hI hj)).eqTrans ?_
  refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
  exact scalar_residue_congr _ _ _ _ _ pos
    ((congrAp2 remF (mul_comm (halfUnit p) two) (.eqRefl _)).eqTrans (twice_half_mod p pos odd))

#print axioms ramified_raw_two
#print axioms ramified_reduced_two

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
