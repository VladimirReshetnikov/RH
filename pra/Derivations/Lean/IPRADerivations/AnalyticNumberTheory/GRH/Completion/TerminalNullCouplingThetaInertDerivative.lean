import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveScalarInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertScalar
import IPRADerivations.Algebra.DividedPowers.CurveHistoryPrefix
import IPRADerivations.Algebra.FiniteSeries.PrimeSquareInput

/-! # A single raw derivative for the inert coefficient test

The history only runs through p². Factorial clearing at that row
and the support filter turn divisibility modulo p^(p+1) into the
input test whenever p² is stored. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open ModularArithmetic (primePowerInverse prime_power_inverse)
open TerminalJetExponential (inertDegree inert_square)
open DividedPowers.OrdinaryRing
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inertDerivative (p k D R S a : PTm n) :=
  let q := pw p k
  inst2 readY (p*p) (curveHistory q D R S a (coeffZero q D) (p*p))
ipra_subst inertDerivative [subst_inst2,subst_curveHistory,subst_coeffZero,pw]

theorem inert_parameter_row (p k D R S d a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le (p*p) d) :
    let m := p*p
    let T := curveParameter p k D (inertDegree p) R S d a
    Γ ⊢[PRAAx] entry T m ≐
      coeffScale (pw p k) D (weight p k (m+m) m) (inertDerivative p k D R S a) := by
  intro m T
  let q := pw p k
  let I := inertDegree p
  let b := coeffZero q D
  let H := curveHistory q D R S a b d
  have live := Common.lt_succ_of_le hm
  have same : Γ ⊢[PRAAx] rem m I ≐ rem one I := by
    refine rem_eq_of_eq (Common.pos_of_two_le (MonicBasis.inert_degree p hp.andE₁))
      (k₁ := zero) (k₂ := one) ?_
    ipra_rw [(inert_square p hp).eqSymm]
    ipra_ring
  refine (congruence_part_keep _ _ _ _ _ _ _ live same).eqTrans ?_
  refine (sequence_decode readY live).eqTrans ?_
  exact (readY_row (derivative_row_at p k D d H m hm)).eqTrans
    (scalar_right_congr _ _ _ (curve_y_prefix q D R S a b d m hm))

theorem inert_input_of_derivative (p d D R S a B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (test : Γ ⊢[PRAAx] le (p*p) d ⟶
      primeSquareInput p (d+d) D (inertDerivative p (d+d) D R S a) B) :
    Γ ⊢[PRAAx] curveInputTest p d D (inertDegree p) R S a B := by
  dsimp only [curveInputTest]
  ipra_rw [inert_square p hp] using [subst_scalarInputTest]
  refine .impI ?_
  have hm : lt (p*p) (succ d) :: Γ ⊢[PRAAx] le (p*p) d := Common.le_of_lt_succ .hyp0
  exact prime_square_input _ _ _ _ _ _ _ hp.wk hm (weight_factorial p (d+d) (p*p) hp.wk)
    (inert_parameter_row p (d+d) D R S d a hp.wk hm) (test.wk.impE hm)

#print axioms inert_parameter_row
#print axioms inert_input_of_derivative

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
