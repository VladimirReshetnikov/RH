import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorSecondOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertThreeComputed

/-! # Identify the signed correction at three using the linear equation 7h = −3K

Cancellation uses a computed inverse of seven at the same precision
as the curve. No division by three or by the curve parameter occurs. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open TerminalJetExponential (inertDegree)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num num_le)
open ModularArithmetic (primePowerInverse prime_power_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem three_signed_correction (c : TableContext Γ) (K k r : PTm n)
    (hq : c.q = pw (num 3) k) (hk : Γ ⊢[PRAAx] le one k)
    (hr : 7 * tableScalar c r = -(3 * constantTable c K))
    (hn : Γ ⊢[PRAAx] le one c.N) :
    Γ ⊢[PRAAx] septicThreeWeight c.q c.F c.R c.S K k ≐ actionScalar c.q c.F c.R c.S r := by
  let j := primePowerInverse (num 3) k (num 7)
  have inv : Γ ⊢[PRAAx] rem (j * num 7) c.q ≐ one := by
    rw [hq]
    exact prime_power_inverse (num 3) k (num 7) (prime_num 3 1 (by decide) (by decide) (by decide))
      hk (.impI (not_dvd_num 7 3 (by decide) (by decide) (.eqRefl _) .hyp0))
  have unit := table_scalar_inverse c (num 7) j inv
  rw [table_scalar_num] at unit
  norm_num at unit
  obtain ⟨fixed,balance⟩ := septic_three_weight c K k hq hk
  refine fixed.eq_of_constant ((FixedCoefficient.unit c).scale r) hn ?_
  change _ = tableScalar c r
  let w := constantTable c (septicThreeWeight c.q c.F c.R c.S K k)
  change w = _
  calc
    w = tableScalar c j * (7 * w) := by rw [_root_.mul_left_comm,← _root_.mul_assoc,unit,_root_.one_mul]
    _ = tableScalar c j * (7 * tableScalar c r) := congrArg (tableScalar c j * ·) (balance.trans hr.symm)
    _ = tableScalar c r := by rw [_root_.mul_left_comm,← _root_.mul_assoc,unit,_root_.one_mul]

#print axioms three_signed_correction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
