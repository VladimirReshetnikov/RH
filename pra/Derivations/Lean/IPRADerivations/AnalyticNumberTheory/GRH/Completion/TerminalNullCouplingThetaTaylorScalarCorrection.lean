import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeCurveTaylor
import IPRADerivations.Algebra.DividedPowers.ScalarSquareLift

/-! # Compute the signed correction from a natural scalar iteration

The natural representative at precision 3ᵏ is independent of
the monic packet. The scalar identity holds at every
positive precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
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
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num num_le subst_num)
open ModularArithmetic (primePowerInverse prime_power_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threeCorrection (k : PTm n) :=
  let p : PTm n := num 3
  let q := pw p k
  let s := scalarSevenRoot q (primePowerInverse p k (num 32)) k
  rem (primePowerInverse p k (num 7) * (p*s)) q
ipra_subst threeCorrection [rem,pw,subst_num,subst_scalarSevenRoot,ModularArithmetic.subst_primePowerInverse]

private theorem table_scalar_mul (c : TableContext Γ) (x y : PTm n) :
    tableScalar c (x*y) = tableScalar c x * tableScalar c y :=
  (constant_table_congr c (scalar_unit_product c.q c.F c.R c.S x y c.hq c.hF c.hR).eqSymm).trans
    (constant_table_mul c _ _)

theorem three_correction_balance (c : TableContext Γ) (k : PTm n)
    (hq : c.q = pw (num 3) k) (hk : Γ ⊢[PRAAx] le one k) :
    let j := primePowerInverse (num 3) k (num 32)
    let K := septicThreeRadical c.q c.F c.R c.S j k
    7 * tableScalar c (threeCorrection k) = -(3 * constantTable c K) := by
  intro j K
  let z := primePowerInverse (num 3) k (num 7)
  let s := scalarSevenRoot c.q j k
  have inv : Γ ⊢[PRAAx] rem (z * num 7) c.q ≐ one := by
    rw [hq]
    exact prime_power_inverse (num 3) k (num 7) (prime_num 3 1 (by decide) (by decide) (by decide))
      hk (.impI (not_dvd_num 7 3 (by decide) (by decide) (.eqRefl _) .hyp0))
  have unit := table_scalar_inverse c (num 7) z inv
  rw [table_scalar_num] at unit
  norm_num at unit
  have scale : tableScalar c (threeCorrection k) = tableScalar c (z * (num 3 * s)) := by
    unfold threeCorrection
    dsimp only
    rw [← hq]
    exact constant_table_congr c (coeff_scale_rem _ _ _ _ (table_modulus_pos c)).eqSymm
  unfold K
  rw [scale,table_scalar_mul,table_scalar_mul,table_scalar_num,← _root_.mul_assoc,unit,
    septic_three_scalar_radical]
  norm_num [s]

#print axioms three_correction_balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
