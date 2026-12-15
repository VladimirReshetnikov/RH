import IPRADerivations.Algebra.DividedPowers.ScalarSquareLift
import IPRADerivations.Algebra.DividedPowers.SepticThreeTransport
import IPRADerivations.Algebra.DividedPowers.SignedColumnResidue
import IPRADerivations.Algebra.DividedPowers.TablePolynomialScalar

/-! # The signed coefficient of the degree-seven curve above three -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (primePowerInverse prime_power_inverse subst_primePowerInverse)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num subst_num)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Analysis.FiniteExponential (signedResidue)
open Coefficients Cleared

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threeCorrection (k : PTm n) :=
  let p : PTm n := num 3
  let q := pw p k
  let s := scalarSevenRoot q (primePowerInverse p k (num 32)) k
  rem (primePowerInverse p k (num 7) * (p*s)) q
ipra_subst threeCorrection [rem,pw,subst_num,subst_scalarSevenRoot,subst_primePowerInverse]

variable [Coefficients] [ModularCoefficients]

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

theorem three_signed_correction (c : TableContext Γ) (K k r : PTm n)
    (hq : c.q = pw (num 3) k) (hk : Γ ⊢[PRAAx] le one k)
    (hr : 7 * tableScalar c r = -(3 * constantTable c K))
    (hn : Γ ⊢[PRAAx] le one c.N) :
    Γ ⊢[PRAAx] septicThreeWeight c.q c.F c.R c.S K k ≐ scalarImage c.q c.F c.R c.S r := by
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

theorem natural_three_balance (c : TableContext Γ) (k : PTm n)
    (hq : c.q = pw (num 3) k) (hk : Γ ⊢[PRAAx] le one k) :
    let j := primePowerInverse (num 3) k (num 32)
    let K := septicThreeRadical c.q c.F c.R c.S j k
    let h := signedNatural (threeCorrection k)
    7 * tableScalar c (signedResidue (num 3) k h) = -(3 * constantTable c K) := by
  intro j K h
  have hp : Γ ⊢[PRAAx] prime (num 3) := prime_num 3 1 (by decide) (by decide) (by decide)
  rw [signed_natural_scalar c _ _ _ hp hq]
  exact three_correction_balance c k hq hk

#print axioms three_correction_balance
#print axioms three_signed_correction
#print axioms natural_three_balance

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
