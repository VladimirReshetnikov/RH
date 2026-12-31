import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeSquaredLength
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralPrimes
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalUnitaryDistance

/-! # A divisibility criterion for equality of two isometries

If their squared distance divided by M is integral at every prime,
then the distance vanishes as soon as M exceeds four times the rank. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (lpf_prime' lpf_dvd')
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_congr)
open RationalArgmin (rationalLE rationalEq denominator_positive eq_le rationalLE_congr)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalDivision (divide positive_nonzero multiply_divide_cancel multiply_rationalEq_congr
  rationalEq_of_eq rationalEq_trans rationalEq_recode rationalEq_symm rationalEq_refl)
open RationalGaussianEmbedding (scalarZero)
open RationalLatticeBox (nonnegative_integer)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (matSub)
open RationalOrderLaws (positive_nonneg positive_reciprocal product_nonneg le_of_natCode_le
  rationalLE_of_rationalEq_left)
open RationalRepresentationOrder (positive_natCode_of_pos)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x K M G U V m : PTm n}

private theorem integral_at_prime {p : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶ integral (var 0) (Syn.shift x)))
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p x := by
  ipra_elim h at p with [hp] using [subst_prime,subst_integral]

theorem denominator_one_of_integral_at_primes
    (h : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶ integral (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] denominatorOf x ≐ one := by
  ipra_rcases lt_or_le one (denominatorOf x) as big | small with [h]
  · exact .botE _ ((integral_at_prime h (lpf_prime' big)).impE (lpf_dvd' big))
  exact le_antisymm small (denominator_positive _)

theorem le_zero_of_integral_ratio (nn : Γ ⊢[PRAAx] rationalLE scalarZero x)
    (cap : Γ ⊢[PRAAx] rationalLE x (natCode K)) (large : Γ ⊢[PRAAx] lt K M)
    (den : Γ ⊢[PRAAx] denominatorOf (divide x (natCode M)) ≐ one) :
    Γ ⊢[PRAAx] rationalLE x scalarZero := by
  let a := numeratorOf (divide x (natCode M))
  let t := monus a.pos a.neg
  have pos := positive_natCode_of_pos (le_trans (Common.one_le_succ K) large)
  have nat : Γ ⊢[PRAAx] rationalEq (divide x (natCode M)) (natCode t) :=
    nonnegative_integer (product_nonneg nn (positive_nonneg (positive_reciprocal pos))) den
  have eq : Γ ⊢[PRAAx] rationalEq x (natCode (t*M)) := by
    refine rationalEq_trans (rationalEq_symm (rationalEq_recode x)) (rationalEq_of_eq ?_)
    exact (multiply_divide_cancel x _ (positive_nonzero pos)).eqSymm.eqTrans
      ((multiply_rationalEq_congr nat (rationalEq_refl _)).eqTrans (natCode_multiply t M))
  have low := le_of_natCode_le (rationalLE_of_rationalEq_left eq cap)
  have z : Γ ⊢[PRAAx] t ≐ zero := by
    ipra_rcases lt_or_le zero t as rise | empty with [large,low]
    · have step := le_congr (one_mul M) (.eqRefl _) (mul_le_mul_right M rise)
      exact le_lt_absurd _ (le_trans step low) large
    exact le_antisymm empty (zero_le _)
  exact rationalLE_congr (.eqRefl _) (natCode_congr
    ((congrMul z (.eqRefl M)).eqTrans (zero_mul M))) (eq_le eq)

theorem matEq_of_integral_distance
    (sg : Γ ⊢[PRAAx] symmetric G m) (pg : Γ ⊢[PRAAx] positivePivots G m)
    (u : Γ ⊢[PRAAx] isMetricIsometry G U m) (v : Γ ⊢[PRAAx] isMetricIsometry G V m)
    (large : Γ ⊢[PRAAx] lt (num 4*m) M)
    (localTests : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶ integral (var 0)
      (Syn.shift (divide (hsNormSq G G (matSub U V m m) m m) (natCode M))))) :
    Γ ⊢[PRAAx] matEq U V m m :=
  matEq_of_metric_distance sg pg sg pg (le_zero_of_integral_ratio
    (hsNormSq_nonneg _ _ _ _ _ sg pg sg pg) (hsNormSq_sub_unitaries sg pg u v) large
    (denominator_one_of_integral_at_primes localTests))

#print axioms denominator_one_of_integral_at_primes
#print axioms le_zero_of_integral_ratio
#print axioms matEq_of_integral_distance

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
