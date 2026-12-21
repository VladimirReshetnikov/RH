import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralBlocks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralPrimes

/-! # Products of integral rectangular matrices

A denominator larger than one has a prime divisor bounded by the matrix
code plus one. This extends the finite prime test to rectangular matrices
and transfers the local closure laws to exact denominator-one tests. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.Analysis.RationalIntegralBlocks

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (lpf_dvd' lpf_prime')
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalBlockTriangular (zeroMat subst_zeroMat integralRect_zeroMat matNeg subst_matNeg
  integralRect_matNeg matAdd subst_matAdd integralRect_matAdd)
open RationalDeterminantPrimeIntegral (integerRow subst_integral denominator_bound)
open RationalMatrixAlgebra
open RationalNormalForm (denominator_positive)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open private integral_of_den_one from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B m k r i j p : PTm n}

def rectTests (A m k : PTm n) := Fm.all
  (le (var 0) (succ (Syn.shift A)) ⟶ prime (var 0) ⟶
    integralRect (var 0) (Syn.shift A) (Syn.shift m) (Syn.shift k))

ipra_subst rectTests [Syn.shift_subst,Syn.subst_shift,subst_prime,subst_integralRect]

theorem integral_of_integer (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] integerRect A m k) :
    Γ ⊢[PRAAx] integralRect p A m k := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp,h] using [subst_integral,subst_cell,subst_prime,subst_integerRect]
  exact integral_of_den_one _ _ hp (integer_at h hi hj)

private theorem local_test (h : Γ ⊢[PRAAx] rectTests A m k)
    (bound : Γ ⊢[PRAAx] le p (succ A)) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p A m k := by
  ipra_elim h at p with [bound,hp] using [rectTests,subst_prime,subst_integralRect]

private theorem rect_denominator (h : Γ ⊢[PRAAx] rectTests A m k)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] denominatorOf (cell A i j) ≐ one := by
  ipra_rcases lt_or_le one (denominatorOf (cell A i j)) as large | small with [h,hi,hj]
  · have hp := lpf_prime' large
    have bound := dvd_le' (Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁))
      (lpf_dvd' large) (Common.pos_of_one_le (denominator_positive _))
    have t := local_test h (le_trans bound (denominator_bound A i j)) hp
    exact .botE _ ((integralRect_at t hi hj).impE (lpf_dvd' large))
  exact le_antisymm small (denominator_positive _)

theorem integer_of_rectTests (h : Γ ⊢[PRAAx] rectTests A m k) :
    Γ ⊢[PRAAx] integerRect A m k := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] with [h] using [subst_denominatorOf,subst_cell,subst_rectTests]
  exact rect_denominator h hi hj

theorem integer_mul (ha : Γ ⊢[PRAAx] integerRect A m k) (hb : Γ ⊢[PRAAx] integerRect B k r) :
    Γ ⊢[PRAAx] integerRect (matMul A B m k r) m r := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [ha,hb] using [rectTests,subst_matMul,subst_prime,subst_integralRect,subst_integerRect]
  exact integralRect_matMul _ _ _ _ _ _ hp (integral_of_integer hp ha) (integral_of_integer hp hb)

theorem integer_identity (m : PTm n) : Γ ⊢[PRAAx] integerRect (identityMat m) m m := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] using [rectTests,subst_identityMat,subst_prime,subst_integralRect]
  exact integralRect_identityMat _ _ hp

theorem integer_zero (m k : PTm n) : Γ ⊢[PRAAx] integerRect (zeroMat m k) m k := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] using [rectTests,subst_zeroMat,subst_prime,subst_integralRect]
  exact integralRect_zeroMat _ _ _ hp

/-- Integral row maps remain integral when extra coordinates are fixed. -/
theorem integer_extendRows (c : PTm n) (ha : Γ ⊢[PRAAx] integerRect A m k) :
    Γ ⊢[PRAAx] integerRect (RationalBlockPartitions.extendRows A m k c) (m + c) (k + c) :=
  integer_vcat (integer_hcat ha (integer_zero m c)) (integer_hcat (integer_zero c k) (integer_identity c))

theorem integer_neg (ha : Γ ⊢[PRAAx] integerRect A m k) :
    Γ ⊢[PRAAx] integerRect (matNeg A m k) m k := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [ha] using [rectTests,subst_matNeg,subst_prime,subst_integralRect,subst_integerRect]
  exact integralRect_matNeg _ _ _ _ hp (integral_of_integer hp ha)

theorem integer_add (ha : Γ ⊢[PRAAx] integerRect A m k) (hb : Γ ⊢[PRAAx] integerRect B m k) :
    Γ ⊢[PRAAx] integerRect (matAdd A B m k) m k := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [ha,hb] using [rectTests,subst_matAdd,subst_prime,subst_integralRect,subst_integerRect]
  exact integralRect_matAdd _ _ _ _ _ hp (integral_of_integer hp ha) (integral_of_integer hp hb)

#print axioms integer_mul
#print axioms integer_identity
#print axioms integer_zero
#print axioms integer_extendRows
#print axioms integer_neg
#print axioms integer_add

end LeanProofs.IPRA.Analysis.RationalIntegralBlocks
