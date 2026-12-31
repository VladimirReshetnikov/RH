import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormDivisibility

/-! # Dividing by a factor of a product norm

If AB = BA = pqI and p does not divide q, the matrix B/q is a
complement for A at p. Replacing B by this complement preserves
every p-adic valuation bound on BX. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDivision (reciprocal)
open RationalLocalQuotient (quotient quotient_of_multiple recover)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right)
open RationalMatrixTraceAndProjectors (matSub matMul_sub_right)
open RationalPrimeValuation (nonzero value)
open RationalPrimeValuationOrder (atLeast_congr_bound zle_refl)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q A B r : PTm n}

theorem bound_unit_multiple_iff {X Y m u : PTm n} (s : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (unit : Γ ⊢[PRAAx] nonzero u ⋏ ZT.eq (value p u) (ZT.ofNat zero))
    (e : Γ ⊢[PRAAx] matEq (scaleMat u Y r m) X r m) :
    Γ ⊢[PRAAx] Fm.iff (bound p X r m s) (bound p Y r m s) := by
  refine .iffI (.impI (unscale hp.wk unit.wk (of_equal hp.wk e.wk .hyp0))) ?_
  ipra_enter [b] with [hp,e,unit]
  refine of_equal hp (matEq_symm e) (change_bound ?_
    (bound_scale hp (atLeast_congr_bound (ZT.eq_symm unit.andE₂) (.impI (zle_refl _))) b))
  unfold ZT.eq
  ipra_ring

private theorem divide_norm {Z : PTm n} (pos : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] matEq Z (scaleMat (natCode (p*q)) (identityMat r) r r) r r) :
    Γ ⊢[PRAAx] matEq (quotient q Z r) (scaleMat (natCode p) (identityMat r) r r) r r :=
  quotient_of_multiple q Z _ r pos (matEq_trans (nat_scale_mul q p (identityMat r) r r)
    (matEq_trans (nat_scale_congr _ _ _ (mul_comm q p)) (matEq_symm h)))

theorem norm_product_divides (X m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] neg (dvd p q))
    (ab : Γ ⊢[PRAAx] matEq (matMul A B r r r) (scaleMat (natCode (p*q)) (identityMat r) r r) r r)
    (ba : Γ ⊢[PRAAx] matEq (matMul B A r r r) (scaleMat (natCode (p*q)) (identityMat r) r r) r r) :
    Γ ⊢[PRAAx] Fm.iff (bound p (matMul B X r r m) r m (ZT.ofNat one)) (leftDivides p A X r m) := by
  have pos : Γ ⊢[PRAAx] le one q := OrderTactics.one_le_of_ne_zero
    (.impI (hq.wk.impE ((rem_of_eq .hyp0).eqTrans (rem_zero p))))
  let C := quotient q B r
  let s := reciprocal (natCode q)
  have e := matEq_trans (matEq_symm (scaleMat_mul_right (natCode q) C X r r m))
    (matMul_congr_left X r r m (recover q B r pos))
  exact (bound_unit_multiple_iff _ hp (natural_unit hp pos hq) e).iffTrans
    (norm_divides_bound (B := C) X m hp
      (matEq_trans (scaleMat_mul_left s A B r r r) (divide_norm pos ab))
      (matEq_trans (scaleMat_mul_right s B A r r r) (divide_norm pos ba)))

theorem norm_product_difference (X Y m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] neg (dvd p q))
    (ab : Γ ⊢[PRAAx] matEq (matMul A B r r r) (scaleMat (natCode (p*q)) (identityMat r) r r) r r)
    (ba : Γ ⊢[PRAAx] matEq (matMul B A r r r) (scaleMat (natCode (p*q)) (identityMat r) r r) r r) :
    Γ ⊢[PRAAx] Fm.iff (modAt p one (matMul B X r r m) (matMul B Y r r m) r m)
      (leftDivides p A (matSub X Y r m) r m) := by
  have e := matMul_sub_right (Γ := Γ) B X Y r r m
  exact Prf.iffTrans (.iffI (.impI (of_equal hp.wk e.wk .hyp0))
    (.impI (of_equal hp.wk (matEq_symm e.wk) .hyp0))) (norm_product_divides _ _ hp hq ab ba)

#print axioms bound_unit_multiple_iff
#print axioms norm_product_divides
#print axioms norm_product_difference

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
