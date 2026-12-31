import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeFactorSolution
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeDivisibility

/-! # Local divisibility by a factor of a prime scalar

If AB = BA = pI then X = AY for a p-integral Y precisely when BX
vanishes modulo p. The test recovers Y explicitly as BX/p.
Neither factor needs to be integral. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalIntegralBlocks (primeSolution prime_solution)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixTraceAndProjectors (matSub matSub_zero_right matMul_sub_right)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leftDivides (p A X r m : PTm n) :=
  let s := fun z : PTm n => Syn.shift z
  Fm.ex (integralRect (s p) (var 0) (s r) (s m) ⋏
    matEq (s X) (matMul (s A) (var 0) (s r) (s r) (s m)) (s r) (s m))

ipra_subst leftDivides [subst_integralRect,subst_matEq,subst_matMul]

variable {p A B X r m : PTm n}

theorem bound_of_leftDivides {s : ZT n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] bound p (matMul B A r r r) r r s)
    (d : Γ ⊢[PRAAx] leftDivides p A X r m) :
    Γ ⊢[PRAAx] bound p (matMul B X r r m) r m s := by
  unfold leftDivides at d
  ipra_obtain ⟨iy,e⟩ := d with [hp,h] using
    [subst_prime,subst_bound,subst_matEq,subst_matMul,subst_integralRect]
  exact of_equal hp (matEq_trans (matMul_congr_right _ _ _ _ e)
    (matEq_symm (matMul_assoc _ _ _ _ _ _ _))) (integral_right hp h iy)

theorem leftDivides_of_bound (hp : Γ ⊢[PRAAx] prime p)
    (ab : Γ ⊢[PRAAx] matEq (matMul A B r r r) (scaleMat (natCode p) (identityMat r) r r) r r)
    (h : Γ ⊢[PRAAx] bound p (matMul B X r r m) r m (ZT.ofNat one)) :
    Γ ⊢[PRAAx] leftDivides p A X r m := by
  unfold leftDivides
  ipra_witness (primeSolution p B X r r m) using [subst_integralRect,subst_matEq,subst_matMul]
  exact .andI (divide_integral hp h) (matEq_symm (prime_solution X m hp ab))

theorem norm_divides_bound (X m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ab : Γ ⊢[PRAAx] matEq (matMul A B r r r) (scaleMat (natCode p) (identityMat r) r r) r r)
    (ba : Γ ⊢[PRAAx] matEq (matMul B A r r r) (scaleMat (natCode p) (identityMat r) r r) r r) :
    Γ ⊢[PRAAx] Fm.iff (bound p (matMul B X r r m) r m (ZT.ofNat one)) (leftDivides p A X r m) := by
  have scale := scaled_bound one hp (integralRect_identityMat p r hp)
  ipra_rw [pPow_one] at scale using [subst_bound,subst_scaleMat]
  exact .iffI (.impI (leftDivides_of_bound hp.wk ab.wk .hyp0))
    (.impI (bound_of_leftDivides hp.wk (of_equal hp ba scale).wk .hyp0))

theorem norm_divides (X m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ab : Γ ⊢[PRAAx] matEq (matMul A B r r r) (scaleMat (natCode p) (identityMat r) r r) r r)
    (ba : Γ ⊢[PRAAx] matEq (matMul B A r r r) (scaleMat (natCode p) (identityMat r) r r) r r) :
    Γ ⊢[PRAAx] Fm.iff (modAt p one (matMul B X r r m) (zeroMat r m) r m) (leftDivides p A X r m) := by
  have e := matSub_zero_right (Γ := Γ) (matMul B X r r m) r m
  exact Prf.iffTrans (.iffI (.impI (of_equal hp.wk (matEq_symm e.wk) .hyp0))
    (.impI (of_equal hp.wk e.wk .hyp0))) (norm_divides_bound X m hp ab ba)

theorem norm_divides_difference (X Y m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ab : Γ ⊢[PRAAx] matEq (matMul A B r r r) (scaleMat (natCode p) (identityMat r) r r) r r)
    (ba : Γ ⊢[PRAAx] matEq (matMul B A r r r) (scaleMat (natCode p) (identityMat r) r r) r r) :
    Γ ⊢[PRAAx] Fm.iff (modAt p one (matMul B X r r m) (matMul B Y r r m) r m)
      (leftDivides p A (matSub X Y r m) r m) := by
  have e := matMul_sub_right (Γ := Γ) B X Y r r m
  exact Prf.iffTrans (.iffI (.impI (of_equal hp.wk e.wk .hyp0))
    (.impI (of_equal hp.wk (matEq_symm e.wk) .hyp0))) (norm_divides_bound _ _ hp ab ba)

#print axioms subst_leftDivides
#print axioms bound_of_leftDivides
#print axioms leftDivides_of_bound
#print axioms norm_divides_bound
#print axioms norm_divides
#print axioms norm_divides_difference

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
