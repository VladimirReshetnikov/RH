import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeFloor

/-!
# Signed prime bound for a Gram determinant in factored form

For a change of basis B the Gram determinant has the factor det(B) twice.
Use the same two-sided integral product to bound both copies.
-/

set_option autoImplicit false
set_option maxHeartbeats 325000

namespace LeanProofs.IPRA.Analysis.RationalDeterminantGramFloor

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalPrimeValuation (nonzero value value_multiply)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalMatrixProductDeterminant (product)
open RationalDeterminantPrimeIntegral (integralMatrix)
open RationalDeterminantPrimeFloor (two_sided_floor)
open RationalArithmetic (multiply subst_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The rational product det(H) · det(B)². -/
def gramProduct (H B m : PTm n) :=
  multiply (determinant H m) (multiply (determinant B m) (determinant B m))
ipra_subst gramProduct

theorem gram_value (p H B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hH : Γ ⊢[PRAAx] nonzero (determinant H m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (gramProduct H B m) ⋏
      ZT.eq (value p (gramProduct H B m))
        (value p (determinant H m) + ZT.ofNat two * value p (determinant B m)) := by
  have sq := value_multiply _ _ _ hp hB hB
  have mul := value_multiply _ _ _ hp hH sq.andE₁
  refine .andI mul.andE₁ ?_
  unfold gramProduct
  ipra_lc [two] ZT.toZ_eq mul.andE₂ + ZT.toZ_eq sq.andE₂

theorem gram_floor (p H D B V m : PTm n) (g t e gain : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hH : Γ ⊢[PRAAx] nonzero (determinant H m))
    (hD : Γ ⊢[PRAAx] nonzero (determinant D m))
    (hB : Γ ⊢[PRAAx] nonzero (determinant B m))
    (hV : Γ ⊢[PRAAx] nonzero (determinant V m))
    (h : Γ ⊢[PRAAx] integralMatrix p (product (product D B m) V m) m)
    (hg : Γ ⊢[PRAAx] zle g (value p (determinant H m)))
    (ht : Γ ⊢[PRAAx] zle (value p (determinant D m)) t)
    (he : Γ ⊢[PRAAx] zle (value p (determinant V m)) (e - gain)) :
    Γ ⊢[PRAAx] zle (g + ZT.ofNat two * (gain - e - t)) (value p (gramProduct H B m)) := by
  have basis := two_sided_floor p D B V m t e gain hp hD hB hV h ht he
  have gram := gram_value p H B m hp hH hB
  ipra_zle [two] zsl hg + 2 * zsl basis with ZT.toZ_eq gram.andE₂

#print axioms subst_gramProduct
#print axioms gram_value
#print axioms gram_floor

end LeanProofs.IPRA.Analysis.RationalDeterminantGramFloor
