import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMeetMinor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMeetFactors

/-! # Lower bound for a full minor from a congruence between row blocks -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalExceptionalImage

open_ipra
open PairedDiscriminants (magnitude subst_magnitude)
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (matAdd)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A R e q : PTm n}

theorem full_lower_at {U V d : PTm n} (h : Γ ⊢[PRAAx] certificate A R e q)
    (size : Γ ⊢[PRAAx] e ≐ q) (width : Γ ⊢[PRAAx] q ≐ d)
    (iu : Γ ⊢[PRAAx] integerMatrix U d) (iv : Γ ⊢[PRAAx] integerMatrix V d)
    (eq : Γ ⊢[PRAAx] matEq R (matMul U V d d d) d d) :
    Γ ⊢[PRAAx] le (magnitude (determinant U d)) (magnitude (determinant (minor A R e q) q)) := by
  ipra_rw [← width] at iu using [subst_integerMatrix]
  ipra_rw [← width] at iv using [subst_integerMatrix]
  ipra_rw [← width] at eq using [subst_matEq,subst_matMul]
  ipra_rw [← width] using [subst_magnitude,subst_determinant]
  exact full_lower h size iu iv eq

theorem rows_lower {X Y K B Z r s : PTm n}
    (h : Γ ⊢[PRAAx] certificate A R e q)
    (size : Γ ⊢[PRAAx] e ≐ q) (width : Γ ⊢[PRAAx] q ≐ r+s)
    (rows : Γ ⊢[PRAAx] matEq R (vcatMat X Y r s (r+s)) (r+s) (r+s))
    (ix : Γ ⊢[PRAAx] integerRect X r (r+s)) (ik : Γ ⊢[PRAAx] integerRect K s r)
    (ib : Γ ⊢[PRAAx] integerMatrix B s) (iz : Γ ⊢[PRAAx] integerRect Z s (r+s))
    (eq : Γ ⊢[PRAAx] matEq Y
      (matAdd (matMul K X s r (r+s)) (matMul B Z s s (r+s)) s (r+s)) s (r+s)) :
    Γ ⊢[PRAAx] le (magnitude (determinant B s)) (magnitude (determinant (minor A R e q) q)) := by
  have fac := RationalMeetFactors.factor ix ik ib iz eq
  ipra_rcases fac as ⟨iu,iv,prod,det⟩
  exact le_congr det (.eqRefl _) (full_lower_at h size width iu iv (matEq_trans rows prod))

#print axioms full_lower_at
#print axioms rows_lower

end LeanProofs.IPRA.Analysis.RationalExceptionalImage
