import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetRemainder


/-! # Passing a difference to the next lattice

Once the scalar digits coincide the representative cancels. This
identity only involves rectangular rational matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul integer_identity integer_add integer_neg)
open RationalMatrixAlgebra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq matAdd_assoc matAdd_comm)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matMul_sub_right)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)

open RationalMatrixTraceAndProjectors (matAdd_sub_cancel)
open private matSub_add_cancel from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B X Y S T W M p q k U V D r z : PTm n}

theorem common (hx : Γ ⊢[PRAAx] matEq X (matAdd A U p q) p q)
    (hy : Γ ⊢[PRAAx] matEq Y (matAdd A V p q) p q) :
    Γ ⊢[PRAAx] matEq (matSub X Y p q) (matSub U V p q) p q := by
  let L := matSub U V p q
  have a := matEq_trans (matAdd_comm (Γ := Γ) L Y p q)
    (matEq_trans (matAdd_congr_matEq hy (matEq_refl L p q)) (matAdd_assoc A V L p q))
  have b := matEq_trans (matAdd_comm (Γ := Γ) V L p q) (matAdd_sub_cancel U V p q)
  have e := matEq_trans a (matEq_trans (matAdd_congr_matEq (matEq_refl A p q) b) (matEq_symm hx))
  exact matEq_trans (matSub_congr_matEq (matEq_symm e) (matEq_refl Y p q))
    (matSub_add_cancel L Y p q)

theorem step_difference {i j : PTm n}
    (hx : Γ ⊢[PRAAx] matEq X (matAdd (term A i p) (matMul S U p p one) p one) p one)
    (hy : Γ ⊢[PRAAx] matEq Y (matAdd (term A j p) (matMul S V p p one) p one) p one)
    (e : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] matEq (matSub X Y p one) (matMul S (matSub U V p one) p p one) p one := by
  ipra_rw [e] at hx using [subst_matEq,subst_matAdd,subst_term]
  exact matEq_trans (common hx hy) (matEq_symm (matMul_sub_right _ _ _ _ _ _))

#print axioms common
#print axioms step_difference

end LeanProofs.IPRA.Analysis.RationalCosetCode
