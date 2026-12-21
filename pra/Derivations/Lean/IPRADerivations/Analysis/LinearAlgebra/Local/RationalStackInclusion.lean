import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceStack
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStackPartition
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity

/-! # Including an extended congruence kernel in the previous kernel -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCongruenceStack

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (matNeg matEq_vcatMat matMul_vcat_left)
open RationalMatrixDistributivity (matNeg_eq_scaleMat matMul_neg_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem neg_vcat (A B q r p : PTm n) :
    Γ ⊢[PRAAx] matEq (matNeg (vcatMat A B q r p) (q+r) p)
      (vcatMat (matNeg A q p) (matNeg B r p) q r p) (q+r) p :=
  matEq_trans (matNeg_eq_scaleMat _ (q+r) p)
    (matEq_trans (scale_vcat _ A B q r p)
      (matEq_symm (matEq_vcatMat (matNeg_eq_scaleMat A q p) (matNeg_eq_scaleMat B r p))))

/-- The first p+q rows are the old kernel columns acted on by T. -/
theorem inclusion (S R T B p q : PTm n) :
    Γ ⊢[PRAAx] matEq
      (vcatMat (matMul S T p p p) (matNeg (stack R T B q p) (q+one) p) p (q+one) p)
      (vcatMat (matMul (vcatMat S (matNeg R q p) p q p) T (p+q) p p)
        (matNeg B one p) (p+q) one p) (p+(q+one)) p := by
  have old := matEq_trans (matMul_vcat_left (Γ := Γ) S (matNeg R q p) T p q p p)
    (matEq_vcatMat (matEq_refl _ p p) (matMul_neg_left R T q p p))
  refine matEq_trans (matEq_vcatMat (matEq_refl _ p p) (neg_vcat _ B q one p)) ?_
  refine matEq_symm (matEq_congr (.eqRefl _) (.eqRefl _) (add_assoc p q one) (.eqRefl _) ?_)
  exact matEq_trans (matEq_vcatMat old (matEq_refl _ one p))
    (RationalStackPartition.assoc _ _ _ p q one p)

#print axioms neg_vcat
#print axioms inclusion

end LeanProofs.IPRA.Analysis.RationalCongruenceStack
