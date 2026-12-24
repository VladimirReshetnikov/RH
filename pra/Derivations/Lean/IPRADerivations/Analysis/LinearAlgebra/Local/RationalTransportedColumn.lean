import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisBox

/-! # Bounding one column after a change of coordinates -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalEmbeddedLength (entries column column_of_mul_colVec entries_congr entries_transport)
open RationalMatrixAlgebra (matEq matMul matMul_congr_right)
open RationalStarAlgebraTraceForm (isCommRatAlg regRep)
open RationalSymmetricProduct (regular_col)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d F m T j C X H : PTm n}

/-- An operator in the new coordinates controls the corresponding
column of the transformed multiplication matrix. -/
theorem transported_column (alg : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (hj : Γ ⊢[PRAAx] lt j d)
    (eq : Γ ⊢[PRAAx] matEq (matMul F (entry E j) m d d) (matMul T F m m d) m d)
    (cap : Γ ⊢[PRAAx] entries T m m C)
    (v : Γ ⊢[PRAAx] entries (matMul F X m d one) m one H) :
    Γ ⊢[PRAAx] column (matMul F (regRep E d X) m d d) m j (m * (C * H)) := by
  have sym := RationalCommutingBasis.symmetric alg.andE₁.andE₁ alg.andE₂ hj
  exact column_of_mul_colVec hj (entries_congr (matMul_congr_right F m d one
    (regular_col X sym hj)) (entries_transport eq cap v))

#print axioms transported_column

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
