import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitFrameInputs

/-! # Project a split frame onto its middle summand -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalBlockPartitions (upper lower subst_upper subst_lower bot split_rows)
open RationalBlockTriangular (matEq_vcatMat matAdd_congr_matEq)
open RationalIntegralBlocks (integerRect integer_mul integer_identity integer_zero integer_hcat integer_vcat)

variable {G H U A M p b : PTm n}

def midOut (p b : PTm n) :=
  matMul (upper b p) (lower p (b+p)) b (b+p) (p+(b+p))

def midBlock (U p b : PTm n) :=
  let q := p+(b+p)
  matMul (midOut p b) (matMul U (bodyIn p b) q q b) b q b

ipra_subst midOut [subst_matMul,subst_upper,subst_lower]
ipra_subst midBlock [subst_matMul,subst_midOut,subst_bodyIn]

theorem mid_project (R X J p b t : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (midOut p b) (stack R X J p b t) b (p+(b+p)) t) X b t :=
  matEq_trans (matMul_assoc _ _ _ b (b+p) (p+(b+p)) t)
    (matEq_trans (matMul_congr_right _ b (b+p) t (bot R _ p (b+p) t))
      (RationalBlockPartitions.top X J b p t))

theorem mid_integral (p b : PTm n) :
    Γ ⊢[PRAAx] integerRect (midOut p b) b (p+(b+p)) :=
  integer_mul (integer_hcat (integer_identity b) (integer_zero b p))
    (integer_hcat (integer_zero (b+p) p) (integer_identity (b+p)))

theorem body_integral (p b : PTm n) :
    Γ ⊢[PRAAx] integerRect (bodyIn p b) (p+(b+p)) b :=
  integer_vcat (integer_zero p b) (integer_vcat (integer_identity b) (integer_zero p b))

theorem midBlock_integral (h : Γ ⊢[PRAAx] integerRect U (p+(b+p)) (p+(b+p))) :
    Γ ⊢[PRAAx] integerRect (midBlock U p b) b b :=
  integer_mul (mid_integral p b) (integer_mul h (body_integral p b))

theorem project_rows (Y p b t : PTm n) :
    let q := p+(b+p)
    let tail := matMul (lower p (b+p)) Y (b+p) q t
    Γ ⊢[PRAAx] matEq Y (stack (matMul (upper p (b+p)) Y p q t)
      (matMul (midOut p b) Y b q t) (matMul (lower b p) tail p (b+p) t) p b t) q t := by
  intro q tail
  exact matEq_trans (split_rows Y p (b+p) t) (matEq_vcatMat (matEq_refl _ p t)
    (matEq_trans (split_rows tail b p t)
      (matEq_vcatMat (matEq_symm (matMul_assoc _ _ Y b (b+p) q t)) (matEq_refl _ p t))))

#print axioms mid_project
#print axioms midBlock_integral
#print axioms project_rows

end LeanProofs.IPRA.Analysis.RationalSplitColumn
