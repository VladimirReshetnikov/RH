import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageReader

/-! # Integral quotient coordinates for a projected map on ker B

Take the joint test (VᵀH, B). Its integral quotient map U has an
integral section J. Both the metric projector P and B factor through
U, and U P agrees with U on ker B whenever B V = 0. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.RationalProjectedQuotient

open_ipra
open RationalBlockMatrices (vcatMat subst_vcatMat)
open RationalBlockPartitions (top bot)
open RationalBlockTriangular (zeroMat)
open RationalInnerInverse (on_kernel rows_of_factor)
open RationalIntegralBlocks (integerRect)
open RationalIntegralProjection (rank subst_rank sectionOf subst_sectionOf read selected)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricProjector metricGram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSectionAgreement (projection_factors extension_of_rows)
open RationalSplitColumn (dual subst_dual)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H V B m k b X t : PTm n}

def joint (H V B m k b : PTm n) := vcatMat (dual H V m k) B k b m

def width (H V B m k b : PTm n) := rank (joint H V B m k b) (k+b) m

def rows (H V B m k b : PTm n) :=
  RationalIntegralProjection.map (joint H V B m k b) (k+b) m

def lift (H V B m k b : PTm n) := sectionOf (joint H V B m k b) (k+b) m

ipra_subst joint [subst_vcatMat,subst_dual]
ipra_subst width [subst_rank,subst_joint]
ipra_subst rows [RationalIntegralProjection.subst_map,subst_joint]
ipra_subst lift [subst_sectionOf,subst_joint]

theorem integral (H V B m k b : PTm n) :
    let q := width H V B m k b
    Γ ⊢[PRAAx] integerRect (rows H V B m k b) q m ⋏ integerRect (lift H V B m k b) m q :=
  .andI (selected _ _ _).andE₁ (selected _ _ _).andE₂.andE₁

theorem through {R U Z C d q r : PTm n}
    (a : Γ ⊢[PRAAx] matEq (matMul (matMul Z X d m q) U d q m) Z d m)
    (h : Γ ⊢[PRAAx] matEq (matMul C Z r d m) R r m) :
    Γ ⊢[PRAAx] matEq (matMul R (matMul X U m q m) r m m) R r m := by
  have fixed := matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) a
  exact matEq_trans (matMul_congr_left _ r m m (matEq_symm h))
    (matEq_trans (matMul_assoc _ _ _ _ _ _ _)
      (matEq_trans (matMul_congr_right C r d m fixed) h))

theorem factor (H V B m k b : PTm n) :
    let q := width H V B m k b
    let W := matMul (lift H V B m k b) (rows H V B m k b) m q m
    let P := metricProjector H V m k
    Γ ⊢[PRAAx] matEq (matMul B W b m m) B b m ⋏ matEq (matMul P W m m m) P m m := by
  have h := (selected (Γ := Γ) (joint H V B m k b) (k+b) m).andE₂.andE₂.andE₂
  have d := through h (top (dual H V m k) B k b m)
  have p := projection_factors (Γ := Γ) H V m k
  refine .andI (through h (bot _ _ _ _ _)) ?_
  exact matEq_trans (matMul_congr_left _ m m m p)
    (matEq_trans (matMul_assoc _ _ _ _ _ _ _)
      (matEq_trans (matMul_congr_right _ m k m d) (matEq_symm p)))

theorem unchanged
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (bv : Γ ⊢[PRAAx] matEq (matMul B V b m k) (zeroMat b k) b k)
    (bx : Γ ⊢[PRAAx] matEq (matMul B X b m t) (zeroMat b t) b t) :
    let U := rows H V B m k b
    let q := width H V B m k b
    Γ ⊢[PRAAx] matEq (matMul U (matMul (metricProjector H V m k) X m m t) q m t)
      (matMul U X q m t) q t := by
  have support := rows_of_factor (matEq_symm (read (Γ := Γ) (joint H V B m k b) (k+b) m))
  have eq := extension_of_rows nz bv (matEq_refl _ _ _) support
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (on_kernel eq bx)

#print axioms integral
#print axioms factor
#print axioms unchanged

end LeanProofs.IPRA.Analysis.RationalProjectedQuotient
