import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelFamilyDifferences
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnListImage

/-! # Kernel differences from vanishing on the packed lists -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalBlockRank.KernelFamily

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq rationalEq_congr)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at)
open RationalColumnList (pack subst_pack product)
open private lt_one_eq_zero from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalOrthogonalBasis (colVec colVec_at subst_colVec)
open RationalStarAlgebraTraceForm (blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : KernelFamily} {N x y i : PTm n}

def vanishes (F : KernelFamily) (N x : PTm n) :=
  let b := inst1 F.rows x * inst1 F.degree x
  let m := inst1 F.cols x * inst1 F.degree x
  matEq (matMul (inst1 F.constraint x) (pack F.ambient m N x) b m N) (zeroMat b N) b N

ipra_subst vanishes [subst_inst1,subst_matEq,subst_matMul,subst_pack,subst_zeroMat]

private theorem zero_column {A b : PTm n} (matrix : Γ ⊢[PRAAx] matEq A (zeroMat b N) b N)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (colVec A b i) (zeroMat b one) b one := by
  unfold matEq matEqRow
  ipra_enter [hr,hc] with [matrix,hi] using
    [subst_matEq,subst_zeroMat,subst_colVec,subst_rationalEq,subst_cell]
  have e := lt_one_eq_zero hc
  ipra_rw [e] using [subst_cell,subst_rationalEq,subst_colVec,subst_zeroMat]
  exact rationalEq_congr (colVec_at _ _ _ _ hr).eqSymm
    ((zeroMat_at _ _ _ _ hr hi).eqTrans (zeroMat_at _ _ _ _ hr (le_refl one)).eqSymm)
    (matEq_at matrix hr hi)

theorem vanishes_at (sx : Γ ⊢[PRAAx] F.vanishes N x) (hi : Γ ⊢[PRAAx] lt i N) :
    let b := inst1 F.rows x * inst1 F.degree x
    let m := inst1 F.cols x * inst1 F.degree x
    Γ ⊢[PRAAx] matEq (matMul (inst1 F.constraint x) (inst2 F.ambient i x) b m one)
      (zeroMat b one) b one :=
  matEq_trans (matEq_symm (product F.ambient _ _ _ x hi)) (zero_column sx hi)

theorem equation (sx : Γ ⊢[PRAAx] F.vanishes N x) (sy : Γ ⊢[PRAAx] F.vanishes N y)
    (a : Γ ⊢[PRAAx] F.sameInput x y) (h : Γ ⊢[PRAAx] F.differences N x y)
    (hi : Γ ⊢[PRAAx] lt i N) :
    let P := inst1 F.constraint x
    let W := inst1 F.scalar x
    let u := inst1 F.rows x
    let v := inst1 F.cols x
    let d := inst1 F.degree x
    let X := inst2 F.ambient i x
    let Y := inst2 F.ambient i y
    let V := kernelLift P W u v d X Y
    let m := v*d
    let b := u*d
    Γ ⊢[PRAAx] integerRect V m one ⋏ matEq (matMul P V b m one) (zeroMat b one) b one ⋏
      matEq (matSub X Y m one) (matMul (blockMetric W v d) V m m one) m one := by
  have eq : Γ ⊢[PRAAx] F.comparison i x y := by
    ipra_elim h at i with [hi] using [differences,subst_comparison]
  have right := vanishes_at sy hi
  unfold sameInput atInput at a
  ipra_rcases a as ⟨c,_,r,s,t⟩
  ipra_rw [c,r,s,t] at right using [subst_matEq,subst_matMul,subst_zeroMat,subst_inst1,subst_inst2]
  exact .impE eq (matEq_trans (vanishes_at sx hi) (matEq_symm right))

#print axioms vanishes_at
#print axioms equation

end LeanProofs.IPRA.Analysis.RationalBlockRank.KernelFamily
