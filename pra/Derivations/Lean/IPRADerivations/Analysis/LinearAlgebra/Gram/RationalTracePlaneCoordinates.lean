import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceAmbientChart
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceConstraintWeight

/-! # The four coordinate rows of a middle change and a hyperbolic identity -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockMatrices (blockDiagMat hcatMat vcatMat)
open RationalBlockPartitions (upper lower split_rows block_rows)
open RationalBlockTriangular (zeroMat matEq_hcatMat matEq_vcatMat matMul_blockDiag_vcat
  matMul_zero_right)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMetricGraph (Coordinates)
open RationalStarAlgebraTraceForm (blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def extend (A b a : PTm n) := hcatMat A (zeroMat b a) b b a

def rows (A p h r : PTm n) : Coordinates n :=
  let b := p+h
  let a := r+r
  let d := b+a
  let X := extend A b a
  let Y := lower b a
  ⟨matMul (upper p h) X p b d, matMul (lower p h) X h b d,
    matMul (upper r r) Y r a d, matMul (lower r r) Y r a d⟩

theorem weighted_lower (J b r : PTm n) :
    let a := r+r
    let d := b+a
    let Y := lower b a
    let U := matMul (upper r r) Y r a d
    let V := matMul (lower r r) Y r a d
    Γ ⊢[PRAAx] matEq (vcatMat (matMul J U r r d) V r r d)
      (hcatMat (zeroMat a b) (blockDiagMat J (identityMat r) r r) a b a) a d := by
  intro a d Y U V
  let H := blockDiagMat J (identityMat r) r r
  have split := matMul_congr_right H a a d (split_rows (Γ := Γ) Y r r d)
  have prod := matEq_trans (matMul_blockDiag_vcat (Γ := Γ) J (identityMat r) U V r r d)
    (matEq_vcatMat (matEq_refl _ _ _) (matMul_id_left V r d))
  refine matEq_trans (matEq_symm (matEq_trans split prod)) ?_
  exact matEq_trans (matMul_hcat_right H (zeroMat a b) (identityMat a) a a b a)
    (matEq_hcatMat (matMul_zero_right a a b H) (matMul_id_right H a a))

theorem weighted_rows (A T p t h : PTm n) :
    let r := t*h
    let b := p+h
    let d := b+(r+r)
    let x := (rows A p h r).weighted T t h d
    let H := blockDiagMat (blockMetric T t h) (identityMat r) r r
    Γ ⊢[PRAAx] matEq (x.chart p h d r) (blockDiagMat A H b (r+r)) d d := by
  intro r b d x H
  have top := matEq_symm (split_rows (Γ := Γ) (extend A b (r+r)) p h d)
  have bot := weighted_lower (Γ := Γ) (blockMetric T t h) b r
  exact matEq_trans (matEq_vcatMat top bot) (matEq_symm (block_rows A H b (r+r)))

#print axioms weighted_lower
#print axioms weighted_rows

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
