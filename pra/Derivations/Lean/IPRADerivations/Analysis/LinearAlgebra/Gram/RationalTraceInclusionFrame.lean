import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneSeed
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFramePull

/-! # The fixed inclusions satisfy the three frame equations directly

The middle change fixes the negative summand. Computing its action
on the inclusions avoids any nonvanishing condition on the chart. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (upper lower top bot)
open RationalBlockTriangular (zeroMat matMul_hcat_vcat matMul_zero_left matAdd_congr_matEq
  matAdd_zero_right)
open RationalMatrixAlgebra
open RationalMetricGraph.Coordinates (frame last_reader)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h r d k : PTm n}

theorem inclusion_frame (P N : PTm n) (size : Γ ⊢[PRAAx] p ≐ k+h)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r)) :
    let x := rows (middleChange P N k h) p h r
    Γ ⊢[PRAAx] x.frame (inclusions p h r) p h r d := by
  intro x
  unfold frame
  ipra_rw [dim] using [subst_matEq,subst_matMul]
  let b := p+h
  let a := r+r
  let D := b+a
  let w := r+h
  let S := inclusions p h r
  let A := middleChange P N k h
  let L := vcatMat (zeroMat p w) (lower r h) p h w
  let R := vcatMat (zeroMat r w) (upper r h) r r w
  have fix := matEq_trans (matMul_hcat_vcat A (zeroMat b a) L R b b a w)
    (matEq_trans (matAdd_congr_matEq (middle_fixes P N (lower r h) w size)
      (matMul_zero_left b a w R)) (matAdd_zero_right L b w))
  have read (Y m : PTm n) := matEq_trans (matMul_assoc Y (extend A b a) S m b D w)
    (matMul_congr_right Y _ _ _ fix)
  have tail := matEq_trans (matMul_assoc (Γ := Γ) (upper r r) (lower b a) S r a D w)
    (matEq_trans (matMul_congr_right _ _ _ _ (bot L R b a w)) (top _ _ r r w))
  exact .andI (matEq_trans (read (upper p h) p) (top _ _ p h w)) (.andI tail
    (matEq_trans (read (lower p h) h) (matEq_trans (bot _ _ p h w) (last_reader r h))))

#print axioms inclusion_frame

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
