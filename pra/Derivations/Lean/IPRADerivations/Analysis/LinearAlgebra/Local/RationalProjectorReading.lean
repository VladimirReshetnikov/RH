import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEvaluatedTrace
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTraceCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectorPartialTrace

/-! # Reading the rank of a scaled field projector

The trace after evaluation depends on the row only through its
value at the unit. Consequently the precision of that one scalar
already controls the rank reading, even for projectors with
denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalArithmetic (multiply)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isRatField)
open RationalBlockRank (count)
open RationalBlockTrace (partialTrace_projector)
open RationalDivision (subtract subtract_congr rationalEq_refl rationalEq_of_eq)
open RationalSignedInteger (natCode_congr)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_mul_cyclic matTrace_scale)
open RationalMatrixValuation (modAt scaleAt trace_modAt trace_scalar)
open RationalPrimeSumFloor (atLeast floor_of_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k E u m h A L : PTm n}

theorem trace_projector_reading (L : PTm n) (field : Γ ⊢[PRAAx] isRatField E u h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (q : Γ ⊢[PRAAx] idempotent A (m*h)) :
    Γ ⊢[PRAAx] matTrace (rationalEvaluation m h u L A) m ≐
      multiply (natCode (count A m m h)) (matTrace (matMul L u one h one) one) := by
  let W := matMul u L h one h
  let r := natCode (count A m m h)
  have e := matEq_trans (matMul_congr_right W h h h (partialTrace_projector field ha q))
    (matEq_trans (scaleMat_mul_left r W (identityMat h) h h h)
      (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right W h h)))
  exact ipra_chain [trace_rationalEvaluation m h u L A,matTrace_congr_matEq e,matTrace_scale r W h,
    multiply_congr (.eqRefl r) (matTrace_mul_cyclic u L h one)]

theorem trace_scaled_projector (b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (q : Γ ⊢[PRAAx] idempotent A (m*h))
    (row : Γ ⊢[PRAAx] modAt p k (matMul L u one h one) (identityMat one) one one) :
    let V := rationalEvaluation m h u L (scaleMat (natCode b) A (m*h) (m*h))
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat k) (subtract (matTrace V m) (natCode (b*count A m m h))) := by
  let r := count A m m h
  let V := rationalEvaluation m h u L (scaleMat (natCode b) A (m*h) (m*h))
  let X := matMul L u one h one
  let c := matTrace X one
  have e : Γ ⊢[PRAAx] matTrace V m ≐
      matTrace (scaleMat (natCode (b*r)) (matMul L u one h one) one one) one :=
    ipra_chain [matTrace_congr_matEq (evaluation_scale m h u L A (natCode b)),
      matTrace_scale (natCode b) (rationalEvaluation m h u L A) m,
      multiply_congr (.eqRefl (natCode b)) (trace_projector_reading L field ha q),
      ← multiply_associative (natCode b) (natCode r) c,multiply_congr (natCode_multiply b r) (.eqRefl c),
      ← matTrace_scale (natCode (b*r)) X one]
  have t := trace_modAt hp (scaleAt (b*r) hp row)
  have rhs := (trace_scalar (Γ := Γ) (b*r) one).eqTrans (natCode_congr (Common.mul_one_right (b*r)))
  exact floor_of_equal _ _ _ _ hp (rationalEq_of_eq (subtract_congr e rhs.eqSymm)) t

#print axioms trace_projector_reading
#print axioms trace_scaled_projector

end LeanProofs.IPRA.Analysis.RationalSplitColumn
