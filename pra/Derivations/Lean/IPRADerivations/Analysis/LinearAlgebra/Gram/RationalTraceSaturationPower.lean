import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPowerTrace
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairedBlocks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMeetFactors

/-! # Discriminant powers in an integral pairing with a field subspace

The field generators and the integral columns may differ in number.
It suffices that they span the same rational space. The other family in
the pairing need only be integral. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalRowIndependence (transpose)
open PairedDiscriminants (magnitude)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockRank (count)
open RationalBlockTriangular (determinant_transpose)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_trans)
open RationalIntegralBlocks (integerRect integerBasis integer_basis_trace)
open RationalMatrixAlgebra
open RationalMeetFactors (magnitude_eq)
open RationalMetricPairing (pairing)
open RationalPairedBlocks (pairing_swap)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram traceForm isStarAlg)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C G A K S Z u v h : PTm n}

theorem span_power {q X Y : PTm n} (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (pow : Γ ⊢[PRAAx] unitTop E h) (hh : Γ ⊢[PRAAx] le one h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a u u h G)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h))
    (ik : Γ ⊢[PRAAx] integerRect K (u*h) q) (is : Γ ⊢[PRAAx] integerRect S (u*h) q)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (ak : Γ ⊢[PRAAx] matEq (matMul A X (u*h) (v*h) q) K (u*h) q)
    (ka : Γ ⊢[PRAAx] matEq (matMul K Y (u*h) q (v*h)) A (u*h) (v*h)) :
    let T := basisTraceGram E C h
    let H := traceForm T G u h
    let P := determinant (pairing H K S (u*h) q) q
    let r := count A u v h
    let e := pw (magnitude (determinant T h)) r
    let z := magnitude (determinant (pairing (traceForm (topForm E C h) G u h) S K (u*h) q) q)
    (Γ ⊢[PRAAx] symmetric H (u*h)) → (Γ ⊢[PRAAx] nonzero P) →
    (Γ ⊢[PRAAx] q ≐ h*r ⋏ magnitude P ≐ z*e ⋏ le one z ⋏ le e (magnitude P)) := by
  intro T H P r e z sym nz
  let d := u*h
  let B := pairing H S K d q
  let L := matMul (transpose S d q) H q d d
  have swap := rationalEq_trans (determinant_congr_matEq _ _ q (pairing_swap H K S d q sym))
    (determinant_transpose _ q)
  have nb := nonzero_of_rationalEq nz swap
  have retraction := matEq_trans (matMul_assoc (ratInv B q) L K q q d q)
    (ratInv_mul_left B q nb)
  ipra_rcases power_index field star ic basis pow hh hg ig is ik ha ak ka retraction nb
    as ⟨size,prod,pos,bound⟩
  have it := integer_basis_trace star ic basis
  have eq := magnitude_eq (integral_trace_pair it ig is ik) (integral_trace_pair it ig ik is) swap
  exact .andI size (.andI (eq.eqSymm.eqTrans prod) (.andI pos (le_congr (.eqRefl _) eq bound)))

theorem saturation_power (field : Γ ⊢[PRAAx] isRatField E a h)
    (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (ic : Γ ⊢[PRAAx] integerMatrix C h) (basis : Γ ⊢[PRAAx] integerBasis E h)
    (pow : Γ ⊢[PRAAx] unitTop E h) (hh : Γ ⊢[PRAAx] le one h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a u u h G)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h))
    (ik : Γ ⊢[PRAAx] integerRect K (u*h) (v*h)) (is : Γ ⊢[PRAAx] integerRect S (u*h) (v*h))
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (span : Γ ⊢[PRAAx] matEq A (matMul K Z (u*h) (v*h) (v*h)) (u*h) (v*h))
    (inv : Γ ⊢[PRAAx] nonzero (determinant Z (v*h))) :
    let T := basisTraceGram E C h
    let H := traceForm T G u h
    let P := determinant (pairing H K S (u*h) (v*h)) (v*h)
    (Γ ⊢[PRAAx] symmetric H (u*h)) → (Γ ⊢[PRAAx] nonzero P) →
    (Γ ⊢[PRAAx] le (pw (magnitude (determinant T h)) v) (magnitude P)) := by
  intro T H P sym nz
  let d := u*h
  let q := v*h
  have back := matEq_trans (matMul_congr_left (ratInv Z q) d q q span)
    (matEq_trans (matMul_assoc K Z _ d q q q)
      (matEq_trans (matMul_congr_right K d q q (ratInv_mul_right Z q inv)) (matMul_id_right K d q)))
  have result := span_power field star ic basis pow hh hg ig ik is ha back (matEq_symm span) sym nz
  have dim := Common.mul_cancel_eq (Common.pos_of_one_le hh) (result.andE₁.eqSymm.eqTrans
    (mul_comm v h))
  have bound := result.andE₂.andE₂.andE₂
  ipra_rw [dim] at bound
  exact bound

#print axioms span_power
#print axioms saturation_power

end LeanProofs.IPRA.Analysis.RationalMetricGraph
