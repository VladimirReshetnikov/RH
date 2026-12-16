import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularIntegral
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGridBlocksIntegral
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGridRepresentation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeAgreement

/-! # Assemble the witnesses of a square array of residue comparisons -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalGrid

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockSchur (blk subst_blk)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerBasis integerRect subst_integerBasis subst_integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_right matSub_congr_matEq)
open RationalSkew (weighted subst_weighted)
open RationalStarAlgebraTraceForm (regRep subst_regRep regRep_congr_matEq regRep_sub
  isCommRatAlg subst_isCommRatAlg inRegAlg subst_inRegAlg inRegAlg_regRep blockMetric subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a h L B δ M x y z N i j R S X : PTm n}
open RationalCosetCode (Family witness subst_witness congruent subst_congruent)
open RationalIntegralBlocks (integer_mul integer_regular)
open RationalDivision (rationalEq_refl)
variable {F : Family}

def point (F : Family) (i x y : PTm n) :=
  witness (inst1 F.matrix x) (inst1 F.width x) (inst2 F.points i x) (inst2 F.points i y)

ipra_subst point [subst_witness,subst_inst1]

def blocks (F : Family) : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  let x := fstT v
  represent (fstT u) (sndT u) (inst1 F.width x) (point F (var 0) x (sndT v))

def quotient (F : Family) (E L N x y : PTm n) :=
  assemble (blocks F) N (inst1 F.width x) (pairT (pairT E L) (pairT x y))

ipra_subst quotient [subst_assemble,subst_pairT,subst_inst1]

theorem block_at (F : Family) (E L i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (blocks F) i (pairT (pairT E L) (pairT x y)) ≐
      represent E L (inst1 F.width x) (point F i x y) := by
  rw [inst2]
  simp [blocks,subst_represent,subst_point,subst_inst1]
  ipra_rw [fst_pair (pairT E L) (pairT x y),snd_pair (pairT E L) (pairT x y),
    fst_pair E L,snd_pair E L,fst_pair x y,snd_pair x y] using [subst_represent,subst_point,subst_inst1]

theorem quotient_integer (basis : Γ ⊢[PRAAx] integerBasis E (inst1 F.width x))
    (il : Γ ⊢[PRAAx] integerMatrix L (inst1 F.width x))
    (eq : Γ ⊢[PRAAx] F.equivalent (N*N) x y) :
    let r := N*inst1 F.width x
    Γ ⊢[PRAAx] integerRect (quotient F E L N x y) r r := by
  apply integral
  unfold integralList
  ipra_enter [hi] with [basis,il,eq] using [subst_integerMatrix,subst_inst1,subst_integerBasis,
    Family.subst_equivalent,subst_pairT]
  ipra_rw [block_at] using [subst_integerMatrix]
  exact integer_mul il (integer_regular basis (Family.at_column eq hi).andE₁)

#print axioms quotient_integer

end LeanProofs.IPRA.Analysis.RationalGrid
