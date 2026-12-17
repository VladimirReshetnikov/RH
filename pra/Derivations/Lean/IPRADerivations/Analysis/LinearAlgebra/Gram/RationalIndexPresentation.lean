import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnIndexReader

/-! # Index from a split integral presentation

For L = K A J with K split injective, J split surjective and A
nonsingular, the full index in the saturation is |det A|. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalFrameIndex

open_ipra
open PairedDiscriminants (magnitude)
open RationalCommonIndex (frameIndex)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect integer_mul integer_identity inversePair)
open RationalIntegralPlane (pair_magnitude)
open RationalIntegralProjection (rank rank_le)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L K D A J V a d m : PTm n}

theorem read_presentation
    (left : Γ ⊢[PRAAx] matEq (matMul D K a d a) (identityMat a) a a)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A a))
    (eq : Γ ⊢[PRAAx] matEq (matMul (matMul K A d a a) J d a m) L d m) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (ratInv A a) D a a d) L a d m) J a m := by
  let R := matMul (ratInv A a) D a a d
  have back := matEq_trans (matEq_symm (matMul_assoc D K A a d a a))
    (matEq_trans (matMul_congr_left A _ _ _ left) (matMul_id_left A a a))
  have inv := matEq_trans (matMul_assoc (ratInv A a) D (matMul K A d a a) a a d a)
    (matEq_trans (matMul_congr_right _ _ _ _ back) (ratInv_mul_left _ _ nz))
  exact matEq_trans (matMul_congr_right R _ _ _ (matEq_symm eq))
    (matEq_trans (matEq_symm (matMul_assoc R _ J a d a m))
      (matEq_trans (matMul_congr_left J _ _ _ inv) (matMul_id_left J a m)))

theorem presentation_index (il : Γ ⊢[PRAAx] integerRect L d m)
    (ik : Γ ⊢[PRAAx] integerRect K d a) (id' : Γ ⊢[PRAAx] integerRect D a d)
    (ia : Γ ⊢[PRAAx] integerMatrix A a) (ij : Γ ⊢[PRAAx] integerRect J a m)
    (iv : Γ ⊢[PRAAx] integerRect V m a)
    (left : Γ ⊢[PRAAx] matEq (matMul D K a d a) (identityMat a) a a)
    (split : Γ ⊢[PRAAx] matEq (matMul J V a m a) (identityMat a) a a)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A a))
    (eq : Γ ⊢[PRAAx] matEq (matMul (matMul K A d a a) J d a m) L d m) :
    Γ ⊢[PRAAx] rank L d m ≐ a ⋏ frameIndex L d m ≐ magnitude (determinant A a) := by
  have read := read_presentation left nz eq
  have upper := rank_le eq
  have size := rank_of_reader upper read split
  have unit : Γ ⊢[PRAAx] inversePair (matMul J V a m a) (identityMat a) a :=
    .andI (integer_mul ij iv) (.andI (integer_identity a) (matEq_trans (matMul_id_right _ a a) split))
  have idx := (column_index_read ij iv iv upper read split).eqTrans (pair_magnitude unit)
  ipra_rcases coefficient_product il iv size as ⟨ib,coords,prod⟩
  ipra_rcases split_basis size as ⟨ibasis,ir,inv⟩
  have drop := (congrMul (.eqRefl (frameIndex L d m)) idx).eqTrans (Common.mul_one_right _)
  let H := matMul K A d a a
  have back := matEq_trans (matMul_congr_left V _ _ _ (matEq_symm eq))
    (matEq_trans (matMul_assoc H J V d a m a)
      (matEq_trans (matMul_congr_right H _ _ _ split) (matMul_id_right H d a)))
  have same := coordinate_magnitude ik id' ibasis ir left inv ia ib nz
    (matEq_trans (matEq_symm back) coords)
  exact .andI size (drop.eqSymm.eqTrans (prod.eqTrans same.eqSymm))

#print axioms read_presentation
#print axioms presentation_index

end LeanProofs.IPRA.Analysis.RationalFrameIndex
