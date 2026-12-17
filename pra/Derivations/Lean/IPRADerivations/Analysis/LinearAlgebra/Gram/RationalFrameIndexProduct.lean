import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameBasisChange
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCoordinateIndex

/-! # Index through an intermediate integral column lattice

For a full rank selection, the index in the saturation factors as
the index in the complete image times the index of the complete
image in its saturation. The generating family can be redundant. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalFrameIndex

open_ipra
open PairedDiscriminants (magnitude)
open RationalCommonIndex (frameIndex)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect integer_mul integer_identity subst_integerRect)
open RationalIntegralProjection (rank selected read reader_left)
open RationalMatrixAlgebra
open RationalMetricGraph (integral_basis columnIndex identity_column_index)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B P Y Q a d u v : PTm n}

def coefficients (B Y d u a : PTm n) :=
  matMul (change B d u) (matMul (RationalIntegralProjection.map B d u) Y a u a) a a a

theorem split_basis (size : Γ ⊢[PRAAx] rank B d u ≐ a) :
    let K := basis B d u
    let R := reader B d u
    Γ ⊢[PRAAx] integerRect K d a ⋏ integerRect R a d ⋏
      matEq (matMul R K a d a) (identityMat a) a a := by
  ipra_rcases RationalSaturation.saturated (reader_left (selected (Γ := Γ) B d u) (read B d u))
    as ⟨ik,ir,inv,_,_⟩
  have facts : Γ ⊢[PRAAx] integerRect (basis B d u) d (rank B d u) ⋏
      integerRect (reader B d u) (rank B d u) d ⋏
      matEq (matMul (reader B d u) (basis B d u) (rank B d u) d (rank B d u))
        (identityMat (rank B d u)) (rank B d u) (rank B d u) :=
    .andI ik (.andI ir inv)
  ipra_rw [size] at facts using [subst_integerRect,subst_matEq,subst_matMul,subst_identityMat]
  exact facts

theorem coefficient_product (ib : Γ ⊢[PRAAx] integerRect B d u)
    (iy : Γ ⊢[PRAAx] integerRect Y u a) (size : Γ ⊢[PRAAx] rank B d u ≐ a) :
    let W := coefficients B Y d u a
    Γ ⊢[PRAAx] integerMatrix W a ⋏
      matEq (matMul B Y d u a) (matMul (basis B d u) W d a a) d a ⋏
      frameIndex B d u * columnIndex B Y d u a ≐ magnitude (determinant W a) := by
  ipra_rcases integral_basis ib size as ⟨_,ia,idx⟩
  ipra_rcases factor ib iy size as ⟨it,eq⟩
  have iw := integer_mul ia it
  exact .andI iw (.andI eq ((congrMul idx (.eqRefl _)).eqTrans
    (integer_product ia it iw (matEq_refl _ a a))))

theorem index_positive (ib : Γ ⊢[PRAAx] integerRect B d u) :
    Γ ⊢[PRAAx] le one (frameIndex B d u) := (spec ib).andE₂.andE₁

theorem equal_products (ib : Γ ⊢[PRAAx] integerRect B d u)
    (iy : Γ ⊢[PRAAx] integerRect Y u a) (size : Γ ⊢[PRAAx] rank B d u ≐ a)
    (ip : Γ ⊢[PRAAx] integerRect P d v) (iq : Γ ⊢[PRAAx] integerRect Q v a)
    (width : Γ ⊢[PRAAx] rank P d v ≐ a)
    (pos : Γ ⊢[PRAAx] le one (columnIndex B Y d u a))
    (eq : Γ ⊢[PRAAx] matEq (matMul B Y d u a) (matMul P Q d v a) d a) :
    Γ ⊢[PRAAx] frameIndex B d u * columnIndex B Y d u a ≐
      frameIndex P d v * columnIndex P Q d v a := by
  ipra_rcases coefficient_product ib iy size as ⟨ia,l,e⟩
  ipra_rcases coefficient_product ip iq width as ⟨ic,r,f⟩
  ipra_rcases split_basis size as ⟨ik,ir,left⟩
  ipra_rcases split_basis width as ⟨il,is',right⟩
  have nz := le_congr (.eqRefl _) e (Common.one_le_mul _ _ (index_positive ib) pos)
  have same := matEq_trans (matEq_symm l) (matEq_trans eq r)
  exact e.eqTrans ((coordinate_magnitude ik ir il is' left right ia ic nz same).eqTrans f.eqSymm)

theorem index_of_selection (ib : Γ ⊢[PRAAx] integerRect B d a)
    (full : Γ ⊢[PRAAx] rank B d a ≐ a)
    (ip : Γ ⊢[PRAAx] integerRect P d v) (iq : Γ ⊢[PRAAx] integerRect Q v a)
    (size : Γ ⊢[PRAAx] rank P d v ≐ a)
    (eq : Γ ⊢[PRAAx] matEq B (matMul P Q d v a) d a) :
    Γ ⊢[PRAAx] frameIndex B d a ≐ frameIndex P d v * columnIndex P Q d v a := by
  have unit := identity_column_index full
  have drop := (congrMul (.eqRefl (frameIndex B d a)) unit).eqTrans (Common.mul_one_right _)
  exact drop.eqSymm.eqTrans (equal_products ib (integer_identity a) full ip iq size
    (le_congr (.eqRefl _) unit.eqSymm (le_refl one)) (matEq_trans (matMul_id_right B d a) eq))

#print axioms split_basis
#print axioms coefficient_product
#print axioms equal_products
#print axioms index_of_selection

end LeanProofs.IPRA.Analysis.RationalFrameIndex
