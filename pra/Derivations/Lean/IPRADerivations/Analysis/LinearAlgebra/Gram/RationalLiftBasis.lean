import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFullConstraint
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

/-! # The section and kernel of a full constraint form an integral basis -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalL1 (scalarAbs subst_scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockMatrices (hcatMat vcatMat subst_hcatMat)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_hcat_vcat matAdd_comm)
open RationalIntegralBlocks (integerRect subst_integerRect integer_vcat integer_hcat)
open RationalIntegralProjection (sectionOf)
open RationalIntegralSplitting (head splitting construct)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalUnimodularGram (abs_det)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem section_first {R V W X Y D a d p q : PTm n}
    (h : Γ ⊢[PRAAx] splitting R V W X Y D a d p q) :
    Γ ⊢[PRAAx] integerRect V d p ⋏ matEq (matMul R V a d p) (zeroMat a p) a p ⋏
      rationalEq (scalarAbs (determinant (hcatMat W V d q p) d)) (natCode one) := by
  unfold splitting at h
  ipra_rcases h as ⟨dim,iv,iw,ix,iy,ker,_,_,inv⟩
  refine .andI iv (.andI ker ?_)
  have width := dim.eqTrans (add_comm p q)
  have cols := integer_hcat iw iv
  have rows := integer_vcat iy ix
  have prod := matEq_trans (matMul_hcat_vcat W V Y X d q p d)
    (matEq_trans (matAdd_comm _ _ d d)
      (matEq_trans (matEq_symm (matMul_hcat_vcat V W X Y d p q d)) inv))
  ipra_rw [← width] at cols using [subst_integerRect]
  ipra_rw [← width] at rows using [subst_integerRect]
  ipra_rw [← width] at prod using [subst_matEq,subst_matMul]
  exact abs_det _ _ d cols rows prod

theorem lift_basis {R B a b d : PTm n} (dim : Γ ⊢[PRAAx] d ≐ a+b)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (vcatMat R B a b d) d)) :
    let V := head R a d
    let W := sectionOf R a d
    Γ ⊢[PRAAx] integerRect V d b ⋏ matEq (matMul R V a d b) (zeroMat a b) a b ⋏
      rationalEq (scalarAbs (determinant (hcatMat W V d a b) d)) (natCode one) := by
  have sizes := full_constraint dim nz
  have basis := section_first (construct (Γ := Γ) R a d)
  ipra_rw [sizes.andE₁,sizes.andE₂] at basis using [subst_integerRect,subst_matEq,subst_matMul,
    subst_zeroMat,subst_rationalEq,subst_scalarAbs,subst_determinant,subst_hcatMat]
  exact basis

#print axioms lift_basis

end LeanProofs.IPRA.Analysis.RationalMetricGraph
