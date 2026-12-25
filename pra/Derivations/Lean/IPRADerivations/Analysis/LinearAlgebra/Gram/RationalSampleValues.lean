import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalComplexEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSampleBounds
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianCoordinateDifferences

/-! # Sample bounds from the complex values at each basis element -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open RationalAlgebra (multiply_congr)
open RationalEmbeddedLength (entries)
open RationalGaussianEmbedding (embed embed_congr embed_equal coordinates_bound scaled_coordinates
  bounded_abs_iff)
open RationalMatrixAlgebra (cell_congr)
open RationalMatrixMagnitude (entries_of_cells)
open RationalMatrixScaling (scaleMat_at)

variable {M : PRAModel} {x : M.V} {E d R S Q A H : PTm 1}

private theorem row_entries (b : ∀ j, lt j d ∈ theory M x →
    bounded (embed (cell R zero j)) A one ∈ theory M x) :
    entries R one d A ∈ theory M x := by
  apply entries_of_cells
  intro i j hi hj
  ipra_derive [hi,h := b j hj]
  have e := cell_congr (.eqRefl R) (Order.eq_zero_of_lt_one hi) (.eqRefl j)
  exact (bounded_abs_iff _ _ (le_refl one)).iffMp
    (bound_congr (embed_congr e.eqSymm) (.eqRefl _) (.eqRefl _) h)

/-- Only the complex magnitude and one complex product distance
need to be estimated. The representative codes can differ. -/
theorem SampleBounds.of_values (Z : PTm 1 → PTm 1) (hq : le one Q ∈ theory M x)
    (values : ∀ i, lt i d ∈ theory M x → atPoint R S i (Z i) ∈ theory M x)
    (size : ∀ i, lt i d ∈ theory M x → bounded (Z i) A one ∈ theory M x)
    (prod : ∀ i j, lt i d ∈ theory M x → lt j d ∈ theory M x →
      distanceBounded (productValue E d R S i j) (qmul (Z i) (Z j)) H Q ∈ theory M x) :
    SampleBounds M x E d R S Q A H := by
  refine ⟨row_entries ?_,row_entries ?_,entries_of_cells ?_,entries_of_cells ?_⟩
  · intro j hj
    ipra_derive [v := values j hj,b := size j hj]
    exact bound_congr (embed_equal _ _ v.andE₁).eqSymm (.eqRefl _) (.eqRefl _)
      (coordinates_bound (le_refl one) b).andE₁
  · intro j hj
    ipra_derive [v := values j hj,b := size j hj]
    exact bound_congr (embed_equal _ _ v.andE₂).eqSymm (.eqRefl _) (.eqRefl _)
      (coordinates_bound (le_refl one) b).andE₂
  all_goals
    intro i j hi hj
    ipra_derive [hi,hj,hq,u := values i hi,v := values j hj,e := prod i j hi hj]
    apply (bounded_abs_iff _ _ (le_refl one)).iffMp
    have b := scaled_coordinates hq e
  · refine bound_congr (embed_congr (Prf.eqSymm ?_)) (.eqRefl _) (.eqRefl _) b.andE₁
    exact (scaleMat_at _ _ _ _ _ _ hi hj).eqTrans (multiply_congr (.eqRefl _) (real_cell E hi hj u v))
  · refine bound_congr (embed_congr (Prf.eqSymm ?_)) (.eqRefl _) (.eqRefl _) b.andE₂
    exact (scaleMat_at _ _ _ _ _ _ hi hj).eqTrans (multiply_congr (.eqRefl _) (imag_cell E hi hj u v))

#print axioms SampleBounds.of_values

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
