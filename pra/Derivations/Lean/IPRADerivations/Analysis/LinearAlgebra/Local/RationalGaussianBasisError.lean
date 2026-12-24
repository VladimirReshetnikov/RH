import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSymmetricRowBound
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianDefectCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianDefectSymmetry
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianL1

/-! # Extending a Gaussian multiplication test on pairs of standard columns -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2900000

namespace LeanProofs.IPRA.Analysis.RationalRowEvaluation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.IntOrder (zabs)
open ComplexLogarithmRemainder (re im)
open GaussianL1 (norm1)
open RationalColumnHeight (height)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalStarAlgebraTraceForm (isCommRatAlg stdCol)

variable {M : PRAModel} {x : M.V} {d E e U V Q X Y H : PTm 1}

/-- It suffices to test the error on pairs of basis columns before
taking absolute values of the coefficients of the two inputs. -/
theorem basis_error (comm : isCommRatAlg E e d ∈ theory M x)
    (base : integerBasis E d ∈ theory M x)
    (iu : integerRect U one d ∈ theory M x) (iv : integerRect V one d ∈ theory M x)
    (basis : ∀ j k, lt j d ∈ theory M x → lt k d ∈ theory M x →
      le (norm1 (defect E d Q U V (stdCol d j) (stdCol d k))) H ∈ theory M x)
    (ix : integerRect X d one ∈ theory M x) (iy : integerRect Y d one ∈ theory M x) :
    le (two * norm1 (defect E d Q U V X Y)) (two * two * H * (d * height X d) * (d * height Y d))
      ∈ theory M x := by
  have reBound : le (zabs (re (defect E d Q U V X Y)))
      (d * (d * (H * height X d) * height Y d)) ∈ theory M x := by
    refine symmetric_row_bound (fun v w => re (defect E d Q U V v w)) ?_ ?_ ?_ ix iy
    · intro v a
      refine ⟨defectRow U U V E d Q v (-value U d v) (value V d v),?_⟩
      intro w b
      exact ipra_fact [base,iu,iv,a,b] => represents_re_defect Q base iu iv a b
    · intro v w a b
      exact ipra_fact [comm,base,iu,a,b] => re_symmetric Q V comm base iu a b
    · intro j k hj hk
      exact ipra_fact [h := basis j k hj hk] => le_trans (le_add_right _ _) h
  have imBound : le (zabs (im (defect E d Q U V X Y)))
      (d * (d * (H * height X d) * height Y d)) ∈ theory M x := by
    refine symmetric_row_bound (fun v w => im (defect E d Q U V v w)) ?_ ?_ ?_ ix iy
    · intro v a
      refine ⟨defectRow V U V E d Q v (-value V d v) (-value U d v),?_⟩
      intro w b
      exact ipra_fact [base,iu,iv,a,b] => represents_im_defect Q base iu iv a b
    · intro v w a b
      exact ipra_fact [comm,base,iv,a,b] => im_symmetric Q U comm base iv a b
    · intro j k hj hk
      exact ipra_fact [h := basis j k hj hk] => le_trans (le_add_left _ _) h
  ipra_derive [reBound,imBound]
  exact le_congr (.eqRefl _) (by ipra_ring)
    (mul_le_mul_left two (Common.add_le_add reBound imBound))

#print axioms basis_error

end LeanProofs.IPRA.Analysis.RationalRowEvaluation
