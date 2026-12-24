import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRowBound
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianL1

/-! # An upper bound for a Gaussian evaluation from basis images -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalRowEvaluation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open ComplexLogarithmRemainder (re im eval_re_code eval_im_code)
open LeanProofs.IPRA.IntOrder (zabs)
open GaussianL1 (norm1)
open RationalColumnHeight (height)
open RationalIntegralBlocks (integerRect)
open RationalRepresentations (scalar_congr)
open RationalStarAlgebraTraceForm (stdCol)

variable {M : PRAModel} {x : M.V} {U V d X L : PTm 1}

/-- A bound on each basis image controls both signed rows. -/
theorem basis_bound (iu : integerRect U one d ∈ theory M x) (iv : integerRect V one d ∈ theory M x)
    (basis : ∀ j, lt j d ∈ theory M x → le (norm1 (evaluate U V d (stdCol d j))) L ∈ theory M x)
    (ix : integerRect X d one ∈ theory M x) :
    le (norm1 (evaluate U V d X)) (two * L * (d * height X d)) ∈ theory M x := by
  have reBound : le (zabs (re (evaluate U V d X))) (d * (L * height X d)) ∈ theory M x := by
    refine row_bound (R := U) (fun z => re (evaluate U V d z)) ?_ ?_ ix
    · intro z iz
      ipra_derive [iu,iz]
      exact scalar_congr (.eqRefl _) (ZT.derive (eval_re_code _ _).symm) (.eqRefl _)
        (represents_dot iu iz)
    · intro j hj
      exact ipra_fact [h := basis j hj] => le_trans (le_add_right _ _) h
  have imBound : le (zabs (im (evaluate U V d X))) (d * (L * height X d)) ∈ theory M x := by
    refine row_bound (R := V) (fun z => im (evaluate U V d z)) ?_ ?_ ix
    · intro z iz
      ipra_derive [iv,iz]
      exact scalar_congr (.eqRefl _) (ZT.derive (eval_im_code _ _).symm) (.eqRefl _)
        (represents_dot iv iz)
    · intro j hj
      exact ipra_fact [h := basis j hj] => le_trans (le_add_left _ _) h
  ipra_derive [reBound,imBound]
  exact le_congr (.eqRefl _) (by ipra_ring) (Common.add_le_add reBound imBound)

#print axioms basis_bound

end LeanProofs.IPRA.Analysis.RationalRowEvaluation
