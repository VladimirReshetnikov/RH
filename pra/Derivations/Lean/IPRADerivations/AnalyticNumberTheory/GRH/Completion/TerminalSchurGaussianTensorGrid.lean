import IPRADerivations.Analysis.Integration.Moments.Even.GaussianEvenMomentWholeLine
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalTupleExpansion
import IPRADerivations.Core.InductTactics

/-! The finite rectangular product grid uses the same signed axis cells
as the actual whole-line Gaussian observation. Sum over all grid words
by the exact finite tensor expansion. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianTensorGrid

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCompactRiemannName (sampleBody sampleData quadrature)
open GaussianEvenMomentSymmetricGrid (evaluatorF momentData symmetricGrid)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalFiniteSum (sum sum_add sum_multiply multiplyBody)
open GaussianRationalFiniteProduct (qprod product_congr_bounded)
open GaussianRationalFubini (row rowSumBody row_sum_at)
open GaussianRationalReciprocal (power power_zero power_succ)
open GaussianRationalRiemannRefinement (weight)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTupleExpansion (rowProduct tupleSum expansion_total)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev pos : PTm 2 := sampleBody (evaluatorF false)
private abbrev negRow : PTm 2 := sampleBody (evaluatorF true)

def axisBody : PTm 2 := multiplyBody (GaussianRationalFiniteSum.addBody pos negRow)

def axisData (p M a C E c d : PTm n) :=
  pairT (weight C E M) (sampleData p M a C E (momentData zero c d))

ipra_subst axisData [GaussianRationalRiemannRefinement.subst_weight,GaussianCompactRiemannName.subst_sampleData,
  GaussianEvenMomentSymmetricGrid.subst_momentData]

/-- The paired cells sum to the original symmetric axis quadrature. -/
theorem axis_sum (p M a C E c d : PTm n) :
    Γ ⊢[PRAAx] sum axisBody M (axisData p M a C E c d) ≐ symmetricGrid p M a C E zero c d := by
  let w := weight C E M
  let y := sampleData p M a C E (momentData zero c d)
  exact (sum_multiply (GaussianRationalFiniteSum.addBody pos negRow) w M y).eqTrans
    ((qmul_congr (.eqRefl w) (GaussianRationalFiniteSum.sum_add pos negRow M y)).eqTrans (qmul_add w (sum pos M y) (sum negRow M y)))

/-- All real coordinates use the exact same axis cell function. -/
def tensorBody : PTm 3 := inst2 axisBody (var 1) (var 2)

private theorem matrix_at (i j x : PTm n) : inst3 tensorBody i j x = inst2 axisBody j x := by
  simp only [tensorBody,inst2,inst3,Syn.subst_subst]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem row_same (i M x : PTm n) : Γ ⊢[PRAAx] row tensorBody i M x ≐ sum axisBody M x := by
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_inside]
  refine (congrInst3 tensorBody (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans ?_
  rw [matrix_at]
  exact .eqRefl _

private theorem constant_power (z D : PTm n) : Γ ⊢[PRAAx] qprod (var 1 : PTm 2) D z ≐ power z D := by
  ipra_induct_upto D using [GaussianRationalFiniteProduct.subst_qprod,GaussianRationalReciprocal.subst_power]
  · exact (GaussianRationalFiniteProduct.product_zero _ _).eqTrans (power_zero _).eqSymm
  · refine (GaussianRationalFiniteProduct.product_succ _ _ _).eqTrans ?_
    exact (qmul_congr Prf.hyp1 (.eqRefl _)).eqTrans (power_succ _ _).eqSymm

/-- In any finite dimension the Gaussian box integral factors as the
power of the original symmetric axis quadrature. -/
theorem tensor (p M a C E c d D : PTm n) :
    Γ ⊢[PRAAx] tupleSum tensorBody M D (axisData p M a C E c d) ≐
      power (symmetricGrid p M a C E zero c d) D := by
  let x := axisData p M a C E c d
  let z := symmetricGrid p M a C E zero c d
  refine (expansion_total tensorBody M D x).eqSymm.eqTrans ?_
  refine (product_congr_bounded (rowSumBody tensorBody) (var 1) D (pairT M x) z ?_).eqTrans (constant_power z D)
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_inside] using [x,z,subst_axisData,GaussianEvenMomentSymmetricGrid.subst_symmetricGrid]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let x' := axisData (sh p) (sh M) (sh a) (sh C) (sh E) (sh c) (sh d)
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact (row_sum_at tensorBody i (sh M) x').eqTrans
    ((row_same i (sh M) x').eqTrans (axis_sum (sh p) (sh M) (sh a) (sh C) (sh E) (sh c) (sh d)))

#print axioms tensor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianTensorGrid
