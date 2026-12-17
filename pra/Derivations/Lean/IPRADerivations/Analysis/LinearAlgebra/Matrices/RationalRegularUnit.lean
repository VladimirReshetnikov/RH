import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularCentral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedOrigin
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankUnit

/-! # The rank-zero coefficient is central and its kernel is the identity -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total subst_args subst_total permutation cyclic_zero relative_self eq_of_relative_zero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixAverages (delta delta_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem RationalMatrixAlgebra.isEq_ext {a b c d : PTm n}
    (h : Γ ⊢[PRAAx] (a ≐ b) ⟶ (c ≐ d)) (k : Γ ⊢[PRAAx] (c ≐ d) ⟶ (a ≐ b)) :
    Γ ⊢[PRAAx] isEq a b ≐ isEq c d := by
  ipra_cases (isEq_cases a b) as [z,o] with [h,k]
  · have nn := ne_of_isEq_zero z
    exact z.eqTrans (isEq_of_ne (.impI (nn.wk.impE (k.wk.impE Prf.hyp0)))).eqSymm
  · exact o.eqTrans (isEq_of_eq (h.impE (eq_of_isEq_one o))).eqSymm

namespace RationalProjectedEnergy.Regular

variable {q p d f i j : PTm n}

theorem central_delta (d f w : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] central delta (total q p d f) (args q p d f) w := by
  unfold central centralRow
  ipra_enter [hi,hj] with [hq,hp] using [subst_total,subst_args,subst_inst2,subst_pairT,subst_rationalEq]
  refine rationalEq_of_eq ((delta_at _ _).eqTrans (Prf.eqTrans ?_ (delta_at _ _).eqSymm))
  exact condVal_congr (isEq_ext (.impI (cyclic_zero hq.wk hp.wk hi.wk hj.wk Prf.hyp0))
    (.impI (cyclic_zero hq.wk hp.wk hj.wk hi.wk Prf.hyp0))) (.eqRefl _) (.eqRefl _)

theorem centralKernel_delta_at (w : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
    let N := total q p d f
    Γ ⊢[PRAAx] cell (centralKernel delta N (args q p d f) w) i j ≐ cell (identityMat N) i j := by
  refine (centralKernel_at delta _ w hi hj).eqTrans ((delta_at _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (identityMat_at _ _ _ hi hj).eqSymm
  refine condVal_congr (isEq_ext (.impI (eq_of_relative_zero hq.wk hp.wk hi.wk hj.wk Prf.hyp0)) ?_)
    (.eqRefl _) (.eqRefl _)
  exact .impI ((congrInst2 _ Prf.hyp0.eqSymm (.eqRefl _)).eqTrans (relative_self hq.wk hp.wk hi.wk))

theorem centralKernel_delta (d f w : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    Γ ⊢[PRAAx] matEq (centralKernel delta N (args q p d f) w) (identityMat N) N N := by
  dsimp only [matEq,matEqRow]
  ipra_enter [hi,hj] with [hq,hp] using [subst_total,subst_args,subst_rationalEq,subst_cell,
    subst_centralKernel,subst_identityMat]
  exact rationalEq_of_eq (centralKernel_delta_at _ hq hp hi hj)

#print axioms isEq_ext
#print axioms central_delta
#print axioms centralKernel_delta

end RationalProjectedEnergy.Regular

end LeanProofs.IPRA.Analysis
