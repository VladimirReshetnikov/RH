import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaugeTranslations
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeanTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularCentral

/-! # Characters give central coefficients

Cyclicity holds both for ordinary characters and for the traces computed
after a commuting linear map. The latter need no idempotence hypothesis. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (permutation)
open GaussianRationalPermutationSum (range_at)
open RationalArgmin (subst_rationalEq)
open RationalCyclicAction (translateEntry translateEntry_at)
open RationalDivision (rationalEq_of_eq)
open RationalIntegralProjection (traceWeights subst_traceWeights traceWeights_at)
open RationalInvariantSubspace (action_mul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq matTrace_mul_cyclic)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M m : PTm n}

namespace RationalMatrixTraceAndProjectors

theorem trace_mul_cyclic_of_commute (B : PTm n) {A : PTm n}
    (comm : Γ ⊢[PRAAx] matEq (matMul M A m m m) (matMul A M m m m) m m) :
    Γ ⊢[PRAAx] matTrace (matMul M (matMul A B m m m) m m m) m ≐
      matTrace (matMul M (matMul B A m m m) m m m) m := by
  have e := matEq_trans (matEq_symm (matMul_assoc M A B m m m m))
    (matEq_trans (matMul_congr_left B m m m comm) (matMul_assoc A M B m m m m))
  exact (matTrace_congr_matEq e).eqTrans ((matTrace_mul_cyclic _ _ _ _).eqTrans
    (matTrace_congr_matEq (matMul_assoc M B A m m m m)))

end RationalMatrixTraceAndProjectors

namespace RationalProjectedEnergy.Regular

variable {U v : PTm 2} {N y u : PTm n}

theorem central_character (act : Γ ⊢[PRAAx] leftAction U (permutation false) v N m y u) :
    Γ ⊢[PRAAx] central (character U) N u (pairT y m) := by
  dsimp only [central,centralRow]
  ipra_enter [hi,hj] with [act] using [subst_leftAction,subst_rationalEq,subst_inst2]
  apply rationalEq_of_eq
  refine (character_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (character_at _ _ _ _).eqSymm)
  exact (matTrace_congr_matEq (action_mul act hi hj)).eqTrans
    ((matTrace_mul_cyclic _ _ _ _).eqTrans (matTrace_congr_matEq (action_mul act hj hi)).eqSymm)

theorem central_traceWeights (comm : Γ ⊢[PRAAx] preserves U M N m y)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) v N m y u) :
    Γ ⊢[PRAAx] central translateEntry N u (traceWeights U M m N y) := by
  dsimp only [central,centralRow]
  ipra_enter [hi,hj] with [act,comm] using [subst_leftAction,subst_preserves,subst_rationalEq,
    subst_inst2,subst_traceWeights]
  rw [translateEntry_at,translateEntry_at]
  apply rationalEq_of_eq
  have ij := range_at _ _ _ _ (action_at act hi).andE₁.andE₁ hj
  have ji := range_at _ _ _ _ (action_at act hj).andE₁.andE₁ hi
  refine (traceWeights_at _ _ _ _ ij).eqTrans (Prf.eqTrans ?_ (traceWeights_at _ _ _ _ ji).eqSymm)
  refine (matTrace_congr_matEq (matMul_congr_right _ _ _ _ (action_mul act hi hj))).eqTrans ?_
  refine (RationalMatrixTraceAndProjectors.trace_mul_cyclic_of_commute _ (preserves_at comm hi)).eqTrans ?_
  exact (matTrace_congr_matEq (matMul_congr_right _ _ _ _ (action_mul act hj hi))).eqSymm

#print axioms central_character
#print axioms central_traceWeights

end RationalProjectedEnergy.Regular

end LeanProofs.IPRA.Analysis
