import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalTuple
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSampledAction
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalWordPermutation

/-! # Sampling the tuple action along a two-block unipotent subgroup -/

set_option autoImplicit false
set_option maxHeartbeats 235000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy (finiteHom inInterval subst_homRow)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes subst_permutes)
open LeanProofs.IPRA.Algebra.WordTranslations (translate translate_permutes translate_at args subst_args)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b : PTm n}

def radicalMove (rev : Bool) := translate rev (var 0)

def radicalArgs (p N b : PTm n) := pairT zero (args p (monus N b*b) zero)

ipra_subst radicalArgs [Algebra.WordTranslations.subst_args]

theorem radical_permutation (N b X : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] permutes (radicalMove false) (radicalMove true)
      (PackedRectangle.size p b (monus N b)) (pairT X (radicalArgs p N b)) := by
  ipra_rw [PackedRectangle.size_eq] using [subst_permutes]
  exact translate_permutes _ _ _ _ _ (le_trans Common.one_le_two hp)

theorem radical_move (p N b X Y : PTm n) :
    Γ ⊢[PRAAx] inst2 (radicalMove false) Y (pairT X (radicalArgs p N b)) ≐
      PackedRectangle.add p b (monus N b) Y X :=
  translate_at false (var 0) p (monus N b*b) zero zero X Y

private theorem mul_read (X : PTm n) {Y : PTm n} (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] le b N) (hy : Γ ⊢[PRAAx] lt Y (pw (pw p b) (monus N b))) :
    let z := radicalData p N b
    Γ ⊢[PRAAx] inst2 radicalTupleAt (inst2 (radicalMove false) Y (pairT X (radicalArgs p N b))) z ≐
      inst2 (Tuple.permutation false) (inst2 radicalTupleAt Y z)
        (pairT (inst2 radicalTupleAt X z) (Tuple.args p N one)) := by
  intro z
  refine (congrInst2 radicalTupleAt (radical_move p N b X Y) (.eqRefl z)).eqTrans ?_
  refine (radicalTuple_at _ _ _ _).eqTrans ((radical_tuple_product X hf hb hy).eqTrans ?_)
  exact congrInst2 _ (radicalTuple_at p N b Y).eqSymm
    (congrPairT (radicalTuple_at p N b X).eqSymm (.eqRefl _))

theorem radical_hom (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] le b N) :
    Γ ⊢[PRAAx] finiteHom radicalTupleAt (Tuple.permutation false)
      (radicalMove false) (radicalMove true) (pw (pw p b) (monus N b))
      (Tuple.total p N one) (radicalData p N b) (Tuple.args p N one) (radicalArgs p N b) := by
  refine .andI ?_ ?_
  · unfold inInterval
    ipra_enter [_hx] with [hf,hb] using [subst_field,subst_radicalData,Tuple.subst_total,subst_inst2]
    ipra_rw [radicalTuple_at]
    exact radical_tuple_lt _ hf hb
  ipra_enter [_hx] with [hf,hb] using [subst_homRow,subst_radicalData,Tuple.subst_args,
    subst_radicalArgs,subst_field]
  refine .andI (radical_permutation _ _ _ hf.andE₁) ?_
  ipra_enter [hy] with [hf,hb] using [subst_inst2,subst_pairT,subst_radicalData,Tuple.subst_args,
    subst_radicalArgs,subst_field]
  exact mul_read _ hf hb hy

#print axioms radical_permutation
#print axioms radical_move
#print axioms radical_hom

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
