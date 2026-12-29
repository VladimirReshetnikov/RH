import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalTestRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleMul
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationCommutation

/-! # Entries of a translated radical sum

The action of g reads the row at g⁻¹x. Multiplying on the right by
that permutation matrix therefore selects column g y. The entry in
row x counts parameters U with u(U)⁻¹ x = g y, so the row is indexed
by the two-sided translate g⁻¹ U_b x. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size
open LeanProofs.IPRA.Analysis
open PackedRectangle (size subst_size)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalFiniteSum (sum subst_sum sum_ext termwiseEq)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalGreedySubspaceSelection (matSum_at)
open private matSumCellBody_at from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
open RationalMatrixAlgebra (cell_congr condVal subst_condVal isEq subst_isEq identityMat_at subst_matMul)
open RationalSignedPairing (moved moved_at)
open RationalTranslatedRank (tupleAction tuple_action_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d b g x y : PTm n}

def radicalDeltaData (p d b g x y : PTm n) :=
  pairT (radicalData p d b) (pairT x (tupleMul p d g y))

def radicalDelta : PTm 2 :=
  let a := fstT (var 1)
  let p := fstT a
  let d := fstT (sndT a)
  let b := sndT (sndT a)
  let u := radicalTuple p d b (var 0)
  let r := sndT (var 1)
  condVal (isEq (Tuple.move true p d one u (fstT r)) (sndT r)) scalarOne scalarZero

def radicalIndicator (p d b g x y : PTm n) :=
  sum radicalDelta (size p b (monus d b)) (radicalDeltaData p d b g x y)

ipra_subst radicalDeltaData [subst_radicalData,subst_tupleMul]
ipra_subst radicalIndicator [subst_sum,subst_size,subst_radicalDeltaData]

theorem radicalDelta_at (p d b g x y U : PTm n) :
    Γ ⊢[PRAAx] inst2 radicalDelta U (radicalDeltaData p d b g x y) ≐
      condVal (isEq (Tuple.move true p d one (radicalTuple p d b U) x)
        (tupleMul p d g y)) scalarOne scalarZero := by
  unfold radicalDeltaData radicalData
  ipra_eval! [radicalDelta,subst_condVal,subst_isEq,Tuple.subst_move,subst_radicalTuple,
    subst_scalarOne,subst_scalarZero]

private theorem radical_action_entry (U : PTm n) (hf : Γ ⊢[PRAAx] field p d)
    (hb : Γ ⊢[PRAAx] le b d) (hg : Γ ⊢[PRAAx] lt g (Tuple.total p d one))
    (hx : Γ ⊢[PRAAx] lt x (Tuple.total p d one)) (hy : Γ ⊢[PRAAx] lt y (Tuple.total p d one)) :
    let m := Tuple.total p d one
    let a := pairT (radicalData p d b) (pairT m (Tuple.args p d one))
    Γ ⊢[PRAAx] cell (inst2 (moved radicalTupleAt tupleAction) U a) x (tupleMul p d g y) ≐
      inst2 radicalDelta U (radicalDeltaData p d b g x y) := by
  intro m a
  have e := (moved_at (Γ := Γ) radicalTupleAt tupleAction U (radicalData p d b)
    (pairT m (Tuple.args p d one))).eqTrans
    ((congrInst2 tupleAction (radicalTuple_at _ _ _ _) (.eqRefl _)).eqTrans (tuple_action_at _ _ _))
  have gy := tupleMul_lt hf hg hy
  have u := Tuple.move_lt true hf.andE₁ (radical_tuple_lt U hf hb) hx
  refine (cell_congr e (.eqRefl x) (.eqRefl _)).eqTrans ?_
  refine (RationalPermutationMatrix.matrix_at _ _ hx gy).eqTrans ?_
  refine (cell_congr (.eqRefl _) (Tuple.permutation_at true _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact (identityMat_at _ _ _ u gy).eqTrans (radicalDelta_at _ _ _ _ _ _ _).eqSymm

theorem radicalTranslate_at (hf : Γ ⊢[PRAAx] field p d) (hb : Γ ⊢[PRAAx] le b d)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p d one)) (hx : Γ ⊢[PRAAx] lt x (Tuple.total p d one))
    (hy : Γ ⊢[PRAAx] lt y (Tuple.total p d one)) :
    Γ ⊢[PRAAx] rationalEq (cell (radicalTranslate p d b g) x y) (radicalIndicator p d b g x y) := by
  have perm := RationalPermutationSum.of_embeddings (Tuple.translation_embeds true hf.andE₁ hg)
    (Tuple.translation_embeds false hf.andE₁ hg)
  dsimp only [radicalTranslate]
  ipra_rw [tuple_action_at] using [subst_rationalEq,subst_cell,subst_matMul]
  refine rationalEq_trans (RationalPermutationMatrix.mul_right_at _ perm hx hy) (rationalEq_of_eq ?_)
  unfold radicalMatrixSum radicalIndicator
  refine (matSum_at _ _ _ _ _ _ hx (tupleMul_lt hf hg hy)).eqTrans ?_
  apply sum_ext
  unfold termwiseEq
  ipra_enter [_hu] with [hf,hb,hg,hx,hy] using [subst_field,Tuple.subst_total,Tuple.subst_args,
    subst_radicalData,subst_tupleMul,subst_radicalDeltaData,subst_pairT,subst_size]
  exact rationalEq_of_eq ((matSumCellBody_at _ _ _ _ _).eqTrans (radical_action_entry _ hf hb hg hx hy))

#print axioms radicalDelta_at
#print axioms radicalTranslate_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
