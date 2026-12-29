import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimeRadical
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleCosetSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleSpan
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorSeedAnnihilation

/-! # Radical cancellation on a translate span

Vanishing of all two-sided sums makes every entry of the action sum
times the table zero. Hence the action sum kills the orthogonal
projector onto the column span, with no rank or normalization test. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalMatrixAlgebra (matEq matEqRow matMul subst_matMul)
open RationalProjectedEnergy (subst_inInterval)
open RationalProjectedEnergy.Regular (tensorSeeds tensorTest subst_tensorTest annihilate_tensorSeeds)
open RationalSignedPairing (moved)
open RationalTranslatedRank (tupleTable subst_tupleTable tupleAction tuple_action_coset_sum part annihilate_part)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b y : PTm n} {f : PTm 2}

/-- The unnormalized sum of the one-place action over the width-b radical. -/
def radicalMatrixSum (p N b : PTm n) :=
  let m := Tuple.total p N one
  let x := pairT (radicalData p N b) (pairT m (Tuple.args p N one))
  matSum (moved radicalTupleAt tupleAction) (pw (pw p b) (monus N b)) x m

ipra_subst radicalMatrixSum [subst_matSum,subst_radicalData,Tuple.subst_total,Tuple.subst_args]

theorem vanishing_annihilates (hf : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] vanishingRadicals f p N y)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b N) :
    let m := Tuple.total p N one
    Γ ⊢[PRAAx] matEq (matMul (radicalMatrixSum p N b) (tupleTable f p N one y) m m m) (zeroMat m m) m m := by
  have ht := (radical_hom hf (le_of_lt hb)).andE₁
  have hp := hf.andE₁
  dsimp only [matEq,matEqRow]
  ipra_enter [hi,hj] with [hp,ht,h,hl,hb] using [subst_rationalEq,subst_cell,subst_matMul,
    subst_tupleTable,subst_radicalMatrixSum,subst_zeroMat,subst_inInterval,subst_vanishingRadicals,
    Tuple.subst_total,subst_radicalData]
  have inv := Tuple.move_lt true hp hi (Tuple.total_pos _ _ hp)
  have e := vanishingRadicals_at h hl hb inv hj
  exact rationalEq_trans (tuple_action_coset_sum f _ hp ht hi hj)
    (rationalEq_of_eq (e.eqTrans (zeroMat_at _ _ _ _ hi hj).eqSymm))

theorem vanishing_projector_zero (hf : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] vanishingRadicals f p N y)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b N) :
    let m := Tuple.total p N one
    Γ ⊢[PRAAx] matEq (matMul (radicalMatrixSum p N b) (part f p N one y) m m m) (zeroMat m m) m m :=
  annihilate_part (vanishing_annihilates hf h hl hb)

/-- Test a tuple matrix after undoing its row permutation. Each tensor
factor is tested by the sum over the same proper radical. -/
def radicalSeedTest (p N k b W : PTm n) :=
  let M := Tuple.total p N k
  let S := tensorTest p N k (radicalMatrixSum p N b)
  matEq (matMul S W M M M) (zeroMat M M) M M

ipra_subst radicalSeedTest [RationalMatrixAlgebra.subst_matEq,subst_matMul,subst_tensorTest,
  subst_radicalMatrixSum,subst_zeroMat,Tuple.subst_total]

theorem vanishing_tensor_seeds (A k : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] vanishingRadicals f p N y)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] radicalSeedTest p N k b (tensorSeeds p N k A (part f p N one y)) :=
  annihilate_tensorSeeds A k hf.andE₁ (vanishing_projector_zero hf h hl hb)

#print axioms vanishing_tensor_seeds
#print axioms vanishing_annihilates
#print axioms vanishing_projector_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
