import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryEntry

/-! Encode the residues of an active square as a single ternary word.
Equal words furnish an integral quotient of the matrix difference. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open SpreadCodedKroneckerDeterminant (isIntCell isIntCell_congr integerCells integerRow integerCells_at
  subst_integerCells subst_integerRow subst_isIntCell isIntCell_signed eq_signed_of_isIntCell)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr subst_signed)
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)

variable {A B D N X Y U V i j a b : PTm n}
local notation "triple" => signed (num 3) zero
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (code code_lt ev_curry_of_lt pair_fst pair_snd pair_lt)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

def body : PTm 2 :=
  let N := fstT (var 1)
  trit (cell (sndT (var 1)) (quo (var 0) N) (rem (var 0) N))

def word (N A : PTm n) := code body (N*N) (num 3) (pairT N A)
def size (N : PTm n) := pw (num 3) (N*N)

ipra_subst word [Foundations.FiniteSetExponential.code,subst_ap2]
ipra_subst size

theorem word_lt (N A : PTm n) : Γ ⊢[PRAAx] lt (word N A) (size N) :=
  code_lt body (Common.pos_of_one_le (Common.one_le_succ two)) _ _

theorem word_at (A : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] digit (num 3) (word N A) (i*N+j) ≐ trit (cell A i j) := by
  have hn := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)
  have e : Γ ⊢[PRAAx] inst2 body (i*N+j) (pairT N A) ≐ trit (cell A i j) := by
    have l : Γ ⊢[PRAAx] quo (i*N+j) N ≐ i := pair_fst hn hj
    have r : Γ ⊢[PRAAx] rem (i*N+j) N ≐ j := pair_snd hn hj
    ipra_eval [body,subst_trit,subst_cell,quo,rem]
    ipra_rw [l,r] using [subst_trit,subst_cell]
  exact (ev_curry_of_lt body (Common.pos_of_one_le (Common.one_le_succ two)) (pair_lt hi hj)
    (lt_congr e.eqSymm (.eqRefl _) (trit_lt _))).eqTrans e

def diffBody : PTm 3 :=
  delta (cell (fstT (var 2)) (var 0) (var 1)) (cell (sndT (var 2)) (var 0) (var 1))

def difference (A B N : PTm n) := table diffBody N N (pairT A B)

ipra_subst difference [subst_table]

theorem diff_at (A B : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (difference A B N) i j ≐ delta (cell A i j) (cell B i j) := by
  refine (table_lookup diffBody _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [diffBody,subst_delta,subst_cell]

theorem diff_integer (A B N : PTm n) : Γ ⊢[PRAAx] integerCells (difference A B N) N := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] using [subst_cell,subst_difference,subst_isIntCell]
  exact isIntCell_congr (diff_at _ _ hi hj).eqSymm (isIntCell_signed _ _)

private theorem same_trit (h : Γ ⊢[PRAAx] word N A ≐ word N B)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] trit (cell A i j) ≐ trit (cell B i j) := by
  refine (word_at A hi hj).eqSymm.eqTrans (Prf.eqTrans ?_ (word_at B hi hj))
  ipra_rw [h] using [subst_digit]

theorem divisible (ha : Γ ⊢[PRAAx] integerCells A N) (hb : Γ ⊢[PRAAx] integerCells B N)
    (h : Γ ⊢[PRAAx] word N A ≐ word N B) :
    Γ ⊢[PRAAx] same (matSub A B N N) (matScale triple (difference A B N) N N) N N := by
  unfold same row
  ipra_enter [hi,hj] with [ha,hb,h] using [subst_integerCells,subst_word,subst_difference,subst_cell,
    subst_matSub,subst_matScale,subst_signed]
  have e := same_trit h hi hj
  exact (matSub_at _ _ _ _ _ _ hi hj).eqTrans
    ((delta_exact (integerCells_at ha hi hj) (integerCells_at hb hi hj) e).eqTrans
      ((qmul_congr (.eqRefl _) (diff_at _ _ hi hj).eqSymm).eqTrans (matScale_at _ _ _ _ _ _ hi hj).eqSymm))

#print axioms word_lt
#print axioms word_at
#print axioms diff_integer
#print axioms divisible

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
