import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedCommonDenominator

/-! # Sums of sampled matrix rows

Build a selector by taking rows of the identity. Row indices may
repeat. The row sum is itself a matrix, so it can act before or
after a change of columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.Analysis.RationalRowSampling

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalRowSpan (columnData subst_columnData)
open RationalArgmin (rationalEq)
open RationalArithmetic (represents subst_represents)
open RationalMatrixAlgebra
open RationalGaussianEmbedding (scalarOne subst_scalarOne scalarZero)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_recode multiply_one_left)
open RationalAlgebra (multiply_congr)
open RationalRowSpanGaussianEmbedding (combinationAt combination_congr column_body_at columnBody)
open RationalIntegerNormalization (normalize normalize_integer)
open RationalSignedCommonDenominator (sum_normalize)
open private represents_of_rationalEq from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def row (g : PTm 2) : PTm 2 :=
  entry (identityMat (fstT (var 1))) (inst2 g (var 0) (sndT (var 1)))

def selector (g : PTm 2) (m l x : PTm n) := sequence (row g) l (pairT m x)
def ones (l : PTm n) := table scalarOne one l zero
def total (g : PTm 2) (m l x : PTm n) := matMul (ones l) (selector g m l x) one l m

ipra_subst selector
ipra_subst ones
ipra_subst total

theorem sample_at (g : PTm 2) (A m k l x i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] lt j k)
    (bound : Γ ⊢[PRAAx] lt (inst2 g i x) m) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (selector g m l x) A l m k) i j)
      (cell A (inst2 g i x) j) := by
  have atRow : Γ ⊢[PRAAx] entry (selector g m l x) i ≐ entry (identityMat m) (inst2 g i x) := by
    refine (sequence_decode _ hi).eqTrans ?_
    ipra_eval [row,subst_entry,subst_identityMat,subst_inst2]
    exact Foundations.SequenceComposition.entry_congr (.eqRefl _) (congrInst2 g (.eqRefl _) (snd_pair m x))
  have e := (matMul_cell (selector g m l x) A l m k i j hi hj).eqTrans
    ((combination_congr (.eqRefl _) (.eqRefl _) atRow (.eqRefl _)).eqTrans
      (matMul_cell _ A m m k _ j bound hj).eqSymm)
  exact rationalEq_trans (rationalEq_of_eq e) (matEq_at (matMul_id_left A m k) bound hj)

theorem unit_term (A l i j u : PTm n) (hi : Γ ⊢[PRAAx] lt i one)
    (hu : Γ ⊢[PRAAx] lt u l) :
    Γ ⊢[PRAAx] rationalEq (inst2 columnBody u (columnData A (entry (ones l) i) j)) (cell A u j) := by
  have v : Γ ⊢[PRAAx] cell (ones l) i u ≐ scalarOne := by
    refine (table_lookup scalarOne one l zero i u hi hu).eqTrans ?_
    rw [subst_scalarOne]
    exact .eqRefl _
  exact rationalEq_trans (rationalEq_of_eq ((column_body_at _ _ _ _).eqTrans
    ((multiply_congr v (.eqRefl _)).eqTrans (multiply_one_left _)))) (rationalEq_recode _)

theorem total_at (g : PTm 2) (b : ZB) (A m k l x y i j D : PTm n)
    (hi : Γ ⊢[PRAAx] lt i one) (hj : Γ ⊢[PRAAx] lt j k) (hd : Γ ⊢[PRAAx] le one D)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift l) ⟶
      represents (cell (Syn.shift (matMul (selector g m l x) A l m k)) (var 0) (Syn.shift j))
        (b.val (var 0) (Syn.shift y)) (Syn.shift D))) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (total g m l x) A one m k) i j) (normalize (b.sum l y) D) := by
  let B := matMul (selector g m l x) A l m k
  refine rationalEq_trans (matEq_at (matMul_assoc _ _ _ _ _ _ _) hi hj) (rationalEq_of_eq
    ((matMul_cell (ones l) B one l k i j hi hj).eqTrans ?_))
  apply sum_normalize columnBody b l _ y D hd
  ipra_enter [hu] with [hi] using [subst_columnData,subst_entry,subst_ones,subst_represents]
  exact represents_of_rationalEq (unit_term _ _ _ _ _ hi hu) (rows.allOpen.wk.impE hu)

#print axioms total_at
#print axioms sample_at

end LeanProofs.IPRA.Analysis.RationalRowSampling
