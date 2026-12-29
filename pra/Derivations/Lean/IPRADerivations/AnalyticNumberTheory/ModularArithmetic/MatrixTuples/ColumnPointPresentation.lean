import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResiduePointSum

/-! # Pointwise trace identities for a single row

The witness is a length and a parameter for a list of local pieces.
At column j the required scalar identity tests the inverse of j.
The list may be empty and no ranks or denominators are prescribed. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalFiniteSum (subst_sum)
open RationalInnerInverse (inRows subst_inRows singleRowSum)
open RationalMatrixAverages (subst_weightedEntryData)
open PackedRectangle (subst_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V H : PTm 2} {p m N x D : PTm n}

def pointMatch (F V H : PTm 2) (p m N x D : PTm n) :=
  Fm.all (lt (var 0) (Tuple.total (Syn.shift p) (Syn.shift m) one) ⟶
    rationalEq (cell (Syn.shift D) zero (var 0))
      (pointSum F V H (Syn.shift p) (Syn.shift m) (tupleDual (Syn.shift p) (Syn.shift m) (var 0))
        (Syn.shift N) (Syn.shift x)))

def pointPresentation (F V H : PTm 2) (p m D : PTm n) :=
  Fm.ex (residueRow F V H (Syn.shift p) (Syn.shift m) (fstT (var 0)) (sndT (var 0)) (Syn.shift D))

ipra_subst pointMatch [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_cell,subst_pointSum,
  subst_tupleDual,Tuple.subst_total]
ipra_subst pointPresentation [Syn.shift_subst,Syn.subst_shift,subst_residueRow,subst_fstT,subst_sndT]

theorem residueRow_of_match (hf : Γ ⊢[PRAAx] field p m) (v : Γ ⊢[PRAAx] residueList F V H p m N x)
    (h : Γ ⊢[PRAAx] pointMatch F V H p m N x D) :
    Γ ⊢[PRAAx] residueRow F V H p m N x D := by
  refine .andI v ?_
  unfold singleRowSum
  ipra_enter [hj] with [hf] using [subst_field,Tuple.subst_total,subst_rationalEq,subst_cell,subst_sum,
    subst_weightedEntryData,subst_pairT,subst_frameTuple,subst_unit]
  exact rationalEq_trans (h.allOpen.wk.impE hj)
    (rationalEq_of_eq (residueRow_sum F V H _ _ hf hj).eqSymm)

theorem pointPresentation_intro (hf : Γ ⊢[PRAAx] field p m)
    (v : Γ ⊢[PRAAx] residueList F V H p m N x) (h : Γ ⊢[PRAAx] pointMatch F V H p m N x D) :
    Γ ⊢[PRAAx] pointPresentation F V H p m D := by
  unfold pointPresentation
  ipra_witness (pairT N x) using [subst_residueRow,subst_fstT,subst_sndT]
  ipra_rw [fst_pair N x,snd_pair N x] using [subst_residueRow]
  exact residueRow_of_match hf v h

theorem pointPresentation_rows (hf : Γ ⊢[PRAAx] field p m)
    (h : Γ ⊢[PRAAx] pointPresentation F V H p m D) :
    let M := Tuple.total p m one
    Γ ⊢[PRAAx] inRows (radicalGram p m) D M M one := by
  dsimp only
  unfold pointPresentation at h
  ipra_rcases h as ⟨w⟩ with [hf] using [subst_field,subst_inRows,subst_radicalGram,Tuple.subst_total]
  exact residueRow_rows hf w

#print axioms residueRow_of_match
#print axioms pointPresentation_intro
#print axioms pointPresentation_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
