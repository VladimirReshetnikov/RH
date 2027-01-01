import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalSpanRankBound
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Foundations.GeneratedModels.EnterTactic

/-! # A nonzero entry of a positive-rank Gaussian matrix

If every entry vanishes after recoding, every vector lies in the
kernel. Compare with an empty family of rows. In a generated model
the contrapositive supplies names for both indices. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRankWitness

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory mem_neg_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFreeColumnVector (fieldZeroRow subst_fieldZeroRow field_zero_row_dot)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowElimination (shape subst_nullRows)
open GaussianRationalSpanRankBound (rank_le_of_null_inclusion)
open GaussianTranslatedNonconstant (recode subst_recode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def zeroRows (X R m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶ fieldZeroRow (Syn.shift X) (Syn.shift m) (var 0))

ipra_subst zeroRows [subst_fieldZeroRow]

theorem rank_zero_of_rows {X R m : PTm n}
    (s : Γ ⊢[PRAAx] shape X R m)
    (rows : Γ ⊢[PRAAx] zeroRows X R m) :
    Γ ⊢[PRAAx] rank X R m ≐ zero := by
  refine le_antisymm (rank_le_of_null_inclusion _ zero _ zero _ s ?_) (zero_le _)
  ipra_enter [_null] with [rows] using [subst_nullRows,subst_zeroRows]
  exact .allI (.impI (field_zero_row_dot _ _ _ _ (rows.allOpen.wk.impE .hyp0)))

variable {M : PRAModel} {z : M.V} {X R m b c : PTm 1}

theorem nonzero_cell (gen : Generated M z) (s : shape X R m ∈ theory M z)
    (pos : le one (rank X R m) ∈ theory M z) :
    ∃ i j, lt i R ∈ theory M z ∧ lt j m ∈ theory M z ∧
      neg (recode (cell X i j) ≐ qzero) ∈ theory M z := by
  by_contra missing
  have rows : zeroRows X R m ∈ theory M z := by
    unfold zeroRows
    ipra_model_enter gen [i,hi] using [subst_fieldZeroRow]
    unfold fieldZeroRow
    ipra_model_enter gen [j,hj] using [Fm.subst_eq,subst_recode,subst_cell,subst_qzero]
    by_contra miss
    exact missing ⟨i,j,hi,hj,mem_neg_iff.mpr miss⟩
  change Fm.bot ∈ theory M z
  ipra_derive [s,pos,rows]
  exact lt_zero_absurd _ (le_congr (.eqRefl _) (rank_zero_of_rows s rows) pos)

theorem nonzero_block_cell (gen : Generated M z) (s : shape X (b*c) m ∈ theory M z)
    (pos : le one (rank X (b*c) m) ∈ theory M z) :
    ∃ h l j, lt h c ∈ theory M z ∧ lt l b ∈ theory M z ∧ lt j m ∈ theory M z ∧
      neg (recode (cell X (b*h+l) j) ≐ qzero) ∈ theory M z := by
  obtain ⟨i,j,hi,hj,nz⟩ := nonzero_cell gen s pos
  have hb := ipra_fact [hi] => OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_succ _) hi)
  have hh := ipra_fact [hb,hi] => Division.quo_lt_of_lt_mul (Common.pos_of_one_le hb) hi
  have hl := ipra_fact [hb] => (div_mod_at (x := i) (Common.pos_of_one_le hb)).andE₂
  refine ⟨quo i b,rem i b,j,hh,hl,hj,?_⟩
  ipra_derive [hb,nz]
  ipra_rw [← (div_mod_at (x := i) (Common.pos_of_one_le hb)).andE₁] using [subst_recode,subst_cell]
  exact nz

#print axioms subst_zeroRows
#print axioms rank_zero_of_rows
#print axioms nonzero_cell
#print axioms nonzero_block_cell

end LeanProofs.IPRA.Analysis.GaussianRankWitness
