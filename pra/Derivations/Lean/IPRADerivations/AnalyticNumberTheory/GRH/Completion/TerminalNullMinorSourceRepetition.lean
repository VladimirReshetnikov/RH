import IPRADerivations.Analysis.LinearAlgebra.Fillings.SelectedFillingRepetition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitActionFields

/-! # A repeated row at one site kills every sampled source word

The word picks the second set of indices. The first set always comes
from the same column of the target filling, even for a padded word. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (evaluate qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)

open TerminalFillingPolynomialRows (rowPolynomial)
open SelectedFillingRepetition (filling_zero_of_repeat)
open MinorSite (count)
open MinorAxis (vField)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace MinorSubst

theorem word_zero_of_repeat (N m S V r w b z c i j : PTm n)
    (hc : Γ ⊢[PRAAx] lt c r) (ij : Γ ⊢[PRAAx] lt i j)
    (hj : Γ ⊢[PRAAx] lt j (sndT (entry V c)))
    (dup : Γ ⊢[PRAAx] entry (fstT (entry V c)) i ≐ entry (fstT (entry V c)) j) :
    Γ ⊢[PRAAx] TerminalFillingPolynomialProduct.fillingValue (wordFilling false N m S V r w) b r z ≐ qzero :=
  filling_zero_of_repeat b z (E := grid N m (entry S c)) (R := selectedRows m V r w c)
    hc (word_column false N m S V r w c hc) ij hj dup

end MinorSubst

namespace MinorSource

theorem block_zero_of_repeat {T D s V c i j : PTm n} (B w b z : PTm n)
    (field : Γ ⊢[PRAAx] vField (entry T s) ≐ V)
    (hc : Γ ⊢[PRAAx] lt c (count D s)) (ij : Γ ⊢[PRAAx] lt i j)
    (hj : Γ ⊢[PRAAx] lt j (sndT (entry V c)))
    (dup : Γ ⊢[PRAAx] entry (fstT (entry V c)) i ≐ entry (fstT (entry V c)) j) :
    Γ ⊢[PRAAx] atBlock T D B w b z s ≐ qzero := by
  dsimp only [atBlock,block]
  ipra_rw [field] using [TerminalFillingPolynomialProduct.subst_fillingValue,MinorSubst.subst_wordFilling]
  exact MinorSubst.word_zero_of_repeat _ _ _ _ _ _ _ _ _ _ _ hc ij hj dup

private theorem zero_tail {T D B w b z s : PTm n} (t : PTm n)
    (h : Γ ⊢[PRAAx] atBlock T D B w b z s ≐ qzero) :
    Γ ⊢[PRAAx] atRow T D B w b z (succ s+t) ≐ qzero := by
  ipra_induct_upto t using [subst_atRow,subst_qzero]
  · ipra_rw [add_zero] using [subst_atRow]
    exact (at_succ _ _ _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) h).eqTrans (qmul_zero_right _))
  · ipra_step [ih,_hk] using [subst_atRow,subst_qzero]
    ipra_rw [add_succ] using [subst_atRow]
    exact (at_succ _ _ _ _ _ _ _).eqTrans ((qmul_congr ih (.eqRefl _)).eqTrans (qmul_zero_left _))

private theorem zero_prefix {T D B w b z s Q : PTm n}
    (hs : Γ ⊢[PRAAx] lt s Q) (h : Γ ⊢[PRAAx] atBlock T D B w b z s ≐ qzero) :
    Γ ⊢[PRAAx] atRow T D B w b z Q ≐ qzero := by
  ipra_rw [eq_add_of_le hs] using [subst_atRow]
  exact zero_tail _ h

theorem zero_row_of_zero_block {T D Q w b z s : PTm n}
    (hw : Γ ⊢[PRAAx] lt w (words D Q)) (hs : Γ ⊢[PRAAx] lt s Q)
    (h : Γ ⊢[PRAAx] atBlock T D (retainedBase D Q) w b z s ≐ qzero) :
    Γ ⊢[PRAAx] evaluate (rowPolynomial (family T D Q) b (width D Q) w) z ≐ qzero := by
  refine (row_value _ _ _ _ _ _ hw).eqTrans ?_
  exact zero_prefix hs h

theorem row_zero_of_repeat (D E V G C m Q N w b z s c i j : PTm n)
    (hw : Γ ⊢[PRAAx] lt w (words D Q)) (hs : Γ ⊢[PRAAx] lt s Q)
    (hc : Γ ⊢[PRAAx] lt c (count D s)) (ij : Γ ⊢[PRAAx] lt i j)
    (hj : Γ ⊢[PRAAx] lt j (sndT (entry (entry V s) c)))
    (dup : Γ ⊢[PRAAx] entry (fstT (entry (entry V s) c)) i ≐ entry (fstT (entry (entry V s) c)) j) :
    Γ ⊢[PRAAx] evaluate (rowPolynomial (family (records D E V G C m Q N) D Q) b (width D Q) w) z
      ≐ qzero := by
  have read := (SiteRead.record_fields D E V G C m Q N s hs).andE₂.andE₂
  exact zero_row_of_zero_block hw hs (block_zero_of_repeat _ _ _ _ read hc ij hj dup)

#print axioms MinorSubst.word_zero_of_repeat
#print axioms block_zero_of_repeat
#print axioms zero_row_of_zero_block
#print axioms row_zero_of_repeat

end MinorSource
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
