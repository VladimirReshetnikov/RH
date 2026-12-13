import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalContextBounded
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisCoisometry

/-! Use pointwise facts in a single maximal extension for the
coordinate projection. The rows and pairs of rows may be treated
separately, even when their number exceeds every numeral. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalContext

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightInverseRank (identityCells identityRow subst_identityRow)
open GaussianRationalRowElimination (shape)
open GaussianTranslatedNonconstant (recode subst_recode)
open SpreadMatrixCompression (rowGram)
open SpreadInducedAction (coisometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {T : Set (Fm PTm n)} (max : Maximal Consistent T)
include max

theorem shape_of_rows (Q v R : PTm n) (rows : (length Q ≐ v) ∈ T)
    (cols : ∀ i : PTm n, lt i v ∈ T → (length (entry Q i) ≐ R) ∈ T) :
    shape Q v R ∈ T := by
  refine and_mem max rows ?_
  let A : BFm (n+1) := .eq (length (entry (Syn.shift Q) (var 0))) (Syn.shift R)
  refine all_of_instances A v max ?_
  intro i hi
  simpa only [A,formula,Fm.subst_eq,subst_length,subst_entry,Syn.subst_var,
    Syn.inst_zero,Syn.subst_inst_shift] using cols i hi

theorem identity_of_entries (Y v : PTm n)
    (h : ∀ i j : PTm n, lt i v ∈ T → lt j v ∈ T → (recode (cell Y i j) ≐ delta i j) ∈ T) :
    identityCells Y v ∈ T := by
  let A : BFm (n+1) := .all (Syn.shift v)
    (.eq (recode (cell (Syn.shift (Syn.shift Y)) (Syn.shift (var 0)) (var 0)))
      (delta (Syn.shift (var 0)) (var 0)))
  refine all_of_instances A v max ?_
  intro i hi
  change (identityRow (Syn.shift Y) (Syn.shift v) (var 0)).subst (Syn.inst i) ∈ T
  rw [subst_identityRow,Syn.subst_inst_shift,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  let B : BFm (n+1) := .eq (recode (cell (Syn.shift Y) (Syn.shift i) (var 0))) (delta (Syn.shift i) (var 0))
  refine all_of_instances B v max ?_
  intro j hj
  simpa only [B,formula,Fm.subst_eq,subst_recode,subst_cell,subst_delta,Syn.subst_var,
    Syn.inst_zero,Syn.subst_inst_shift] using h i j hi hj

theorem rank_of_rows (Q v R : PTm n) (rows : (length Q ≐ v) ∈ T)
    (cols : ∀ i : PTm n, lt i v ∈ T → (length (entry Q i) ≐ R) ∈ T)
    (orth : ∀ i j : PTm n, lt i v ∈ T → lt j v ∈ T →
      (recode (cell (rowGram Q v R) i j) ≐ delta i j) ∈ T) :
    (rank Q v R ≐ v) ∈ T := by
  have sq := shape_of_rows max Q v R rows cols
  have iso : coisometry Q v R ∈ T := identity_of_entries max _ _ orth
  exact close max (Γ := [shape Q v R, coisometry Q v R]) (by simp [Uses,sq,iso])
    (SpreadColumnBasis.rank_of_coisometry Q v R Prf.hyp0 Prf.hyp1)

#print axioms shape_of_rows
#print axioms identity_of_entries
#print axioms rank_of_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalContext
