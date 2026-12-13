import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortExpansion

/-! Bound the increasing polynomial table itself. This is the
table after the exact reference expansion, so the size of the
change of basis never enters the coefficient estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SourceCoefficientReductionPivotMember (heightTotal)
open TerminalDiagramRadix (marked_column_height marked_degree_eq)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingDiagramRows (increasingFillings)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalReferenceGram (fits_of_entry)
open TerminalSourceFamilyTable (familyAt tableSize columns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem increasing_small (D d q i : PTm n) (h : Γ ⊢[PRAAx] heights D d q)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] small (entry (increasingPolynomials D d) i) d q := by
  ipra_enter [hj] with [h,hi] using [subst_increasingPolynomials,subst_retainedFillingCount]
  ipra_scope j sh Δ shifting [D,d,i]
  refine le_congr (marked_column_height D' (increasingFillings D' d') d' _ i' j hi hj).eqSymm (.eqRefl _) ?_
  have bound : Δ ⊢[PRAAx] le (TerminalFillingProductAction.height
      (entry (Syn.subst (fun i => var i.succ) D) (var 0))) (Syn.subst (fun i => var i.succ) q) := by
    ipra_elim h at (var 0) with [hj] using [heights]
  exact bound

theorem increasing_bound (S q c i j : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c))) :
    let D := cellDiagram S q c
    let d := columns S
    (Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) → (Γ ⊢[PRAAx] lt j (width D d)) →
    (Γ ⊢[PRAAx] bounded (cell (increasing D d) i j) (pw q (heightTotal S c)) one) := by
  intro D d hi hj
  have h := fits_of_entry S q c zero hc ht
  have sm := increasing_small D d q i (fitting S q c h) hi
  have size := (marked_degree_eq D (increasingFillings D d) d _ i hi).eqTrans (degree S q c hc h)
  exact bounded_radius_mono_one
    (le_congr (.eqRefl _) (congrPw (.eqRefl q) size) (power _ _ _ sm))
    (table_bound (increasingPolynomials D d) (TerminalDiagramRadix.diagramRadix D d) d _ (horizon D d) i j hi (Order.le_of_lt_succ hj))

#print axioms increasing_small
#print axioms increasing_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
