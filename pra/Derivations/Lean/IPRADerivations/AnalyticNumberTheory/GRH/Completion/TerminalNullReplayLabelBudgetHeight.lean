import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLabelBudget

/-! The reversed exponent trace reads exactly the degree used by the diagram radix.
Thus the bound for one direction remains strict after summing every selected height. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalDiagramRadix (diagramDegree)
open private originalHeightBody from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalDiagramRadix
open TerminalFillingTraceLabelCounts (traceHeightSum full_trace_height_sum forwardHeightBody)
open TerminalFillingProductAction (height subst_height)
open TerminalFillingPolynomialMinor (exponentAt)
open MinorSite (count radix diagram prefixDiagram subst_prefixDiagram prefix_shape_at)
open MinorAxis (setup)
open MinorSource (records)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem trace_prefix_degree (E m S V r : PTm n) :
    Γ ⊢[PRAAx] traceHeightSum V r r ≐ diagramDegree (prefixDiagram E m S V r) r := by
  refine (full_trace_height_sum V r).eqTrans ?_
  unfold diagramDegree
  refine sum_congr_bounded forwardHeightBody originalHeightBody _ _ _ ?_
  ipra_enter [hj] using [subst_prefixDiagram]
  simp only [forwardHeightBody,originalHeightBody,inst2,subst_sndT,subst_height,subst_entry,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact (prefix_shape_at _ _ _ _ _ _ hj).sndE.eqSymm

theorem trace_degree (D E V G C m Q b s : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records D E V G C m Q b) D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] traceHeightSum (entry V s) (count D s) (count D s) ≐
      diagramDegree (diagram D s) (count D s) :=
  (trace_prefix_degree _ _ _ _ _).eqTrans (congrAp2 _ (.eqRefl _) (record_prefix D E V G C m Q b s shape hs).eqSymm)

variable (a : FamilyNetwork n)

theorem height_budget_lt (E V G C b s : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hs : Γ ⊢[PRAAx] lt s a.Q)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C a.m a.Q b) a.records a.Q) :
    Γ ⊢[PRAAx] lt (traceHeightSum (entry V s) (count a.records s) (count a.records s) *
      budget a s) a.degree := by
  have d := trace_degree _ _ _ _ _ _ _ _ _ shape hs
  exact multiple_lt a s _ hp hs (lt_congr d.eqSymm (.eqRefl _) (Order.lt_succ_of_le (le_succ_self _)))

theorem canonical_exponent_le (E V G C b s j r k : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C a.m a.Q b) a.records a.Q)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hj : Γ ⊢[PRAAx] lt j (count a.records s))
    (canonical : let f := a.family s
      Γ ⊢[PRAAx] f.diagram ≐ SourceCoefficientReductionCellDiagram.cellDiagram f.shape f.rank f.level)
    (limited : Γ ⊢[PRAAx] le (a.family s).rank a.m)
    (hr : Γ ⊢[PRAAx] lt r a.m) (hc : Γ ⊢[PRAAx] lt k a.m) (hk : Γ ⊢[PRAAx] lt k a.N) :
    Γ ⊢[PRAAx] le (siteWeight a.p a.J a.spacing s * exponentAt (entry (entry E s) s)
      (radix a.records s) r k) (budget a s) :=
  exponent_le a _ s r r k hr hk (canonical_label a E V G C b s j r k shape hs hj canonical limited hr hc)

#print axioms trace_prefix_degree
#print axioms trace_degree
#print axioms height_budget_lt
#print axioms canonical_exponent_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel
