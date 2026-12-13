import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisCoefficients

/-! Literal prefix diagrams automatically align, and source validity supplies the missing height bound. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSite (prefixDiagram subst_prefixDiagram prefix_selection prefix_shape_at prefixActions
  subst_prefixActions siteValues subst_siteValues)
open MinorSubst (fitsSource subst_fitsSource)
open TerminalFillingProductAction (fillingValid subst_fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prefix_aligned (E m S V r : PTm n) :
    Γ ⊢[PRAAx] aligned (prefixDiagram E m S V r) E m S V r := by
  unfold aligned
  ipra_enter [hj] using [subst_prefixDiagram]
  ipra_scope j sh Δ shifting [E,m,S,V,r]
  have p := prefix_shape_at E' m' S' V' r' j hj
  exact .andI p.fstE (.andI p.sndE (prefix_selection E' m' S' V' r' j 0 hj))

theorem align_of_prefix (D E m S V r : PTm n)
    (e : Γ ⊢[PRAAx] D ≐ prefixDiagram E m S V r) :
    Γ ⊢[PRAAx] aligned D E m S V r := by
  ipra_eqSubsts (aligned (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Fm PTm 6)
    with [e.eqSymm,.eqRefl E,.eqRefl m,.eqRefl S,.eqRefl V,.eqRefl r]
    from prefix_aligned E m S V r

theorem fits_prefix (E m S V r : PTm n)
    (h : Γ ⊢[PRAAx] fillingValid (prefixDiagram E m S V r) r) :
    Γ ⊢[PRAAx] fitsSource m V r := by
  unfold fitsSource
  ipra_enter [hj] with [h] using [subst_prefixDiagram,subst_fillingValid]
  ipra_scope j sh Δ shifting [E,m,S,V,r]
  have p := prefix_shape_at E' m' S' V' r' j hj
  have e := (TerminalFillingProductAction.valid_at _ _ _ h hj).andE₂
  exact initial_bound _ _ _ (prefix_columns _) (TerminalFillingProductAction.selection_transport
    (prefix_selection E' m' S' V' r' j 3 hj).eqSymm p.sndE.eqSymm p.fstE.eqSymm e)

theorem fits_of_prefix (D E m S V r : PTm n)
    (e : Γ ⊢[PRAAx] D ≐ prefixDiagram E m S V r) (hd : Γ ⊢[PRAAx] fillingValid D r) :
    Γ ⊢[PRAAx] fitsSource m V r := by
  apply fits_prefix E m S V r
  ipra_eqSubsts (fillingValid (var 0) (var 1) : Fm PTm 2) with [e,.eqRefl r] from hd

#print axioms prefix_aligned
#print axioms align_of_prefix
#print axioms fits_prefix
#print axioms fits_of_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
