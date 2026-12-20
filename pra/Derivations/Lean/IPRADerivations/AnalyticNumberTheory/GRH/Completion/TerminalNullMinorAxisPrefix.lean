import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisCoefficients

/-! Literal prefix diagrams automatically align, and source validity supplies the missing height bound. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open MinorSite (prefixDiagram subst_prefixDiagram prefix_selection prefix_shape_at)
open MinorSubst (fitsSource)
open TerminalFillingProductAction (fillingValid)
open TerminalFillingMarkedPairedRows (initialColumns)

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
  ipra_rw [e] using [subst_aligned]
  exact prefix_aligned E m S V r

/-- A literal prefix also has the initial columns required by the general diagram lemmas. -/
theorem matches_of_prefix (D E m S V r : PTm n)
    (e : Γ ⊢[PRAAx] D ≐ prefixDiagram E m S V r) :
    Γ ⊢[PRAAx] matchesDiagram D E m S V r := by
  ipra_rw [e] using [subst_matchesDiagram]
  unfold matchesDiagram
  ipra_enter [hj] using [subst_prefixDiagram]
  ipra_scope j sh Δ shifting [E,m,S,V,r]
  have p := prefix_shape_at E' m' S' V' r' j hj
  refine .andI p.fstE (.andI p.sndE (.andI (prefix_selection E' m' S' V' r' j 0 hj) ?_))
  let c := entry (prefixDiagram E' m' S' V' r') j
  change Δ ⊢[PRAAx] initialColumns (GaussianRationalMatrixFiniteSums.scalarFields (fstT c) 3)
    (sndT (sndT c))
  unfold c
  ipra_eqSubsts (initialColumns (var 0) (var 1) : Fm PTm 2)
    with [(prefix_selection E' m' S' V' r' j 3 hj).eqSymm,p.sndE.eqSymm]
    from prefix_columns (sndT (entry V' j))

theorem fits_prefix (E m S V r : PTm n)
    (h : Γ ⊢[PRAAx] fillingValid (prefixDiagram E m S V r) r) :
    Γ ⊢[PRAAx] fitsSource m V r :=
  fits _ _ _ _ _ _ (matches_of_prefix _ E m S V r (.eqRefl _)) h

theorem fits_of_prefix (D E m S V r : PTm n)
    (e : Γ ⊢[PRAAx] D ≐ prefixDiagram E m S V r) (hd : Γ ⊢[PRAAx] fillingValid D r) :
    Γ ⊢[PRAAx] fitsSource m V r :=
  fits _ _ _ _ _ _ (matches_of_prefix _ _ _ _ _ _ e) hd

#print axioms prefix_aligned
#print axioms align_of_prefix
#print axioms matches_of_prefix
#print axioms fits_prefix
#print axioms fits_of_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
