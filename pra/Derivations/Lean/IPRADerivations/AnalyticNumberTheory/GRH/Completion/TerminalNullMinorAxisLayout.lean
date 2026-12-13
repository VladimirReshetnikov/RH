import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteMatch

/-! A rectangular layout only fixes the dimensions, heights, labels and the entries of the right selector.
The original left selectors are unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarFields subst_scalarFields)
open TerminalFillingProductAction (dimension height subst_dimension subst_height fillingValid
  subst_fillingValid valid_at selection_transport sameColumnShape subst_sameColumnShape)
open TerminalFillingMinorAction (selectionIn selection_in_at)
open TerminalFillingMarkedPairedRows (initialColumns subst_initialColumns)
open TerminalFillingDiagramRows (same_shape_at)
open MinorSubst (fitsSource subst_fitsSource shape_at subst_shape)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def columnMatches (D E m S V j : PTm n) :=
  let c := entry D j
  dimension c ≐ m ⋏ height c ≐ sndT (entry V j) ⋏
    scalarFields (fstT c) 0 ≐ entry E (entry S j) ⋏ initialColumns (scalarFields (fstT c) 3) (height c)
ipra_subst columnMatches

def matchesDiagram (D E m S V r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ columnMatches (Syn.shift D) (Syn.shift E) (Syn.shift m)
    (Syn.shift S) (Syn.shift V) (var 0))
ipra_subst matchesDiagram [Syn.subst_shift,Syn.shift_subst]

theorem match_at (D E m S V r j : PTm n) (h : Γ ⊢[PRAAx] matchesDiagram D E m S V r)
    (hj : Γ ⊢[PRAAx] lt j r) : Γ ⊢[PRAAx] columnMatches D E m S V j := by
  ipra_elim h at j with [hj] using [matchesDiagram,subst_columnMatches]

theorem shape_match (D E m S V r : PTm n) (h : Γ ⊢[PRAAx] matchesDiagram D E m S V r) :
    Γ ⊢[PRAAx] sameColumnShape (MinorSubst.shape m V r) D r := by
  unfold sameColumnShape
  ipra_enter [hj] with [h] using [subst_matchesDiagram,subst_shape]
  ipra_scope j sh Δ shifting [m,V,r]
  have e := shape_at zero zero m' zero V' r' j hj
  have c := match_at _ _ _ _ _ _ j h hj
  exact .andI (e.fstE.eqTrans c.andE₁.eqSymm) (e.sndE.eqTrans c.andE₂.andE₁.eqSymm)

theorem initial_at (P h k : PTm n) (p : Γ ⊢[PRAAx] initialColumns P h)
    (hk : Γ ⊢[PRAAx] lt k h) : Γ ⊢[PRAAx] entry P k ≐ k := by
  ipra_elim p at k with [hk] using [initialColumns,subst_entry]

theorem initial_bound (P h m : PTm n) (p : Γ ⊢[PRAAx] initialColumns P h)
    (valid : Γ ⊢[PRAAx] selectionIn P h m) : Γ ⊢[PRAAx] le h m := by
  ipra_cases (lt_or_le m h) as [hm,ok] with [p,valid]
  · exact .botE _ (lt_irrefl m _ (lt_congr (initial_at P h m p hm) (.eqRefl _) (selection_in_at valid hm)))
  · exact ok

theorem fits (D E m S V r : PTm n) (h : Γ ⊢[PRAAx] matchesDiagram D E m S V r)
    (valid : Γ ⊢[PRAAx] fillingValid D r) : Γ ⊢[PRAAx] fitsSource m V r := by
  unfold fitsSource
  ipra_enter [hj] with [h,valid] using [subst_matchesDiagram,subst_fillingValid]
  have c := match_at _ _ _ _ _ _ _ h hj
  exact le_congr c.andE₂.andE₁ c.andE₁ (initial_bound _ _ _ c.andE₂.andE₂.andE₂
    (TerminalFillingProductAction.valid_at _ _ _ valid hj).andE₂)

#print axioms match_at
#print axioms shape_match
#print axioms initial_at
#print axioms initial_bound
#print axioms fits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
