import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceRepeatCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivot
import IPRADerivations.Foundations.RuntimePermutationNoRep

/-! # A nonzero coefficient forces distinct row labels in every column

A single witness works for every site and column of the target filling.
Distinctness is derived internally, without choosing a basis of tableaux. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero subst_qzero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (distinct distinctFrom distinct_no_rep)
open LeanProofs.IPRA.Pigeonhole (noRep)
open TerminalJetDivisibility (coefficient subst_coefficient)
open MinorSite (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def live (D E V G C m Q N w d e : PTm n) : Fm PTm n :=
  lt w (words D Q) ⋏
    neg (coefficient (entry (family (records D E V G C m Q N) D Q) w) (width D Q) d e ≐ qzero)
ipra_subst live [neg,subst_words,subst_coefficient,subst_entry,subst_family,subst_records,
  subst_width,subst_qzero]

theorem distinct_of_live {D E V G C m Q N w d e s c : PTm n}
    (h : Γ ⊢[PRAAx] live D E V G C m Q N w d e) (hs : Γ ⊢[PRAAx] lt s Q)
    (hc : Γ ⊢[PRAAx] lt c (count D s)) :
    let v := entry (entry V s) c
    Γ ⊢[PRAAx] distinct (fstT v) (sndT v) := by
  dsimp only
  unfold distinct distinctFrom neg
  ipra_enter [hj,ij,dup] with [h,hs,hc] using [subst_live,subst_entry,subst_count]
  exact h.andE₂.impE (coefficient_zero_of_repeat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    h.andE₁ hs hc ij hj dup.eqSymm)

theorem no_rep_of_live {D E V G C m Q N w d e s c : PTm n}
    (h : Γ ⊢[PRAAx] live D E V G C m Q N w d e) (hs : Γ ⊢[PRAAx] lt s Q)
    (hc : Γ ⊢[PRAAx] lt c (count D s)) :
    let v := entry (entry V s) c
    Γ ⊢[PRAAx] noRep weightBody (sndT v) (fstT v) :=
  distinct_no_rep (distinct_of_live h hs hc)

#print axioms distinct_of_live
#print axioms no_rep_of_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
