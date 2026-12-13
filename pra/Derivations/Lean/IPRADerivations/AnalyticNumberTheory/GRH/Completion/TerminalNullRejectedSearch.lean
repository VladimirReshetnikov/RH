import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyProjected

/-! A search for the first offending retained digit decides membership
of a word in the rectangular list of retained fillings. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def retainedGap (D X w s : PTm n) :=
  monus (retainedSize X s) (digit D w s)
ipra_subst retainedGap [subst_retainedSize,subst_digit]

def retainedGapBody : PTm 2 :=
  retainedGap (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def firstRejected (Q D X w : PTm n) :=
  Search.mu retainedGapBody Q (pairT D (pairT X w))
ipra_subst firstRejected [Search.mu]

theorem retained_gap_body (D X w s : PTm n) :
    Γ ⊢[PRAAx] inst2 retainedGapBody s (pairT D (pairT X w)) ≐ retainedGap D X w s := by
  ipra_eval [retainedGapBody,subst_retainedGap]

theorem first_rejected_end (Q D X w : PTm n) (fit : Γ ⊢[PRAAx] retainedFits Q D X w) :
    Γ ⊢[PRAAx] firstRejected Q D X w ≐ Q := by
  have spec := Search.search_spec (Γ := Γ) (f := retainedGapBody) Q zero (pairT D (pairT X w))
  ipra_cases (lt_or_eq_of_le spec.andE₁) as [hi,eq] with [spec,fit]
  · have hit := spec.andE₂.andE₁.impE hi
    have bad := (retained_gap_body D X w _).eqSymm.eqTrans hit
    exact le_lt_absurd _ bad (retained_digit Q D X w _ fit hi)
  · exact eq

theorem retained_of_end (Q D X w : PTm n) (h : Γ ⊢[PRAAx] firstRejected Q D X w ≐ Q) :
    Γ ⊢[PRAAx] retainedFits Q D X w := by
  unfold retainedFits
  ipra_enter [hs] with [h] using [subst_firstRejected,subst_digit,subst_retainedSize]
  ipra_cases (lt_or_le (digit (Syn.shift D) (Syn.shift w) (var 0))
    (retainedSize (Syn.shift X) (var 0))) as [ok,bad] with [hs,h]
  · exact ok
  · have hit := (retained_gap_body _ _ _ _).eqTrans bad
    exact le_lt_absurd _ (le_congr (.eqRefl _) h.eqSymm (le_refl _))
      (Search.search_found (f := retainedGapBody) hit hs).andE₁

theorem first_rejected_ne (Q D X w : PTm n) (h : Γ ⊢[PRAAx] neg (retainedFits Q D X w)) :
    Γ ⊢[PRAAx] neg (firstRejected Q D X w ≐ Q) :=
  .impI (h.wk.impE (retained_of_end _ _ _ _ Prf.hyp0))

#print axioms retained_gap_body
#print axioms first_rejected_end
#print axioms retained_of_end
#print axioms first_rejected_ne

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
