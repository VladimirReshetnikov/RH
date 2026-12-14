import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTest
import IPRADerivations.Foundations.FilteredEnumerationCode

/-! Count and select precisely the valid indices in their original order. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel sel_spec rank_lt_size sel_rank)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (subst_sel selected_increasing)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inputs (p r d U M : PTm n) := pairT (pairT p r) (pairT d (pairT U M))
ipra_subst inputs

def keep (p r d U M i : PTm n) :=
  test p r d U M (blocks r d U i) (labels r d U i) (powers r d U i) (letter d U i)
ipra_subst keep [subst_test,subst_blocks,subst_labels,subst_powers,subst_letter]

def keepBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  keep (fstT a) (sndT a) (fstT b) (fstT (sndT b)) (sndT (sndT b)) (var 0)

theorem body_at (p r d U M i : PTm n) :
    Γ ⊢[PRAAx] inst2 keepBody i (inputs p r d U M) ≐ keep p r d U M i := by
  ipra_eval [keepBody,inputs,subst_keep]

def position (p r d U M i : PTm n) := rank keepBody i (inputs p r d U M)
ipra_subst position [rank,subst_inputs]

def size (p r d U M : PTm n) := position p r d U M (horizon r d U)
ipra_subst size [subst_position,subst_horizon]

def selected (p r d U M t : PTm n) :=
  sel keepBody t (horizon r d U) (inputs p r d U M)
ipra_subst selected [subst_sel,subst_inputs,subst_horizon]

theorem selected_spec (p r d U M t : PTm n) (ht : Γ ⊢[PRAAx] lt t (size p r d U M)) :
    let i := selected p r d U M t
    Γ ⊢[PRAAx] lt i (horizon r d U) ⋏
      valid p r d U M (blocks r d U i) (labels r d U i) (powers r d U i) (letter d U i) ⋏
      (position p r d U M i ≐ t) := by
  intro i
  have h := sel_spec keepBody ht
  refine .andI h.andE₁ (.andI (valid_of_test _ _ _ _ _ _ _ _ _ ?_) h.andE₂.andE₂)
  exact .impI (h.andE₂.andE₁.wk.impE ((body_at p r d U M i).eqTrans .hyp0))

theorem increasing (p r d U M s t : PTm n) (hs : Γ ⊢[PRAAx] lt s t)
    (ht : Γ ⊢[PRAAx] lt t (size p r d U M)) :
    Γ ⊢[PRAAx] lt (selected p r d U M s) (selected p r d U M t) :=
  selected_increasing keepBody _ _ _ _ hs ht

#print axioms body_at
#print axioms selected_spec
#print axioms increasing

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
