import IPRADerivations.Foundations.RuntimePermutationSums
import IPRADerivations.Core.InductTactics

/-! # From adjacent swaps to invariance under any checked permutation

The program f reads a permutation word and fixed auxiliary data.
It need only preserve its value across adjacent swaps of in-range
positions. The intermediate words themselves need no range test. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Foundations.RuntimePermutationInvariant

open_ipra
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (swapWord subst_swapWord)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (horizon permutationBit)
open LeanProofs.IPRA.Foundations.RuntimeWordSorting
  (sortStep active_cases inactive_of_active_zero step_inactive step_active descent_found
    state subst_state state_zero state_succ fuel permutation_final_identity identityCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atWord (f : PTm 2) (m x w : PTm n) :=
  Fm.all (lt (succ (var 0)) (Syn.shift m) ⟶
    inst2 f (swapWord (Syn.shift m) (Syn.shift w) (var 0)) (Syn.shift x) ≐
      inst2 f (Syn.shift w) (Syn.shift x))
ipra_subst atWord [subst_inst2,subst_swapWord,Syn.subst_shift,Syn.shift_subst]

def swapInvariant (f : PTm 2) (m x : PTm n) :=
  Fm.all (atWord f (Syn.shift m) (Syn.shift x) (var 0))
ipra_subst swapInvariant [subst_atWord,Syn.subst_shift,Syn.shift_subst]

theorem invariant_step (f : PTm 2) (m x w : PTm n) (h : Γ ⊢[PRAAx] swapInvariant f m x) :
    Γ ⊢[PRAAx] inst2 f (sortStep m w) x ≐ inst2 f w x := by
  have localEq : Γ ⊢[PRAAx] atWord f m x w := by
    ipra_simpa_inst [subst_atWord] using h.allE w
  have step {Δ : List (Fm PTm n)} (j : PTm n) (localEq : Δ ⊢[PRAAx] atWord f m x w)
      (hj : Δ ⊢[PRAAx] lt (succ j) m) :
      Δ ⊢[PRAAx] inst2 f (swapWord m w j) x ≐ inst2 f w x := by
    have e : Δ ⊢[PRAAx] lt (succ j) m ⟶ inst2 f (swapWord m w j) x ≐ inst2 f w x := by
      ipra_simpa_inst [Fm.subst_imp,subst_lt,PTm.subst_succ,Fm.subst_eq,subst_swapWord,subst_inst2] using localEq.allE j
    exact e.impE hj
  refine .orE (active_cases m w) ?_ ?_
  · exact congrInst2 f (step_inactive _ _ (inactive_of_active_zero _ _ Prf.hyp0)) (.eqRefl _)
  · refine (congrInst2 f (step_active _ _ Prf.hyp0) (.eqRefl _)).eqTrans ?_
    exact step _ localEq.wk (descent_found _ _ Prf.hyp0).andE₁

theorem invariant_permutation (f : PTm 2) (m x w : PTm n) (h : Γ ⊢[PRAAx] swapInvariant f m x)
    (hw : Γ ⊢[PRAAx] lt w (horizon m)) (ok : Γ ⊢[PRAAx] permutationBit m w ≐ one) :
    Γ ⊢[PRAAx] inst2 f w x ≐ inst2 f (identityCode m) x := by
  have run (t : PTm n) : Γ ⊢[PRAAx] inst2 f (state m w t) x ≐ inst2 f w x := by
    ipra_induct t using [subst_inst2,subst_state]
    · exact congrInst2 f (state_zero _ _) (.eqRefl _)
    · ipra_step [ih] with [h] using [subst_inst2,subst_state,subst_swapInvariant]
      refine (congrInst2 f (state_succ _ _ _) (.eqRefl _)).eqTrans ?_
      exact (invariant_step _ _ _ _ h).eqTrans ih
  exact (run (fuel m)).eqSymm.eqTrans
    (congrInst2 f (permutation_final_identity m w hw ok) (.eqRefl _))

#print axioms invariant_step
#print axioms invariant_permutation

end LeanProofs.IPRA.Foundations.RuntimePermutationInvariant
