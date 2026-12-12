import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelCriterion
import IPRADerivations.Foundations.ConstantRadixPacking

/-! Use radix digits to enumerate tuples from a filtered list.
H tests allowed labels and K tests primitive labels. A tuple
is good when at least one of its labels passes K. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_digit packed_lt)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Tuples

def params (B x y : PTm n) := pairT B (pairT x y)
def base (H : PTm 2) (z : PTm n) := size H (fstT z) (fstT (sndT z))
def other (K : PTm 2) (z : PTm n) := size (opposite K) (fstT z) (sndT (sndT z))

def value (H : PTm 2) (z u i : PTm n) :=
  sel H (digit (base H z) u i) (fstT z) (fstT (sndT z))
def mark (H K : PTm 2) : PTm 2 :=
  let z := fstT (var 1)
  inst2 K (value H z (sndT (var 1)) (var 0)) (sndT (sndT z))
def occurs (H K : PTm 2) : PTm 2 :=
  exB (mark H K) (fstT (var 1)) (pairT (sndT (var 1)) (var 0))
def good (H K : PTm 2) (s z : PTm n) :=
  size (occurs H K) (pw (base H z) s) (pairT s z)
def bad (H K : PTm 2) (s z : PTm n) :=
  size (opposite (occurs H K)) (pw (base H z) s) (pairT s z)
def misses (H K : PTm 2) (s z u : PTm n) :=
  lt u (pw (base H z) s) ⋏ inst2 (occurs H K) u (pairT s z) ≐ zero

ipra_subst params
ipra_subst base
ipra_subst other
ipra_subst value [sel,wit]
ipra_subst good
ipra_subst bad
ipra_subst misses

theorem value_at (H : PTm 2) (z u i : PTm n) (pos : Γ ⊢[PRAAx] le one (base H z)) :
    let w := value H z u i
    Γ ⊢[PRAAx] lt w (fstT z) ⋏ neg (inst2 H w (fstT (sndT z)) ≐ zero) ⋏
      size H w (fstT (sndT z)) ≐ digit (base H z) u i :=
  sel_spec H (show Γ ⊢[PRAAx] lt (digit (base H z) u i) (base H z) from
    (div_mod_at (Common.pos_of_one_le pos)).andE₂)

theorem mark_at (H K : PTm 2) (z u i : PTm n) :
    Γ ⊢[PRAAx] inst2 (mark H K) i (pairT z u) ≐ inst2 K (value H z u i) (sndT (sndT z)) := by
  ipra_eval [mark,subst_inst2,subst_value]
  refine congrInst2 K ?_ ?_
  · ipra_pair_simp using [subst_value]
  · ipra_pair_simp

theorem occurs_at (H K : PTm 2) (s z u : PTm n) :
    Γ ⊢[PRAAx] inst2 (occurs H K) u (pairT s z) ≐ exB (mark H K) s (pairT z u) := by
  ipra_eval [occurs,exB,Foundations.BoundedReflection.allB]

#print axioms value_at
#print axioms mark_at
#print axioms occurs_at

end Tuples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
