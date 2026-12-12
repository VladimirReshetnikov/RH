import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelTupleCode

/-! The tuple of ranks among nonprimitive words
determines the original tuple of allowed indices. -/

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

theorem digit_eq (H K : PTm 2) (s z u v i : PTm n)
    (pos : Γ ⊢[PRAAx] le one (base H z)) (a : Γ ⊢[PRAAx] misses H K s z u)
    (b : Γ ⊢[PRAAx] misses H K s z v)
    (eq : Γ ⊢[PRAAx] record H K s z u ≐ record H K s z v) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] digit (base H z) u i ≐ digit (base H z) v i := by
  have h := read_digit H K s z u i pos a hi
  dsimp only at h
  ipra_rw [eq] at h using [subst_digit,sel,wit]
  have e := h.eqSymm.eqTrans (read_digit H K s z v i pos b hi)
  have q := (value_at H z u i pos).andE₂.andE₂
  ipra_rw [e] at q using [subst_size]
  exact q.eqSymm.eqTrans (value_at H z v i pos).andE₂.andE₂

theorem injective (H K : PTm 2) (s z u v : PTm n)
    (pos : Γ ⊢[PRAAx] le one (base H z))
    (a : Γ ⊢[PRAAx] misses H K s z u) (b : Γ ⊢[PRAAx] misses H K s z v)
    (eq : Γ ⊢[PRAAx] record H K s z u ≐ record H K s z v) :
    Γ ⊢[PRAAx] u ≐ v := by
  have all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      digit (Syn.shift (base H z)) (Syn.shift u) (var 0) ≐
        digit (Syn.shift (base H z)) (Syn.shift v) (var 0)) := by
    ipra_enter [hi] with [pos,a,b,eq] using [subst_base,subst_misses,subst_record]
    exact digit_eq _ _ _ _ _ _ _ pos a b eq hi
  exact word_ext pos a.andE₁ b.andE₁ (all.allOpen.wk.impE .hyp0)

def lost (H K : PTm 2) (s z i : PTm n) :=
  sel (opposite (occurs H K)) i (pw (base H z) s) (pairT s z)

ipra_subst lost [sel,wit]

theorem lost_at (H K : PTm 2) (s z i : PTm n) (hi : Γ ⊢[PRAAx] lt i (bad H K s z)) :
    let u := lost H K s z i
    Γ ⊢[PRAAx] misses H K s z u ⋏ size (opposite (occurs H K)) u (pairT s z) ≐ i := by
  ipra_obtain ⟨hu,h,r⟩ := sel_spec (opposite (occurs H K)) hi
  refine .andI (.andI hu ?_) r
  simpa [inst2,lost] using eq_of_eqK (occurs H K) zero h

#print axioms injective
#print axioms lost_at

end Tuples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
