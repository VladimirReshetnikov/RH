import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelTuple

/-! If a tuple has no primitive member, rank each entry
among all nonprimitive words. The original label can be
read from this shorter digit. -/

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

def compress (H K : PTm 2) : PTm 2 :=
  let z := fstT (var 1)
  size (opposite K) (value H z (sndT (var 1)) (var 0)) (sndT (sndT z))

def record (H K : PTm 2) (s z u : PTm n) :=
  Foundations.ConstantRadixPacking.packed (compress H K) s (pairT z u) (other K z)

ipra_subst record

theorem compress_at (H K : PTm 2) (z u i : PTm n) :
    Γ ⊢[PRAAx] inst2 (compress H K) i (pairT z u) ≐ size (opposite K) (value H z u i) (sndT (sndT z)) := by
  ipra_eval [compress,subst_size,subst_value]

theorem nonprimitive (H K : PTm 2) (s z u i : PTm n)
    (miss : Γ ⊢[PRAAx] misses H K s z u) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] neg (inst2 (opposite K) (value H z u i) (sndT (sndT z)) ≐ zero) := by
  have h := (occurs_at H K s z u).eqSymm.eqTrans miss.andE₂
  have e := (mark_at H K z u i).eqSymm.eqTrans (ex_none _ h hi)
  apply eqK_ne K zero
  simpa only [inst2,PTm.subst_zero] using e

theorem short_digit (H K : PTm 2) (s z u i : PTm n)
    (pos : Γ ⊢[PRAAx] le one (base H z))
    (miss : Γ ⊢[PRAAx] misses H K s z u) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] lt (inst2 (compress H K) i (pairT z u)) (other K z) :=
  lt_congr (compress_at _ _ _ _ _).eqSymm (.eqRefl _)
    (rank_lt_size _ (value_at H z u i pos).andE₁ (nonprimitive H K s z u i miss hi))

theorem fits (H K : PTm 2) (s z u : PTm n)
    (pos : Γ ⊢[PRAAx] le one (base H z)) (miss : Γ ⊢[PRAAx] misses H K s z u) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      lt (inst2 (compress H K) (var 0) (Syn.shift (pairT z u))) (Syn.shift (other K z))) := by
  ipra_enter [hi] with [pos,miss] using [subst_misses,subst_base,subst_other]
  exact short_digit _ _ _ _ _ _ pos miss hi

theorem read_digit (H K : PTm 2) (s z u i : PTm n)
    (pos : Γ ⊢[PRAAx] le one (base H z))
    (miss : Γ ⊢[PRAAx] misses H K s z u) (hi : Γ ⊢[PRAAx] lt i s) :
    let d := digit (other K z) (record H K s z u) i
    Γ ⊢[PRAAx] sel (opposite K) d (fstT z) (sndT (sndT z)) ≐ value H z u i := by
  have e := (packed_digit _ _ _ _ _ (fits H K s z u pos miss) hi).eqTrans (compress_at _ _ _ _ _)
  dsimp only [record,digit]
  ipra_rw [e] using [sel,wit]
  exact sel_rank _ (value_at H z u i pos).andE₁ (nonprimitive H K s z u i miss hi)

#print axioms short_digit
#print axioms read_digit

end Tuples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
