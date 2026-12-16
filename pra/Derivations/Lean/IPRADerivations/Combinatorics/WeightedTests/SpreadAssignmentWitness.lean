import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentFull
import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentTable

/-! # A fixed nonzero label at each place of a full assignment

The digit itself specifies which branch supplies the witness. On the
dual branch remove the offset from the input and the tag from the output. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B : PTm 2} {q d M s j z c f x : PTm n}

def fixedValue (A : PTm 2) (q d M s j z v : PTm n) :=
  le one v ⋏ lt v M ⋏ valAt A q d s j z v ≐ valAt A q d zero j z v

ipra_subst fixedValue

theorem witness_of_table (hM : Γ ⊢[PRAAx] le one M)
    (pos : Γ ⊢[PRAAx] le one c) (hc : Γ ⊢[PRAAx] lt c (radix M))
    (e : Γ ⊢[PRAAx] inst2 (table A B) s (pairT j (pairT c (state q d M z))) ≐
      inst2 (table A B) zero (pairT j (pairT c (state q d M z)))) :
    Γ ⊢[PRAAx] fixedValue A q d M s j z c ⋎ fixedValue B q d M s j z (monus c (pred M)) := by
  ipra_rcases lt_or_le c M as left | right with [hM,pos,hc,e]
  · refine .orI₁ (.andI pos (.andI left ?_))
    exact (table_left A B s j z q d left).eqSymm.eqTrans
      (e.eqTrans (table_left A B zero j z q d left))
  · have gt := lt_of_lt_of_le (Common.pred_lt (Common.pos_of_one_le hM)) right
    refine .orI₂ (.andI (Common.one_le_monus_of_lt _ _ gt) (.andI ?_ ?_))
    · unfold radix at hc
      ipra_le! with [eq_add_of_le (le_of_lt gt),hc]
    · have eq := (table_right A B s j z q d right).eqSymm.eqTrans
        (e.eqTrans (table_right A B zero j z q d right))
      exact (pair_components eq).andE₁

theorem witness_of_full (hM : Γ ⊢[PRAAx] le one M)
    (hsize : Γ ⊢[PRAAx] size (radix M) f x ≐ f)
    (hfix : Γ ⊢[PRAAx] inst2 (fixer (table A B)) s
      (pairT x (params (radix M) f (state q d M z))) ≐ one)
    (hj : Γ ⊢[PRAAx] lt j f) :
    let c := digit (radix M) x j
    Γ ⊢[PRAAx] fixedValue A q d M s j z c ⋎ fixedValue B q d M s j z (monus c (pred M)) := by
  have hr : Γ ⊢[PRAAx] le one (radix M) := le_trans hM (le_add_left _ _)
  exact witness_of_table hM (occupied_of_full hsize hj) (div_mod_at (Common.pos_of_one_le hr)).andE₂
    (fixer_read_of_full hsize hfix hj)

#print axioms witness_of_full

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
