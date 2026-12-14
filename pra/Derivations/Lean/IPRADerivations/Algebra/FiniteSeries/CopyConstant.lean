import IPRADerivations.Algebra.FiniteSeries.CoordinateCopies
import IPRADerivations.Algebra.FiniteSeries.CharacterTable
import IPRADerivations.Foundations.SequenceEntries

/-! Copying a constant weight vector changes only its length.
An index in the copied table already implies positive copy count. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem copy_constant_weight_at (m w a i : PTm n) (hi : Γ ⊢[PRAAx] lt i (w*m)) :
    Γ ⊢[PRAAx] entry (copyWeights m w (constantWeights m a)) i ≐ a := by
  have hw := Order.lt_of_mul_lt_mul_right
    (lt_congr (zero_mul m).eqSymm (.eqRefl _) (lt_of_le_of_lt (zero_le i) hi))
  have pos := Common.pos_of_one_le hw
  have dec := div_mod_at (x := i) pos
  have hh := Division.quo_lt_of_lt_mul pos hi
  refine (entry_congr (.eqRefl _) dec.andE₁).eqTrans ?_
  exact (copy_weights_at _ _ _ _ _ hh dec.andE₂).eqTrans (constant_weight_at _ _ _ hh)

theorem copy_constant_weights (m w a : PTm n) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (w*m)) ⟶
      entry (Syn.shift (copyWeights m w (constantWeights m a))) (var 0) ≐ Syn.shift a) := by
  ipra_enter [hi] using [subst_copyWeights,subst_constantWeights]
  exact copy_constant_weight_at _ _ _ _ hi

theorem copy_constant_weights_eq (m w a : PTm n) :
    Γ ⊢[PRAAx] copyWeights m w (constantWeights m a) ≐ constantWeights (w*m) a := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_copyWeights,subst_constantWeights]
  exact (copy_constant_weight_at _ _ _ _ hi).eqTrans (constant_weight_at _ _ _ hi).eqSymm

#print axioms copy_constant_weight_at
#print axioms copy_constant_weights
#print axioms copy_constant_weights_eq

end LeanProofs.IPRA.Algebra.FiniteSeries
