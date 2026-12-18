import IPRADerivations.Foundations.SequenceEntries

/-! Default values for the total decoder. An empty constructed sequence
returns zero at every index. For a nonempty sequence, decoding past its
length reads the final entry. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SequenceComposition

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence stack_zero drop_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A i : PTm n}

theorem empty_sequence (f : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] sequence f zero x ≐ zero :=
  (Common.congrPairT (.eqRefl _) (stack_zero f x)).eqTrans (by unfold pairT; ipra_ring)

theorem entry_zero (i : PTm n) : Γ ⊢[PRAAx] entry zero i ≐ zero := by
  have e : Γ ⊢[PRAAx] zero ≐ pairT zero zero := by unfold pairT; ipra_ring
  exact (congrFst ((congrAp2 _ (congrMonus e.fstE (.eqRefl (succ i))) e.sndE).eqTrans
    ((congrAp2 _ (zero_le _) (.eqRefl _)).eqTrans (drop_zero _)))).eqTrans e.fstE

theorem entry_past_end (h : Γ ⊢[PRAAx] le (length A) i) :
    Γ ⊢[PRAAx] entry A i ≐ entry A (pred (length A)) :=
  entry_at_end (le_trans h (le_succ_self _)) (by
    refine .orE (zero_or_succ (length A)) ?_ ?_
    · exact le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _)
    · exact le_congr Prf.hyp0.eqSymm (.eqRefl _) (le_refl _))

#print axioms empty_sequence
#print axioms entry_zero
#print axioms entry_past_end

end LeanProofs.IPRA.Foundations.SequenceComposition
