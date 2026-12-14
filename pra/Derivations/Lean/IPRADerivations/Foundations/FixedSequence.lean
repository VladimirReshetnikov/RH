import IPRADerivations.Foundations.MasterCertificate
import IPRADerivations.Core.OrderTactics

/-! # Fixed-length lists of primitive-recursive terms

Encode an externally specified collection of terms in the length and
reverse-stack convention. The ordinary sequence decoder recovers every
in-range element without running a search through an expression tree. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.MasterCertificate

open_ipra
open LeanProofs.IPRA.PTm (num)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

private def fixedStack (r : ℕ → PTm n) : ℕ → PTm n
  | 0 => zero
  | d + 1 => pairT (r d) (fixedStack r d)

def fixedSequence (r : ℕ → PTm n) (N : ℕ) : PTm n := pairT (num N) (fixedStack r N)

@[simp] theorem subst_fixedSequence (σ : Fin n → PTm m) (r : ℕ → PTm n) (N : ℕ) :
    Syn.subst σ (fixedSequence r N) = fixedSequence (fun j => Syn.subst σ (r j)) N := by
  have h : Syn.subst σ (fixedStack r N) = fixedStack (fun j => Syn.subst σ (r j)) N := by
    induction N with
    | zero => simp [fixedStack]
    | succ d ih => rw [fixedStack, subst_pairT, ih, fixedStack]
  rw [fixedSequence, subst_pairT, h, PTm.subst_num, fixedSequence]

private theorem fixed_stack_at (r : ℕ → PTm n) {N i : ℕ} (hi : i < N) :
    Γ ⊢[PRAAx] fstT (drop (monus (num N) (succ (num i))) (fixedStack r N)) ≐ r i := by
  induction N with
  | zero => exact (Nat.not_lt_zero i hi).elim
  | succ d ih =>
    rw [fixedStack, num]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · have small : Γ ⊢[PRAAx] lt (num i) (num d) := OrderTactics.num_le_num h
      have depth := (succ_monus_succ (Γ := Γ) (num d) (num i)).eqTrans (Common.monus_succ_of_lt small)
      exact (congrFst ((congrAp2 _ depth (.eqRefl _)).eqTrans (drop_push _ _ _))).eqTrans (ih h)
    · exact (congrFst ((congrAp2 _ (monus_self _) (.eqRefl _)).eqTrans (drop_zero _))).eqTrans
        (fst_pair _ _)

theorem fixed_sequence_at (r : ℕ → PTm n) {N i : ℕ} (hi : i < N) :
    Γ ⊢[PRAAx] entry (fixedSequence r N) (num i) ≐ r i :=
  (congrFst (congrAp2 _ (congrMonus (fst_pair _ _) (.eqRefl _)) (snd_pair _ _))).eqTrans
    (fixed_stack_at r hi)

#print axioms subst_fixedSequence
#print axioms fixed_sequence_at

end LeanProofs.IPRA.Foundations.MasterCertificate
