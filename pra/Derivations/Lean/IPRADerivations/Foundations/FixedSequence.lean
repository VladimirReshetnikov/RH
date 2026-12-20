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

section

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

end

/-! ## Vectors indexed by a finite type -/

variable {k N : ℕ} {Γ : List (Fm PTm k)}

private def vectorValues (v : Fin N → PTm k) (i : ℕ) : PTm k :=
  if h : i < N then v ⟨i, h⟩ else zero

/-- Store a finite vector with the length and reverse stack of a fixed sequence.
Only the first `N` values of the extension are accessed. -/
def vectorCode (v : Fin N → PTm k) : PTm k := fixedSequence (vectorValues v) N

theorem vector_entry (v : Fin N → PTm k) (i : Fin N) :
    Γ ⊢[PRAAx] entry (vectorCode v) (num i.val) ≐ v i := by
  simpa only [vectorCode, vectorValues, dite_eq_left i.isLt] using
    (fixed_sequence_at (Γ := Γ) (vectorValues v) i.isLt)

/-- Two applications of the sequence decoder read a rectangular table. -/
theorem vector_table_entry {R : ℕ} (v : Fin R → Fin N → PTm k) (i : Fin R) (j : Fin N) :
    Γ ⊢[PRAAx] entry (entry (vectorCode fun a => vectorCode (v a)) (num i.val)) (num j.val) ≐ v i j :=
  (entry_congr (vector_entry (fun a => vectorCode (v a)) i) (.eqRefl (num j.val))).eqTrans
    (vector_entry (v i) j)

/-- A host vector code is the sequence code of any program that computes its entries. -/
theorem vector_eq_sequence {N : ℕ} (v : Fin N → PTm k) (f : PTm 2) (x : PTm k)
    (h : ∀ i : Fin N, Γ ⊢[PRAAx] v i ≐ inst2 f (num i.val) x) :
    Γ ⊢[PRAAx] vectorCode v ≐ sequence f (num N) x := by
  have eq (d : ℕ) (hd : d ≤ N) :
      Γ ⊢[PRAAx] fixedStack (vectorValues v) d ≐ stack f (num d) x := by
    induction d with
    | zero => exact (stack_zero f x).eqSymm
    | succ d ih =>
      have atD : Γ ⊢[PRAAx] vectorValues v d ≐ inst2 f (num d) x := by
        rw [vectorValues, dite_eq_left (show d < N from hd)]
        exact h ⟨d, hd⟩
      exact (congrPairT atD (ih (Nat.le_of_succ_le hd))).eqTrans (stack_succ f (num d) x).eqSymm
  exact congrPairT (.eqRefl _) (eq N (Nat.le_refl _))

theorem constant_vector_sequence (x : PTm k) :
    Γ ⊢[PRAAx] vectorCode (fun _ : Fin N => x) ≐ sequence (var 1) (num N) x :=
  vector_eq_sequence _ (var 1) x fun _ => by simpa [inst2] using Prf.eqRefl x

theorem vector_le_constant (v : Fin N → PTm k) (x : PTm k)
    (h : ∀ i, Γ ⊢[PRAAx] le (v i) x) :
    Γ ⊢[PRAAx] le (vectorCode v) (sequence (var 1) (num N) x) := by
  have bound (d : ℕ) (hd : d ≤ N) :
      Γ ⊢[PRAAx] le (fixedStack (vectorValues v) d) (stack (var 1) (num d) x) := by
    induction d with
    | zero => exact le_congr (.eqRefl _) (stack_zero (var 1) x).eqSymm (le_refl zero)
    | succ d ih =>
      have atD : Γ ⊢[PRAAx] le (vectorValues v d) x := by
        rw [vectorValues, dite_eq_left (show d < N from hd)]
        exact h ⟨d, hd⟩
      have step : Γ ⊢[PRAAx] stack (var 1) (num (d + 1)) x ≐ pairT x (stack (var 1) (num d) x) := by
        simpa only [num, inst2, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero] using
          stack_succ (Γ := Γ) (var 1) (num d) x
      exact le_congr (.eqRefl _) step.eqSymm (pairT_mono atD (ih (Nat.le_of_succ_le hd)))
  exact pairT_mono (le_refl _) (bound N (Nat.le_refl _))

theorem sequence_congr (f : PTm 2) {N N' x x' : PTm k} (hN : Γ ⊢[PRAAx] N ≐ N')
    (hx : Γ ⊢[PRAAx] x ≐ x') : Γ ⊢[PRAAx] sequence f N x ≐ sequence f N' x' :=
  congrPairT hN (congrAp2 (stackF f) hN hx)

end LeanProofs.IPRA.Foundations.MasterCertificate
