import IPRADerivations.Foundations.SequenceBounds
import IPRADerivations.Foundations.RealizerComposition
import IPRADerivations.Foundations.FixedSequence

/-! # Bounds for codes of sequences

Extending the length of a generated sequence adds pairs around the previous
stack. Combine this with a pointwise bound to replace a vector or a program
by a constant sequence of any larger length.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SequenceCaps

open_ipra
open MasterCertificate (entry sequence sequence_decode stack stack_zero stack_succ vectorCode vector_le_constant)
open RealizerComposition (sequence_mono)
open SequenceBounds (second_projection_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Appending values preserves the old stack as the tail of the new one. -/
theorem stack_le_add (f : PTm 2) (x N k : PTm n) :
    Γ ⊢[PRAAx] le (stack f N x) (stack f (N + k) x) := by
  ipra_induct k
  · exact le_congr (.eqRefl _) (congrAp2 _ (add_zero N).eqSymm (.eqRefl x)) (le_refl _)
  · ipra_step [ih]
    exact le_trans ih (le_congr (snd_pair _ _)
      ((congrAp2 _ (add_succ _ _) (.eqRefl _)).eqTrans (stack_succ f _ _)).eqSymm
      (second_projection_le _))

theorem sequence_mono_length (f : PTm 2) (x N M : PTm n) (h : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le (sequence f N x) (sequence f M x) :=
  pairT_mono h (le_congr (.eqRefl _) (congrAp2 _ (eq_add_of_le h).eqSymm (.eqRefl x))
    (stack_le_add f x N (monus M N)))

theorem constant_stack_le_add (x N k : PTm n) :
    Γ ⊢[PRAAx] le (stack (var 1) N x) (stack (var 1) (N + k) x) :=
  stack_le_add (var 1) x N k

theorem constant_sequence_le (x N M : PTm n) (h : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le (sequence (var 1) N x) (sequence (var 1) M x) :=
  sequence_mono_length (var 1) x N M h

/-- The constant sequence used as an upper bound on codes of length `N`. -/
def limit (N B : PTm n) := sequence (var 1) N B
ipra_subst limit

theorem limit_at (q : PTm n) {N i : PTm n} (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (limit N q) i ≐ q := by
  simpa [limit, inst2] using sequence_decode (var 1) (x := q) hi

theorem head (q : PTm n) : Γ ⊢[PRAAx] entry (limit one q) zero ≐ q :=
  limit_at q (le_refl one)

theorem single (q : PTm n) :
    Γ ⊢[PRAAx] limit one q ≐ pairT one (pairT q zero) := by
  have e := stack_succ (Γ := Γ) (var 1) zero q
  simp [inst2] at e
  exact congrPairT (.eqRefl _) (e.eqTrans (congrPairT (.eqRefl _) (stack_zero _ _)))

/-- Increasing the cap increases the code at the same length. -/
theorem limit_mono (N : PTm n) {B C : PTm n} (h : Γ ⊢[PRAAx] le B C) :
    Γ ⊢[PRAAx] le (limit N B) (limit N C) := by
  refine sequence_mono (var 1) (var 1) N B C ?_
  ipra_enter [_hi] with [h]
  simpa [inst2] using h

/-- An upper bound for the code of a vector of known length. -/
theorem vector_le_cap {a b : ℕ} (v : Fin a → PTm n) (x : PTm n) (hab : a ≤ b)
    (hv : ∀ i, Γ ⊢[PRAAx] le (v i) x) :
    Γ ⊢[PRAAx] le (vectorCode v) (sequence (var 1) (num b) x) :=
  le_trans (vector_le_constant v x hv) (constant_sequence_le x _ _ (OrderTactics.num_le_num hab))

/-- A sequence code is at most the constant sequence of a cap on its entries, at any length that
is at least its own. The entry hypothesis is a derivation under the index binder. -/
theorem sequence_le_cap (f : PTm 2) (N x M cap : PTm n) (hN : Γ ⊢[PRAAx] le N M)
    (h : lt (var 0) (Syn.shift N) :: Γ.map Fm.shift ⊢[PRAAx]
      le (entry (sequence f (Syn.shift N) (Syn.shift x)) (var 0)) (Syn.shift cap)) :
    Γ ⊢[PRAAx] le (sequence f N x) (sequence (var 1) M cap) := by
  refine le_trans (sequence_mono f (var 1) N x cap (.allI (.impI ?_))) (constant_sequence_le cap N M hN)
  simpa [inst2] using le_congr (sequence_decode f (N := Syn.shift N) (x := Syn.shift x) Prf.hyp0) (.eqRefl _) h

/-- A bound on decoded entries gives a bound on the generated sequence code. -/
theorem packed (F : PTm 2) (N x B : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (entry (sequence F (Syn.shift N) (Syn.shift x)) (var 0)) (Syn.shift B))) :
    Γ ⊢[PRAAx] le (sequence F N x) (limit N B) :=
  sequence_le_cap F N x N B (le_refl N) (h.allOpen.wk.impE Prf.hyp0)

#print axioms packed
#print axioms limit_mono

end LeanProofs.IPRA.Foundations.SequenceCaps
