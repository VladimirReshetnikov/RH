import IPRADerivations.Core.BinderTactics
import IPRADerivations.Foundations.SequenceComposition

/-! Two constructed sequences of the same length agree if their
decoded entries agree throughout that length. The conclusion uses
the actual sequence constructor on both sides. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Foundations.SequenceComposition

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sequence_eq_of_entries (f g : PTm 2) (N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift (sequence f N x)) (var 0) ≐ entry (Syn.shift (sequence g N y)) (var 0))) :
    Γ ⊢[PRAAx] sequence f N x ≐ sequence g N y := by
  apply sequence_congr_bounded
  ipra_enter [hi]
  have eq := h.allOpen.wk.impE hi
  simp only [Syn.shift,subst_sequence] at eq
  exact (sequence_decode f hi).eqSymm.eqTrans (eq.eqTrans (sequence_decode g hi))

/-- Two vectors constructed at the same width have equal codes when
their live entries agree. -/
theorem packed_vectors_eq_of_entries (D A B : PTm n)
    (hA : ∃ (f : PTm 2) (x : PTm n), A = sequence f D x)
    (hB : ∃ (g : PTm 2) (y : PTm n), B = sequence g D y)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] A ≐ B := by
  obtain ⟨f, x, rfl⟩ := hA
  obtain ⟨g, y, rfl⟩ := hB
  exact sequence_eq_of_entries f g D x y h

#print axioms sequence_eq_of_entries
#print axioms packed_vectors_eq_of_entries

end LeanProofs.IPRA.Foundations.SequenceComposition
