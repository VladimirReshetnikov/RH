import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.RootExponents
import IPRADerivations.Foundations.StandardModel.FiniteRadix

/-!
# Raw integer exponent vectors for Dirichlet characters

A base-`(φ(q) + 1)` vector stores one digit per residue. A zero digit
encodes a zero character value, and a positive digit is one plus the
corresponding root-of-unity exponent.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRawExponentVectors

open CharacterRootObservation (rootValue exists_root_exponent)

/-- Every Dirichlet character has a raw exponent vector of the
fixed width for its modulus. -/
theorem exists_raw_character_exponents {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ raw < (q.totient + 1) ^ q, ∀ i < q,
      let d := raw / (q.totient + 1) ^ i % (q.totient + 1)
      (d = 0 ∧ χ (i : ℕ) = 0) ∨
        (0 < d ∧ d ≤ q.totient ∧ χ (i : ℕ) = rootValue q.totient (d - 1)) := by
  classical
  let digit (i : Fin q) : ℕ := if hu : IsUnit (i.val : ZMod q) then
    Classical.choose (exists_root_exponent χ hu) + 1 else 0
  have hwidth (i : Fin q) : digit i < q.totient + 1 := by
    by_cases hu : IsUnit (i.val : ZMod q)
    · simpa only [digit, dite_eq_left hu] using
        Nat.succ_lt_succ (Classical.choose_spec (exists_root_exponent χ hu)).1
    · simp [digit, hu]
  obtain ⟨raw, hraw, hd⟩ := exists_raw_digits (Nat.succ_pos q.totient) digit hwidth
  refine ⟨raw, hraw, fun i hi => ?_⟩
  have hread := hd ⟨i, hi⟩
  dsimp only at hread ⊢
  rw [hread]
  by_cases hu : IsUnit (i : ZMod q)
  · let j := Classical.choose (exists_root_exponent χ hu)
    have hj := Classical.choose_spec (exists_root_exponent χ hu)
    refine Or.inr ⟨?_, ?_, ?_⟩
    · simpa only [digit, dite_eq_left hu] using Nat.succ_pos j
    · simpa only [digit, dite_eq_left hu] using Nat.succ_le_of_lt hj.1
    · simpa only [digit, dite_eq_left hu, Nat.add_sub_cancel] using hj.2
  · exact Or.inl ⟨dite_eq_right hu, MulChar.map_nonunit χ hu⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRawExponentVectors
