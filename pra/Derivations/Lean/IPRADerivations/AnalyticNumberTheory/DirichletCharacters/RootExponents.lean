import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.RootValue
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-! # Exponents of unit values of Dirichlet characters -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootObservation

open DirichletCharacter

/-- Each unit value of any character modulo `q` has an exponent modulo `φ(q)`. -/
theorem exists_root_exponent {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {r : ℕ}
    (hu : IsUnit (r : ZMod q)) :
    ∃ i < q.totient, χ (r : ℕ) = rootValue q.totient i := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hh : 0 < q.totient := Nat.totient_pos.2 hq
  let : NeZero q.totient := ⟨hh.ne'⟩
  have hc : Fintype.card (ZMod q)ˣ ≠ 0 := by rw [ZMod.card_units_eq_totient]; exact hh.ne'
  have hchar := congrArg (fun ψ : DirichletCharacter ℂ q => ψ (r : ℕ)) χ.pow_card_eq_one
  rw [MulChar.pow_apply' χ hc _,MulChar.one_apply hu,ZMod.card_units_eq_totient] at hchar
  obtain ⟨i,hi,he⟩ := (Complex.isPrimitiveRoot_exp q.totient hh.ne').eq_pow_of_pow_eq_one hchar
  refine ⟨i,hi,?_⟩
  rw [rootValue_eq_pow, he]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootObservation

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelExponentPacket

open DirichletCharacter

/-- The induced character reads the original value at each target unit. -/
theorem changeLevel_nat_unit {q Q i : ℕ} (h : q ∣ Q) (χ : DirichletCharacter ℂ q)
    (hi : IsUnit (i : ZMod Q)) :
    changeLevel h χ (i : ℕ) = χ (i % q : ℕ) := by
  rw [← hi.unit_spec, changeLevel_eq_cast_of_dvd χ h hi.unit, hi.unit_spec, ZMod.cast_natCast h, ZMod.natCast_mod]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelExponentPacket
