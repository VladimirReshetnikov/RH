import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryGaussCorrelation

/-! The ordinary quadratic twist has a balanced literal residue sum,
and its native unit sign squares exactly to the Gaussian one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryCharacterCycle

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory
open GaussianRationalFiniteSum (sum sum_congr_bounded)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalSyntheticDivision (qone)
open GaussianSignedPoint (signedPoint subst_signedPoint signed_prefix signed_zero signed_square_one)
open TwistThetaCandidateReadback (primeCharacter)

export TwistThetaCandidateReadback (character_scalar)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def charBody : PTm 2 := primeCharacter (var 1) (var 0)

theorem character_body_at (P a : PTm n) : inst2 charBody a P = primeCharacter P a := by
  simp [charBody, inst2, TwistThetaCandidateReadback.subst_primeCharacter]

/-- The same Gaussian code used in the theta rows has sum zero over the
complete residue interval of an odd prime. -/
theorem complete_character_sum (P : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one) :
    Γ ⊢[PRAAx] sum charBody P P ≐ qzero := by
  have read : Γ ⊢[PRAAx] sum charBody P P ≐ sum (signedPoint quadP quadM) P P := by
    ipra_qsum_congr [_hi] with [hp] using [subst_signedPoint, LeanProofs.IPRA.AnalyticNumberTheory.Fermat.subst_prime]
    ipra_scope i sh Δ
    rw [character_body_at]
    simpa only [i, sh, Syn.shift, inst2, subst_signedPoint] using character_scalar (sh P) i hp
  have sumRead := signed_prefix (Γ := Γ) quadP quadM P P
  exact read.eqTrans (sumRead.eqTrans (signed_zero (quad_orth hp odd)))

/-- A nonunit has the zero Gaussian coefficient at the original
prime argument. -/
theorem prime_character_zero (P a : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P)
    (nonunit : Γ ⊢[PRAAx] neg (gcd a P ≐ one)) : Γ ⊢[PRAAx] primeCharacter P a ≐ qzero := by
  have mask := eqb_of_ne nonunit
  refine (character_scalar P a hp).eqTrans (signed_zero ?_)
  rw [inst2_quadP, inst2_quadM]
  exact (mul_eq_zero_of_left mask).eqTrans (mul_eq_zero_of_left mask).eqSymm

/-- At a unit, native conjugation is already trivial and the literal
Jacobi sign is its own multiplicative inverse. -/
theorem prime_character_unit_square (P a : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P)
    (unit : Γ ⊢[PRAAx] gcd a P ≐ one) :
    Γ ⊢[PRAAx] qmul (primeCharacter P a) (primeCharacter P a) ≐ qone :=
  signed_square_one (JacobiCharacter.unit_square_parts P a (Common.pos_of_two_le hp.andE₁) unit)

#print axioms complete_character_sum
#print axioms prime_character_zero
#print axioms prime_character_unit_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryCharacterCycle
