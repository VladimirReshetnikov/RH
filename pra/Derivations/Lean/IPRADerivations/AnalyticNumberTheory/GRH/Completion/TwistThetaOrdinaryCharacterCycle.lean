import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryGaussCorrelation

/-! The ordinary quadratic twist has a balanced literal residue sum,
and its native unit sign squares exactly to the Gaussian one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryCharacterCycle

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open GaussianRationalFiniteSum (sum sum_congr_bounded)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open JacobiCharacter (prime_parts)
open RationalGaussianEmbedding (embed_congr embed_zero embed_one)
open RationalIntegerNormalization (normalize_preserves_value)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaCharacterFold (signed_prefix)
open TwistThetaPairExpansion (signedPoint subst_signedPoint signed_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def charBody : PTm 2 := primeCharacter (var 1) (var 0)

theorem character_body_at (P a : PTm n) : inst2 charBody a P = primeCharacter P a := by
  simp [charBody, inst2, TwistThetaCandidateReadback.subst_primeCharacter]

private theorem signed_zero {a b : PTm n} (same : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] signedPoint a b ≐ qzero := by
  unfold signedPoint
  refine (embed_congr (?_ : Γ ⊢[PRAAx] _ ≐ RationalGaussianEmbedding.scalarZero)).eqTrans embed_zero
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
    (normalize_preserves_value _ _ (le_refl one)) (normalize_preserves_value _ _ (le_refl one))
    (le_refl one) (le_refl one) (ZT.derive ?_)
  have h : Γ ⊢[PRAAx] ZT.eq (⟨a,b⟩ : ZT n) (ZT.ofNat zero) :=
    (add_zero a).eqTrans (same.eqTrans (zero_add b).eqSymm)
  simp only [ZT.toZ_mul, ZT.toZ_eq h]

private theorem sign_one {a b : PTm n} (plus : Γ ⊢[PRAAx] a ≐ one) (minus : Γ ⊢[PRAAx] b ≐ zero) :
    Γ ⊢[PRAAx] signedPoint a b ≐ qone := by
  have read : Γ ⊢[PRAAx] signedPoint a b ≐ signedPoint one zero := by
    ipra_congr (signedPoint (var 0) (var 1) : PTm 2) with [plus, minus] using [subst_signedPoint]
  exact read.eqTrans embed_one

theorem character_scalar (P a : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P) :
    Γ ⊢[PRAAx] primeCharacter P a ≐ signedPoint (inst2 quadP a P) (inst2 quadM a P) := by
  unfold primeCharacter
  have bits := prime_parts P a hp
  ipra_congr (signedPoint (var 0) (var 1) : PTm 2) with [bits.andE₁, bits.andE₂] using [subst_signedPoint]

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
  have x : Γ ⊢[PRAAx] inst2 quadP a P ≐ zero := by
    rw [inst2_quadP]
    exact mul_eq_zero_of_left mask
  have y : Γ ⊢[PRAAx] inst2 quadM a P ≐ zero := by
    rw [inst2_quadM]
    exact mul_eq_zero_of_left mask
  have same := x.eqTrans y.eqSymm
  exact (character_scalar P a hp).eqTrans (signed_zero same)

/-- At a unit, native conjugation is already trivial and the literal
Jacobi sign is its own multiplicative inverse. -/
theorem prime_character_unit_square (P a : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P)
    (unit : Γ ⊢[PRAAx] gcd a P ≐ one) :
    Γ ⊢[PRAAx] qmul (primeCharacter P a) (primeCharacter P a) ≐ qone := by
  have mask := eqb_of_eq unit
  have coeff := character_scalar P a hp
  ipra_cases (qc_rb_cases P a) as [nonsquare, square] with [mask, coeff]
  · have plus : (rb P a ≐ zero) :: Γ ⊢[PRAAx] inst2 quadP a P ≐ zero := by
      rw [inst2_quadP]
      exact mul_eq_zero_of_right nonsquare
    have minus : (rb P a ≐ zero) :: Γ ⊢[PRAAx] inst2 quadM a P ≐ one := by
      rw [inst2_quadM]
      exact (congrMul mask ((congrMonus (.eqRefl one) nonsquare).eqTrans (monus_zero one))).eqTrans (one_mul one)
    have point : (rb P a ≐ zero) :: Γ ⊢[PRAAx] primeCharacter P a ≐ signedPoint zero one := by
      refine coeff.eqTrans ?_
      ipra_congr (signedPoint (var 0) (var 1) : PTm 2) with [plus, minus] using [subst_signedPoint]
    have oneRead : (rb P a ≐ zero) :: Γ ⊢[PRAAx] signedPoint (zero*zero+one*one) (zero*one+one*zero) ≐ qone :=
      sign_one (by ipra_ring) (by ipra_ring)
    exact (qmul_congr point point).eqTrans ((signed_mul zero one zero one).eqTrans oneRead)

  · have plus : (rb P a ≐ one) :: Γ ⊢[PRAAx] inst2 quadP a P ≐ one := by
      rw [inst2_quadP]
      exact (congrMul mask square).eqTrans (one_mul one)
    have minus : (rb P a ≐ one) :: Γ ⊢[PRAAx] inst2 quadM a P ≐ zero := by
      rw [inst2_quadM]
      exact mul_eq_zero_of_right ((congrMonus (.eqRefl one) square).eqTrans (monus_self one))
    have read := coeff.eqTrans (sign_one plus minus)
    exact (qmul_congr read read).eqTrans (GaussianReciprocalHorner.qmul_one_right qone GaussianRationalSyntheticDivision.qone_canonical)

#print axioms complete_character_sum
#print axioms prime_character_zero
#print axioms prime_character_unit_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryCharacterCycle
