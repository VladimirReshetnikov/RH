import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeDirichletProduct
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity

/-! The literal unit row of the native Dirichlet prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeDirichletUnit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBetaUpperPowerCancellation (rational_log_integer_at integer_log_at_one logClock)
open GaussianEulerIntegrandName (powerF powerData powerExponentF powerExponentData powerRadius powerClock power_exponent_at)
open GaussianGammaCanonicalTailExponential (scalar_zero_point)
open GaussianGammaEulerHeadShift (shifted)
open GaussianRadiusExponentialName (query index inputPrecision sample_at)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalPolynomialExponential (scalarBody)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qmul_congr qone_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open GeneratedExponentTables (count)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaCharacterAmplitudes (characterData)
open TwistThetaNativeDirichletProduct (value positiveBody positive_at)
open TwistThetaPairExpansion (signedPoint subst_signedPoint)
open TwistThetaResidueClasses (nativeTwist)
open TwistThetaRightDilatedCommonClock (coefficient)
open TwistThetaRightDirichletPrefix (prefixData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem original_power_at_one (z B r : PTm n) :
    Γ ⊢[PRAAx] ap2 powerF r (powerData z B one one) ≐ qone := by
  let R := powerRadius z B one one
  let x := powerExponentData z B one one
  let p := inputPrecision R r
  let t := powerClock p z B one one
  have hlog := (rational_log_integer_at (Γ := Γ) t one).eqTrans (integer_log_at_one (logClock t))
  have zeroArg : Γ ⊢[PRAAx] query powerExponentF R r x ≐ qzero :=
    (power_exponent_at p z B one one).eqTrans
      ((qmul_congr (.eqRefl _) hlog).eqTrans (GaussianRationalSyntheticDivision.qmul_zero_right _))
  exact (sample_at powerExponentF R r x).eqTrans
    ((sum_index_congr scalarBody (.eqRefl (succ (index R r))) zeroArg).eqTrans (scalar_zero_point _))

/-- The first reciprocal-power coefficient is exactly one at every clock. -/
theorem coefficient_at_zero (r w B : PTm n) : Γ ⊢[PRAAx] coefficient zero r w B ≐ qone :=
  original_power_at_one (shifted (shifted w B) B) B r

private theorem native_prime_at_one (d : PTm n) (hd : Γ ⊢[PRAAx] Primes.prime d) :
    Γ ⊢[PRAAx] primeCharacter d one ≐ qone := by
  have residue := JacobiCharacter.remainder_parts d one (Common.pos_of_two_le hd.andE₁)
  have parts := JacobiCharacter.prime_parts d (rem one d) hd
  have plus := residue.andE₁.eqSymm.eqTrans (parts.andE₁.eqTrans (quad_oneP hd))
  have minus := residue.andE₂.eqSymm.eqTrans (parts.andE₂.eqTrans (quad_oneM hd))
  have read : Γ ⊢[PRAAx] signedPoint (JacobiCharacter.positive d one) (JacobiCharacter.negative d one) ≐
      signedPoint one zero := by
    ipra_congr (signedPoint (var 0) (var 1)) with [plus, minus] using [subst_signedPoint]
  exact read.eqTrans RationalGaussianEmbedding.embed_one

/-- The actual native reciprocal unit row is exactly one at every clock. -/
theorem native_unit_row (q o d c r s w B : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) :
    let x := prefixData d (characterData q o c s) r w B
    Γ ⊢[PRAAx] qmul (inst2 positiveBody one x) qone ≐ qone := by
  intro x
  have part : Γ ⊢[PRAAx] nativeTwist q o d c one ≐ qone :=
    (qmul_congr (native_prime_at_one d hd)
      (ChangedLevelPrimeIdentity.character_sample_one q o c hq ho)).eqTrans (qmul_one_right _ qone_canonical)
  have time : Γ ⊢[PRAAx] coefficient (pred one) r w B ≐ qone := by
    have index : Γ ⊢[PRAAx] coefficient (pred one) r w B ≐ coefficient zero r w B := by
      ipra_congr (coefficient (var 0) (var 1) (var 2) (var 3))
        with [pred_succ zero, Prf.eqRefl r, Prf.eqRefl w, Prf.eqRefl B]
        using [TwistThetaRightDirichletPrefix.subst_coefficient]
    exact index.eqTrans (coefficient_at_zero r w B)
  have read := positive_at (Γ := Γ) q o d c one r s w B (Common.succ_pos zero)
  have v : Γ ⊢[PRAAx] value q o d c one r w B ≐ qone :=
    (qmul_congr part time).eqTrans (qmul_one_right _ qone_canonical)
  exact (qmul_congr (read.eqTrans v) (.eqRefl qone)).eqTrans (qmul_one_right _ qone_canonical)

#print axioms coefficient_at_zero
#print axioms native_unit_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeDirichletUnit
