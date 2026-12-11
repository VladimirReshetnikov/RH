import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCharacterFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCandidateReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPairExpansion
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.LegendreCorrelation
import IPRADerivations.Core.CongruenceTactic

/-! The literal ordinary twist is the prime Jacobi character. Its
Gaussian-valued cyclic autocorrelation is the exact signed Legendre sum. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryGaussCorrelation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory
open GaussianRationalConjugation (point point_embed)
open GaussianRationalHorner (qmul)
open GaussianRationalFiniteSum (sum)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open JacobiCharacter (prime_parts congr_argument)
open LegendreCorrelation (correlationPos correlationNeg correlationPositive correlationNegative
  complete_correlation subst_correlationPos subst_correlationNeg)
open RationalGaussianEmbedding (embed_congr)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaCharacterFold (signed_prefix)
open TwistThetaPairExpansion (signedPoint subst_signedPoint signed_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem signed_cross {a b c d : PTm n} (h : Γ ⊢[PRAAx] a+d ≐ c+b) :
    Γ ⊢[PRAAx] signedPoint a b ≐ signedPoint c d := by
  unfold signedPoint
  apply embed_congr
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
    (normalize_preserves_value _ _ (le_refl one)) (normalize_preserves_value _ _ (le_refl one))
    (le_refl one) (le_refl one) (ZT.derive ?_)
  have eq : Γ ⊢[PRAAx] ZT.eq (⟨a,b⟩ : ZT n) ⟨c,d⟩ := h
  simp only [ZT.toZ_mul, ZT.toZ_eq eq]

/-- The actual native prime character is fixed by conjugation. -/
theorem prime_character_real (P x : PTm n) : Γ ⊢[PRAAx] point (primeCharacter P x) ≐ primeCharacter P x :=
  point_embed _

/-- Reducing an argument reads exactly the same native prime character. -/
theorem prime_character_mod (P x : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] primeCharacter P (rem x P) ≐ primeCharacter P x := by
  have pos := Common.pos_of_one_le hP
  have parts := congr_argument pos (Division.rem_idempotent pos (x := x))
  unfold primeCharacter
  ipra_congr (signedPoint (var 0) (var 1) : PTm 2) with [parts.andE₁, parts.andE₂] using [subst_signedPoint]

abbrev positiveBody : PTm 2 := correlationPos (fstT (var 1)) (sndT (var 1)) (var 0)
abbrev negativeBody : PTm 2 := correlationNeg (fstT (var 1)) (sndT (var 1)) (var 0)
def correlationBody : PTm 2 := signedPoint positiveBody negativeBody

theorem correlation_row (P h x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P) :
    Γ ⊢[PRAAx] qmul (primeCharacter P (x+h)) (point (primeCharacter P x)) ≐
      inst2 correlationBody x (pairT P h) := by
  have first := prime_parts P x hp
  have second := prime_parts P (x+h) hp
  let a := inst2 quadP x P
  let b := inst2 quadM x P
  let c := inst2 quadP (x+h) P
  let d := inst2 quadM (x+h) P
  have rl : Γ ⊢[PRAAx] primeCharacter P x ≐ signedPoint a b := by
    unfold primeCharacter
    ipra_congr (signedPoint (var 0) (var 1) : PTm 2) with [first.andE₁, first.andE₂] using [subst_signedPoint]
  have rr : Γ ⊢[PRAAx] primeCharacter P (x+h) ≐ signedPoint c d := by
    unfold primeCharacter
    ipra_congr (signedPoint (var 0) (var 1) : PTm 2) with [second.andE₁, second.andE₂] using [subst_signedPoint]
  have read : Γ ⊢[PRAAx] inst2 correlationBody x (pairT P h) ≐
      signedPoint (correlationPos P h x) (correlationNeg P h x) := by
    simp only [correlationBody, inst2, subst_signedPoint, subst_correlationPos, subst_correlationNeg,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    ipra_congr (signedPoint (correlationPos (var 0) (var 1) (var 2)) (correlationNeg (var 0) (var 1) (var 2)) : PTm 3)
      with [fst_pair P h, snd_pair P h, .eqRefl x] using [subst_signedPoint, subst_correlationPos, subst_correlationNeg]
  exact (qmul_congr rr ((prime_character_real P x).eqTrans rl)).eqTrans
    ((qmul_commutative _ _).eqTrans ((signed_mul a b c d).eqTrans read.eqSymm))

/-- The Gaussian autocorrelation of the actual ordinary character is
exactly the native delta times the prime, minus one. -/
theorem correlation_fold (P h : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P) (odd : Γ ⊢[PRAAx] par P ≐ one) :
    Γ ⊢[PRAAx] sum correlationBody P (pairT P h) ≐ signedPoint (P*eqb (rem h P) zero) one := by
  have read : Γ ⊢[PRAAx] sum correlationBody P (pairT P h) ≐
      signedPoint (correlationPositive P h) (correlationNegative P h) :=
    signed_prefix positiveBody negativeBody P (pairT P h)
  exact read.eqTrans (signed_cross ((complete_correlation P h hp odd).eqTrans (add_comm _ _)))

#print axioms prime_character_mod
#print axioms correlation_row
#print axioms correlation_fold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryGaussCorrelation
