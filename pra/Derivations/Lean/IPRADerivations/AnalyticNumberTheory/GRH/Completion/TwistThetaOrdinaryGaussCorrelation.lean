import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCandidateReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPairExpansion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.LegendreCorrelation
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
open JacobiCharacter (congr_argument)
open LegendreCorrelation (correlationPos correlationNeg correlationPositive correlationNegative
  complete_correlation subst_correlationPos subst_correlationNeg)
open TwistThetaCandidateReadback (primeCharacter character_scalar)
open GaussianSignedPoint (signed_prefix signed_cross signed_congr_parts)
open TwistThetaPairExpansion (signedPoint subst_signedPoint signed_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual native prime character is fixed by conjugation. -/
theorem prime_character_real (P x : PTm n) : Γ ⊢[PRAAx] point (primeCharacter P x) ≐ primeCharacter P x :=
  point_embed _

/-- Reducing an argument reads exactly the same native prime character. -/
theorem prime_character_mod (P x : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] primeCharacter P (rem x P) ≐ primeCharacter P x := by
  have pos := Common.pos_of_one_le hP
  have parts := congr_argument pos (Division.rem_idempotent pos (x := x))
  exact signed_congr_parts parts.andE₁ parts.andE₂

abbrev positiveBody : PTm 2 := correlationPos (fstT (var 1)) (sndT (var 1)) (var 0)
abbrev negativeBody : PTm 2 := correlationNeg (fstT (var 1)) (sndT (var 1)) (var 0)
def correlationBody : PTm 2 := signedPoint positiveBody negativeBody

theorem correlation_row (P h x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime P) :
    Γ ⊢[PRAAx] qmul (primeCharacter P (x+h)) (point (primeCharacter P x)) ≐
      inst2 correlationBody x (pairT P h) := by
  have rl := character_scalar P x hp
  have rr := character_scalar P (x+h) hp
  have read : Γ ⊢[PRAAx] inst2 correlationBody x (pairT P h) ≐
      signedPoint (correlationPos P h x) (correlationNeg P h x) := by
    simp only [correlationBody, inst2, subst_signedPoint, subst_correlationPos, subst_correlationNeg,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    ipra_congr (signedPoint (correlationPos (var 0) (var 1) (var 2)) (correlationNeg (var 0) (var 1) (var 2)) : PTm 3)
      with [fst_pair P h, snd_pair P h, .eqRefl x] using [subst_signedPoint, subst_correlationPos, subst_correlationNeg]
  exact (qmul_congr rr ((prime_character_real P x).eqTrans rl)).eqTrans
    ((qmul_commutative _ _).eqTrans ((signed_mul _ _ _ _).eqTrans read.eqSymm))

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
