import IPRADerivations.Algebra.FiniteSeries.TwistEquations
import IPRADerivations.Algebra.FiniteSeries.DilationDescent

/-! # Check the root-of-unity calculation in an extension algebra

A forward homomorphism lets us compute the norm and one twist
relation in the larger algebra. A scalar-compatible retraction
then recovers a dilation witness in the original ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (recoveryExponent subst_recoveryExponent recovery_exponent prime_not_dvd_pred_power)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def splitCoeffMap (f j : PTm 2) (q F R S J r s x y : PTm n) :=
  le one J ⋏ lt r (pw q J) ⋏ coeffHom f q F R S q J r s x ⋏
    coeffRetraction f j q F x y ⋏ homNatScale j q J q F y
omit [Coefficients] in
ipra_subst splitCoeffMap [pw,subst_coeffHom,subst_coeffRetraction,subst_homNatScale]

def extendedTwist (f : PTm 2) (p k J r s x d L e z g W Y E : PTm n) :=
  let N := wordLength d L
  twistEquations p k J r s d L e z g W (jetMap f N x Y) (jetMap f N x E)
omit [Coefficients] in
ipra_subst extendedTwist [subst_twistEquations,subst_wordLength,subst_jetMap]

variable [ModularCoefficients]

theorem dilation_of_extended_twist (f j : PTm 2) (p k F R S J r s x y d L e z g W Y E V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (maps : Γ ⊢[PRAAx] splitCoeffMap f j (pw p k) F R S J r s x y)
    (a : Γ ⊢[PRAAx] wordUnitSeries (pw p k) F R S d L Y)
    (b : Γ ⊢[PRAAx] wordUnitSeries (pw p k) F R S d L E)
    (v : Γ ⊢[PRAAx] wordUnitSeries (pw p k) F R S d L V)
    (cancel : Γ ⊢[PRAAx] jetMul (pw p k) F R S (wordLength d L) V E ≐
      jetUnit (pw p k) F R S (wordLength d L))
    (h : Γ ⊢[PRAAx] extendedTwist f p k J r s x d L e z g W Y E) :
    let N := wordLength d L
    let B := twistWitness p k J r s d L e z g W
    Γ ⊢[PRAAx] jetMul (pw p k) F R S N Y V ≐ wordDilation (pw p k) F d L p (jetMap j N y B) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hom := maps.andE₂.andE₂.andE₁
  have pair := maps.andE₂.andE₂.andE₂
  refine word_dilation_descent_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (le_trans Common.one_le_two hq) pair.andE₁ pair.andE₂ ?_
  refine (jet_map_mul f _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine dilation_of_twist_equations p k J r s d L e z g W _ _ _ hp hk maps.andE₁ maps.andE₂.andE₁
    (word_unit_series_map f _ _ _ _ _ _ _ _ _ _ _ _ hom a)
    (word_unit_series_map f _ _ _ _ _ _ _ _ _ _ _ _ hom b)
    (word_unit_series_map f _ _ _ _ _ _ _ _ _ _ _ _ hom v) ?_ h
  exact (jet_map_mul f _ _ _ _ _ _ _ _ _ _ _ _ hom).eqSymm.eqTrans
    ((jet_map_congr f _ _ cancel).eqTrans (jet_map_unit f _ _ _ _ _ _ _ _ _ _ hom))

#print axioms dilation_of_extended_twist

end LeanProofs.IPRA.Algebra.FiniteSeries
