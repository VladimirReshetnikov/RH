import IPRADerivations.Algebra.FiniteSeries.EulerDivisibility
import IPRADerivations.Algebra.FiniteSeries.Redilation
import IPRADerivations.Algebra.FiniteSeries.ProductNormalization
import IPRADerivations.Algebra.FiniteSeries.TwistCorrection
import IPRADerivations.Algebra.FiniteSeries.TwistCycle
import IPRADerivations.Algebra.FiniteSeries.UnitSeries

/-! # A dilation witness from a vanishing Euler derivative

For the corrected series Y H it suffices that the Euler derivative
of N(Y) H^m vanish at precision p^(2d). Degree quotients supply
a dilation witness for this product, and the twist factors and the
inverse exponent recover one for Y H. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Algebra
open Primes (prime)
open ModularArithmetic (recoveryExponent subst_recoveryExponent)

variable [Coefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def eulerTwistResidual (p F R S d L z s Y H m : PTm n) :=
  let q := pw p (d+d)
  let N := wordLength d L
  jetMul q F R S N (twistNorm q F R S d L z s Y m) (jetPower q F R S N H m)
omit [Coefficients] [CoordinateCoefficients] in
ipra_subst eulerTwistResidual [pw,subst_wordLength,subst_jetMul,subst_twistNorm,subst_jetPower]

def eulerTwistWitness (p F R S d L z s Y H W m : PTm n) :=
  let q := pw p (d+d)
  let N := wordLength d L
  let Q := eulerTwistResidual p F R S d L z s Y H m
  let C := wordTable d L q F (quotientWords p F d L Q)
  let B := FiniteSeries.twistProduct q F R S d L z s W m
  jetPower q F R S N (jetMul q F R S N C B) (recoveryExponent p (d+d) (succ d) m)
omit [Coefficients] [CoordinateCoefficients] in
ipra_subst eulerTwistWitness [pw,subst_wordLength,subst_eulerTwistResidual,subst_wordTable,
  subst_quotientWords,FiniteSeries.subst_twistProduct,subst_jetPower,subst_jetMul,subst_recoveryExponent]

theorem dilation_of_euler_twist [ModularCoefficients] (p F R S d L z s Y H W m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (hm : Γ ⊢[PRAAx] neg (dvd p m))
    (a : Γ ⊢[PRAAx] wordUnitSeries (pw p (d+d)) F R S d L Y)
    (b : Γ ⊢[PRAAx] wordUnitSeries (pw p (d+d)) F R S d L H)
    (hW : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p (d+d)) F (wordLength d L) W)
    (step : Γ ⊢[PRAAx] Y ≐ jetMul (pw p (d+d)) F R S (wordLength d L)
      (wordTwist (pw p (d+d)) F R S d L z s Y) (wordDilation (pw p (d+d)) F d L p W))
    (kill : Γ ⊢[PRAAx] wordEuler (pw p (d+d)) F d L (eulerTwistResidual p F R S d L z s Y H m) ≐
      jetZero (pw p (d+d)) F (wordLength d L)) :
    let q := pw p (d+d)
    Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) Y H ≐
      wordDilation q F d L p (eulerTwistWitness p F R S d L z s Y H W m) := by
  intro q
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have u := word_unit_series_mul _ _ _ _ _ _ _ _ hq hF hR a b
  let Q := eulerTwistResidual p F R S d L z s Y H m
  let C := wordTable d L q F (quotientWords p F d L Q)
  refine twist_correction_root p (d+d) F R S d L z s Y H W C m hp hk hF hR hm
    a.andE₁ hW a.andE₂.andE₁ step u.andE₁ u.andE₂.andE₁ u.andE₂.andE₂ (word_table_support _ _ _ _ _) ?_
  refine Prf.eqSymm ?_
  refine redilation _ q p F d L _ (le_trans Common.one_le_two hp.andE₁) ?_
    (jet_scale_one_product q F R S (wordLength d L) (twistNorm q F R S d L z s Y m)
      (jetPower q F R S (wordLength d L) H m) (le_trans Common.one_le_two hq))
    (degree_divisible_of_euler p d F L Q hp kill)
  exact jet_support_mul _ _ _ _ _ _ _ _ _ (word_support_closed _ _)
    (twist_norm_support _ _ _ _ _ _ _ _ _ _ a.andE₁)
    (jet_support_power _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) b.andE₁)

#print axioms dilation_of_euler_twist

end LeanProofs.IPRA.Algebra.FiniteSeries
