import IPRADerivations.Algebra.FiniteSeries.EulerSeeds
import IPRADerivations.Algebra.FiniteSeries.DivisibleDilation
import IPRADerivations.Algebra.FiniteSeries.EulerDilation
import IPRADerivations.Algebra.FiniteSeries.TwistDescent
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PowerRecovery

/-! # Degree divisibility from a projected Euler identity

The two series only need the word unit laws. In the quadratic case
the Euler test may be performed after a split extension. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (prime_not_dvd_pred_power)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_euler_product_divisible (p F R S d L A H w W U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (src : Γ ⊢[PRAAx] wordUnitSeries (pw p (d+d)) F R S d L A)
    (inv : Γ ⊢[PRAAx] wordUnitSeries (pw p (d+d)) F R S d L H)
    (h3 : Γ ⊢[PRAAx] le (succ two) p) (hw : Γ ⊢[PRAAx] neg (dvd p w))
    (tests : Γ ⊢[PRAAx] eulerMatch p (d+d) F R S d L one
      (primeLift p (d+d) F R S w) (inverseWeight p w) W
      A H U) :
    Γ ⊢[PRAAx] degreeDivisible p F d L (jetMul (pw p (d+d)) F R S (wordLength d L) A H) := by
  have hk := le_trans hd (le_add_right d d)
  have data := prime_euler_test p (d+d) F R S d L w W _ _ U hp hk hF hR
    h3 hw src inv tests
  have eq := dilation_of_euler_twist p F R S d L _ _ _ _ W _ hp hd hF hR
    (prime_not_dvd_pred_power p one hp (le_refl _)) src inv
    data.andE₁ data.andE₂.andE₁ data.andE₂.andE₂
  ipra_rw [eq] using [subst_degreeDivisible]
  exact degree_divisible_dilation _ _ _ _ _ _ hp (le_add_right d d)

theorem square_euler_product_divisible (φ ψ : PTm 2) (p F R S d L A H J r t x y Z g V W U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (src : Γ ⊢[PRAAx] wordUnitSeries (pw p (d+d)) F R S d L A)
    (inv : Γ ⊢[PRAAx] wordUnitSeries (pw p (d+d)) F R S d L H)
    (maps : Γ ⊢[PRAAx] splitCoeffMap φ ψ (pw p (d+d)) F R S J r t x y)
    (hg : Γ ⊢[PRAAx] neg (dvd p g)) (res : Γ ⊢[PRAAx] inverseNormResidue p (d+d) J r t Z g V)
    (tests : Γ ⊢[PRAAx] eulerMatch p (d+d) J r t d L two (coeffLift p (d+d) J r t Z) g W
      (jetMap φ (wordLength d L) x A)
      (jetMap φ (wordLength d L) x H) U) :
    Γ ⊢[PRAAx] degreeDivisible p F d L (jetMul (pw p (d+d)) F R S (wordLength d L) A H) := by
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hom := maps.andE₂.andE₂.andE₁
  have pair := maps.andE₂.andE₂.andE₂
  have Y := word_unit_series_map φ _ _ _ _ _ _ _ _ _ _ _ _ hom src
  have H := word_unit_series_map φ _ _ _ _ _ _ _ _ _ _ _ _ hom inv
  have data := square_euler_test p (d+d) J r t d L Z g V W _ _ U hp hk maps.andE₁ maps.andE₂.andE₁
    hg res Y H tests
  have ext := dilation_of_euler_twist p J r t d L _ _ _ _ W _ hp hd maps.andE₁ maps.andE₂.andE₁
    (prime_not_dvd_pred_power _ _ hp Common.one_le_two) Y H
    data.andE₁ data.andE₂.andE₁ data.andE₂.andE₂
  have eq := word_dilation_descent_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (le_trans Common.one_le_two hq) pair.andE₁ pair.andE₂
    ((jet_map_mul φ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ext)
  ipra_rw [eq] using [subst_degreeDivisible]
  exact degree_divisible_dilation _ _ _ _ _ _ hp (le_add_right d d)

#print axioms prime_euler_product_divisible
#print axioms square_euler_product_divisible

end LeanProofs.IPRA.Algebra.FiniteSeries
