import IPRADerivations.Algebra.FiniteSeries.EulerProductDivisibility
import IPRADerivations.Algebra.FiniteSeries.SlopeMatch
import IPRADerivations.Algebra.FiniteSeries.TwistSubstitution
import IPRADerivations.Algebra.FiniteSeries.CoordinateScalarMap
import IPRADerivations.Algebra.FiniteSeries.VariableDivisibility

/-! # Reflect the quadratic Euler test back to a univariate series

Evaluate the input and its correction at a single word variable.
The twist is checked after a split extension, while the logarithmic
derivatives and the product identity are supplied over the base.
Reading the pure powers of the variable gives divisibility at each
univariate index. -/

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

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [UnitReduction] {n : ℕ} {Γ : List (Fm PTm n)}

theorem square_twist_index (φ ψ : PTm 2) (p F R S d J r t x y Z g V Y C A H U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (maps : Γ ⊢[PRAAx] splitCoeffMap φ ψ (pw p (d+d)) F R S J r t x y)
    (hg : Γ ⊢[PRAAx] neg (dvd p g)) (res : Γ ⊢[PRAAx] inverseNormResidue p (d+d) J r t Z g V)
    (twist : Γ ⊢[PRAAx] integralTwist p (d+d) J r t d two (coeffLift p (d+d) J r t Z) g
      (jetMap φ (succ d) x Y)) :
    let q := pw p (d+d)
    let N := wordLength d one
    let B := wordVariable q F R S d one zero
    let E := evalJet q F R S d N B
    (Γ ⊢[PRAAx] jetMul q F R S (succ d) Y (jetUnit q F R S (succ d)) ≐ Y) →
    (Γ ⊢[PRAAx] entry Y zero ≐ coeffUnit q F R S) →
    (Γ ⊢[PRAAx] jetScale q F (succ d) one C ≐ C) →
    (Γ ⊢[PRAAx] E Y ≐ A) →
    (Γ ⊢[PRAAx] E C ≐ jetMul q F R S N A H) →
    (Γ ⊢[PRAAx] wordUnitSeries q F R S d one A) →
    (Γ ⊢[PRAAx] wordUnitSeries q F R S d one H) →
    (Γ ⊢[PRAAx] projectedSlopes q F R S d one (pred (pw p two)) (succ p) A H U) →
    (Γ ⊢[PRAAx] indexDivisible p F (succ d) C) := by
  intro q N B E fixed init norm src product unit inv slopes
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
  have pos := le_trans Common.one_le_two hq
  have letter := word_variable_linear q F R S d one zero (Γ := Γ) (le_refl one)
  have hom := maps.andE₂.andE₂.andE₁
  have scal := hom_nat_scale_of_coeff_hom φ _ _ _ _ _ _ _ _ _ pos pos hom
  have moved := projected_slopes_map φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom scal slopes
  have rel := mapped_relation_of_integral_twist φ p (d+d) F R S J r t x d one two _ g Y B A
    hp hq maps.andE₁ maps.andE₂.andE₁ hom fixed init letter.andE₁ letter.andE₂ src twist
  have tests := euler_match_of_slopes _ _ _ _ _ _ _ _ _ _ _ _ _ _ rel moved
  have div := square_euler_product_divisible φ ψ p F R S d one A H J r t x y Z g V _ _
    hp hd unit inv maps hg res tests
  refine index_divisible_of_variable q F R S p d one zero C hq hF hR (le_refl one) norm ?_
  ipra_rw [product] using [subst_degreeDivisible]
  exact div

#print axioms square_twist_index

end LeanProofs.IPRA.Algebra.FiniteSeries
