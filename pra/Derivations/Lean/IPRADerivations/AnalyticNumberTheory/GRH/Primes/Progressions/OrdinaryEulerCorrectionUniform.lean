import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryEulerPrimeCutoff
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! Pay separately for the factorial logarithm, its quadratic linearization
error, and the change to the common first-power Euler observation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryEulerCorrectionUniform

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (qadd qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalPowerDifference (distance_refl_zero)
open MetricTactics (bounded_of_distance_zero distance_zero_of_bounded)
open CharacterRootPhaseCutoffs (productBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def correctionBudget : PTm n := (num 125+num 73903)+two*(productBudget+two)

private theorem paid_log_pair (w f N r s : PTm n)
    (hN : Γ ⊢[PRAAx] le N (unit s))
    (h : Γ ⊢[PRAAx] bounded (qadd w f)
      (num 48*unit s+(num 72+num 5*N)*unit r) (unit r*unit s)) :
    Γ ⊢[PRAAx] bounded (qadd w f) (num 125) one := by
  let V := unit r
  let U := unit s
  have left : Γ ⊢[PRAAx] le (num 48*U) ((num 48*V)*U) := by
    exact mul_le_mul_right U (le_congr (Common.mul_one_right _ ) (.eqRefl _)
      (mul_le_mul_left (num 48) (unit_positive r)))
  have right : Γ ⊢[PRAAx] le (num 72+num 5*N) (num 77*U) := by
    have C := Common.add_le_add (le_congr (Common.mul_one_right (num 72)) (.eqRefl _)
      (mul_le_mul_left (num 72) (unit_positive s))) (mul_le_mul_left (num 5) hN)
    exact le_congr (.eqRefl _) (by ipra_ring) C
  have pay : Γ ⊢[PRAAx] le ((num 48*U+(num 72+num 5*N)*V)*one) (num 125*(V*U)) :=
    le_congr (Common.mul_one_right _).eqSymm
      (show Γ ⊢[PRAAx] (num 48*V)*U+(num 77*U)*V ≐ num 125*(V*U) by ipra_ring)
      (Common.add_le_add left (mul_le_mul_right V right))
  exact bounded_radius_mono _ _ _ _ _ (RationalAlgebra.positive_product (unit_positive r) (unit_positive s))
    (le_refl one) pay h

private theorem paid_linearization (f l N s : PTm n) (hN : Γ ⊢[PRAAx] le N (unit s))
    (h : Γ ⊢[PRAAx] distanceBounded f l
      (num 8208*num 3*num 3*unit s+num 31*N) (unit s)) :
    Γ ⊢[PRAAx] distanceBounded f l (num 73903) one := by
  have step := Common.add_le_add (le_refl (num 8208*num 3*num 3*unit s)) (mul_le_mul_left (num 31) hN)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive s) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm
      (show Γ ⊢[PRAAx] num 8208*num 3*num 3*unit s+num 31*unit s ≐ num 73903*unit s by ipra_ring) step) h

private theorem paid_retiming (l p M u : PTm n) (hM : Γ ⊢[PRAAx] le M (unit u))
    (h : Γ ⊢[PRAAx] distanceBounded l p (M*(two*(productBudget+two))) (unit u)) :
    Γ ⊢[PRAAx] distanceBounded l p (two*(productBudget+two)) one := by
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive u) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (mul_comm _ _) (mul_le_mul_right _ hM)) h

/-- A uniform natural bound for the sum of the original logarithm and
its corresponding real character correction at the shared clocks. -/
theorem correction_pair_bounded (w f l p N M r s u : PTm n)
    (hN : Γ ⊢[PRAAx] le N (unit s)) (hM : Γ ⊢[PRAAx] le M (unit u))
    (hlog : Γ ⊢[PRAAx] bounded (qadd w f)
      (num 48*unit s+(num 72+num 5*N)*unit r) (unit r*unit s))
    (hlinear : Γ ⊢[PRAAx] distanceBounded f l
      (num 8208*num 3*num 3*unit s+num 31*N) (unit s))
    (hprime : Γ ⊢[PRAAx] distanceBounded l p (M*(two*(productBudget+two))) (unit u)) :
    Γ ⊢[PRAAx] bounded (qadd w p) correctionBudget one := by
  let C : PTm n := two*(productBudget+two)
  have block := distance_zero_of_bounded (le_refl one) (paid_log_pair w f N r s hN hlog)
  have linear := paid_linearization f l N s hN hlinear
  have prime := paid_retiming l p M u hM hprime
  have cut := distance_triangle_same _ _ _ _ _ _ (le_refl one) linear prime
  have translated := GaussianNameArithmetic.sum_distance w w f p zero (num 73903+C) one (le_refl one)
    (distance_refl_zero w one (le_refl one)) cut
  have near := distance_symmetric _ _ _ _ (le_refl one)
    (distance_congr (.eqRefl _) (.eqRefl _) (zero_add _) (.eqRefl _) translated)
  exact bounded_of_distance_zero (le_refl one)
    (distance_congr (.eqRefl _) (.eqRefl _) (show Γ ⊢[PRAAx] (num 73903+C)+num 125 ≐ correctionBudget by
      dsimp only [correctionBudget, C]; ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ (le_refl one) near block))

#print axioms correction_pair_bounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryEulerCorrectionUniform
