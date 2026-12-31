import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference

/-! # Gaussian approximations with an absolute bound on the reference

A pair carries the error in units of 1/R and the size bound for
the second argument. Products and finite sums propagate both. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den norm_from_distance_same)
open GaussianRationalFiniteSum renaming sum → gsum
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalPowerDifference (product_difference bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product_one bounded_product_one_left bounded_product_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def approx (x y E B R : PTm n) := distanceBounded x y E R ⋏ bounded y B one
def error (E F B C : PTm n) := E*(F+C)+B*F

ipra_subst approx
ipra_subst error

theorem transport {x y x' y' E B R : PTm n} (a : Γ ⊢[PRAAx] x' ≐ x)
    (b : Γ ⊢[PRAAx] y' ≐ y) (h : Γ ⊢[PRAAx] approx x y E B R) :
    Γ ⊢[PRAAx] approx x' y' E B R :=
  .andI (distance_congr a.eqSymm b.eqSymm (.eqRefl _) (.eqRefl _) h.andE₁)
    (bound_congr b.eqSymm (.eqRefl _) (.eqRefl _) h.andE₂)

theorem multiply {x y u v E F B C R : PTm n} (hR : Γ ⊢[PRAAx] le one R)
    (a : Γ ⊢[PRAAx] approx x y E B R) (b : Γ ⊢[PRAAx] approx u v F C R) :
    Γ ⊢[PRAAx] approx (qmul x u) (qmul y v) (error E F B C) (B*C) R := by
  have t := norm_from_distance_same (le_refl one)
    (distance_radius_mono_den (le_refl one) hR b.andE₁) b.andE₂
  exact .andI (bound_congr (product_difference _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_sum_same _ _ _ _ _ hR (bounded_product_one_right hR a.andE₁ t)
      (bounded_product_one_left hR a.andE₂ b.andE₁))) (bounded_product_one a.andE₂ b.andE₂)

theorem accumulate (f g : PTm 2) (x y k E B R : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      approx (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))
        (Syn.shift E) (Syn.shift B) (Syn.shift R))) :
    Γ ⊢[PRAAx] approx (gsum f k x) (gsum g k y) (k*E) (k*B) R := by
  refine .andI ?_ ?_
  · ipra_qsum_dist E R [hi] with [hR]
    exact (h.allOpen.wk.impE hi).andE₁
  · ipra_qsum_bound B one [hi]
    exact (h.allOpen.wk.impE hi).andE₂

#print axioms transport
#print axioms multiply
#print axioms accumulate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorProjection
