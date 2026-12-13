import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityScaled

/-! A quantitative four-point transfer for arbitrary Gaussian names and six independently approximated entries. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTransferSix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono
  distance_radius_mono_den norm_from_distance_same)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_fast product_distance
  addF addData add_fast)
open GaussianNameBounds (U sample_bound)
open GaussianNameEquivalence (point_at_later crossEquivalent cross_trans cross_symm cross_diagonal_at)
open GaussianNameRingLaws (multiply_sample_error add_sample_error)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalReciprocal (bounded_product_one)
open GaussianNameRingLaws (negativeF negativeData three)
open TerminalVacuumJacobiSigmaParityMinor (minor minorF)
open TerminalVacuumJacobiSigmaParityBalance (prodF prod leftF lhs balance relation left_name)
open TerminalVacuumJacobiSigmaParityScaled (products rawCost scaled)
open TerminalVacuumJacobiSigmaParityStability (cost subst_cost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def total (f : PR 2) (a b c d e h A B C D E H M : PTm n) :=
  (GaussianNameRingLaws.three+(cost f f a b A B+cost f f c d C D))+(M*M*one+cost f f e h E H)
ipra_subst total [GaussianNameRingLaws.three,subst_cost]

theorem transfer (f : PR 2) (a b c d e h r s t u v w A B C D E H M m : PTm n)
    (ha : Γ ⊢[PRAAx] pointCN f a) (hb : Γ ⊢[PRAAx] pointCN f b)
    (hc : Γ ⊢[PRAAx] pointCN f c) (hd : Γ ⊢[PRAAx] pointCN f d)
    (he : Γ ⊢[PRAAx] pointCN f e) (hh : Γ ⊢[PRAAx] pointCN f h)
    (ra : Γ ⊢[PRAAx] distanceBounded (ap2 f m a) r A (unit m))
    (sb : Γ ⊢[PRAAx] distanceBounded (ap2 f m b) s B (unit m))
    (tc : Γ ⊢[PRAAx] distanceBounded (ap2 f m c) t C (unit m))
    (ud : Γ ⊢[PRAAx] distanceBounded (ap2 f m d) u D (unit m))
    (ve : Γ ⊢[PRAAx] distanceBounded (ap2 f m e) v E (unit m))
    (wh : Γ ⊢[PRAAx] distanceBounded (ap2 f m h) w H (unit m))
    (eq : Γ ⊢[PRAAx] distanceBounded (products r s t u) (qmul v w) (M*M*one) (unit m)) :
    Γ ⊢[PRAAx] distanceBounded (ap2 (leftF f) m (TerminalVacuumJacobiSigmaParityBalance.lhs f a b c d)) (ap2 (TerminalVacuumJacobiSigmaParityBalance.prodF f) m (TerminalVacuumJacobiSigmaParityBalance.prod f e h))
      (total f a b c d e h A B C D E H M) (unit m) := by
  have x := TerminalVacuumJacobiSigmaParityStability.multiply _ _ _ _ _ _ _ _ _ ha hb ra sb
  have y := TerminalVacuumJacobiSigmaParityStability.multiply _ _ _ _ _ _ _ _ _ hc hd tc ud
  have z := TerminalVacuumJacobiSigmaParityStability.multiply _ _ _ _ _ _ _ _ _ he hh ve wh
  have pos := unit_positive (Γ := Γ) m
  have pair := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ pos x y
  have first := distance_triangle_same _ _ _ _ _ _ pos
    (add_sample_error _ _ _ _ m (multiply_fast _ _ _ _ ha hb) (multiply_fast _ _ _ _ hc hd)) pair
  exact distance_triangle_same _ _ _ _ _ _ pos first
    (distance_triangle_same _ _ _ _ _ _ pos eq (distance_symmetric _ _ _ _ pos z))

#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTransferSix
