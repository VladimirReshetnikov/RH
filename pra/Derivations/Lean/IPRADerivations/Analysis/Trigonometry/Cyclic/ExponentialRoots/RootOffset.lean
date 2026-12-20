import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.CyclicRootMultiplication
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.RootUnitReserve
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModArith

/-! A conjugate product of two sampled cyclic roots approximates the
sample at the difference of their frequencies. The estimate holds for
every label, including nonunits. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterCyclicRootMultiplication (cyclic_root_product cyclicProductBudget)
open CharacterRootObservation (rootSample rootSample_canonical)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open CharacterRootUnitReserve (root_norm_square_distance)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialRealPart (conjugate_product)
open GaussianRationalConjugation (point point_bound)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q : PTm n}

def offset (q i j : PTm n) := i+pred q*j
ipra_subst offset

theorem offset_wrap (i j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (offset q i j+j) q ≐ rem i q := by
  have v := Common.pos_of_one_le hq
  refine (congrAp2 remF ?_ (.eqRefl q)).eqTrans (rem_add_mul' (q:=j) v)
  unfold offset
  ipra_rw [v, pred_succ]
  ipra_ring

theorem offset_label (i j r : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (rem (offset q i j*r) q+rem (j*r) q) q ≐ rem (i*r) q := by
  refine (rem_add_rems _ _ (Common.pos_of_one_le hq)).eqSymm.eqTrans ?_
  refine (congrAp2 remF ?_ (.eqRefl q)).eqTrans (offset_wrap (i*r) (j*r) hq)
  unfold offset
  ipra_ring

def pairBound : PTm n := pw (num 3) (num 8)
def pairCost : PTm n := pairBound*cyclicProductBudget + pairBound*productBudget

theorem sampled_offset (i j a t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (point (rootSample p q (rem (j*a) q))) (rootSample p q (rem (i*a) q)))
      (rootSample p q (rem (offset q i j*a) q)) pairCost (unit t) := by
  let X := rootSample p q (rem (offset q i j*a) q)
  let Y := rootSample p q (rem (j*a) q)
  let Z := rootSample p q (rem (i*a) q)
  let W := point Y
  have hu := unit_positive (Γ := Γ) t
  have h (l : PTm n) : Γ ⊢[PRAAx] lt (rem (l*a) q) q :=
    (div_mod_at (x := l*a) (Common.pos_of_one_le hq)).andE₂
  have bound (l : PTm n) : Γ ⊢[PRAAx] bounded (rootSample p q (rem (l*a) q)) pairBound one :=
    root_sample_bounded p q _ hq (le_of_lt (h l))
  have eq : Γ ⊢[PRAAx] rootSample p q (rem (rem (offset q i j*a) q+rem (j*a) q) q) ≐ rootSample p q (rem (i*a) q) := by
    ipra_rw [offset_label i j a hq]
  have mul : Γ ⊢[PRAAx] distanceBounded (qmul X Y) Z cyclicProductBudget (unit t) :=
    distance_congr (.eqRefl _) eq (.eqRefl _) (.eqRefl _)
      (cyclic_root_product p q _ _ t hq (h (offset q i j)) (h j) late)
  have first := distance_mul_left_one hu (point_bound Y pairBound one (le_refl one) (bound j))
    (distance_symmetric _ _ _ _ hu mul)
  have norm := distance_congr (conjugate_product Y).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (root_norm_square_distance p q _ t hq (le_of_lt (h j)) late)
  have second := distance_mul_left_one hu (bound (offset q i j)) norm
  have join : Γ ⊢[PRAAx] qmul X (qmul Y W) ≐ qmul W (qmul X Y) :=
    (qmul_associative X Y W).eqSymm.eqTrans (qmul_commutative _ _)
  exact distance_triangle_same _ _ _ _ _ _ hu first
    (distance_congr join (qmul_one_right X (rootSample_canonical _ _ _)) (.eqRefl _) (.eqRefl _) second)

#print axioms sampled_offset

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
