import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.AdditiveCycleCancellation
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.RootUnitReserve
import IPRADerivations.Analysis.RationalArithmetic.Grids.GaussianRationalSquareGrid

/-! A single character-root precision for all residues at one
conductor. It bounds multiplication, squared norms and nontrivial
additive cycles on the same mesh used by the local table. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded distanceBounded qnormSq)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalConjugation (point)
open GaussianRationalReciprocal (qone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (productBudget phasePrecisionFloor)
open CharacterCyclicRootMultiplication (cyclicProductBudget cyclic_root_product)
open CharacterRootUnitReserve (root_norm_square_distance root_sample_unit_reserve)
open CharacterAdditiveCycleCancellation (additiveCycle nonidentity_additive_cycle_bound)
open CharacterRootSeparation (separationPrecision separationDenominator)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (q : PTm n) := cyclicProductBudget+productBudget+cyclicProductBudget*separationDenominator q
def bits (q W : PTm n) := separationPrecision q+binaryLength (cost q*W)
def clock (q W : PTm n) := num 552+phasePrecisionFloor (bits q W)

theorem paid (q W : PTm n) : Γ ⊢[PRAAx] le (cost q*W) (unit (bits q W)) :=
  le_trans (binary_length_correct _).andE₁ (pw_le_pw_exp Common.one_le_two (le_add_left _ _))

theorem floor (q W : PTm n) :
    Γ ⊢[PRAAx] le (phasePrecisionFloor (bits q W)) (clock q W) := le_add_left _ _

theorem cap (q W a : PTm n) (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] bounded (rootSample (clock q W) q a) two one :=
  GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _
    (Common.one_le_succ (num 63)) (le_refl _) (by ipra_le!)
    (root_sample_unit_reserve _ _ _ hq (le_of_lt ha) (le_add_right _ _))

theorem multiply (q W a b : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hw : Γ ⊢[PRAAx] le one W) (ha : Γ ⊢[PRAAx] lt a q) (hb : Γ ⊢[PRAAx] lt b q) :
    Γ ⊢[PRAAx] let p := clock q W
      distanceBounded (qmul (rootSample p q a) (rootSample p q b))
        (rootSample p q (rem (a+b) q)) one W := by
  refine distance_radius_mono _ _ _ _ _ _ (unit_positive _) hw ?_
    (cyclic_root_product _ _ _ _ _ hq ha hb (floor q W))
  exact le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans (mul_le_mul_right W
    (le_trans (le_add_right _ _) (le_add_right _ _))) (paid q W))

theorem norm (q W a : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hw : Γ ⊢[PRAAx] le one W) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] let z := rootSample (clock q W) q a
      distanceBounded (qmul z (point z)) qone one W := by
  refine distance_congr (GaussianExponentialRealPart.conjugate_product _).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
  refine distance_radius_mono _ _ _ _ _ _ (unit_positive _) hw ?_
    (root_norm_square_distance _ _ _ _ hq (le_of_lt ha) (floor q W))
  exact le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans (mul_le_mul_right W
    (le_trans (le_add_left _ _) (le_add_right _ _))) (paid q W))

theorem cycle (q W k : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hw : Γ ⊢[PRAAx] le one W)
    (hk : Γ ⊢[PRAAx] le one (rem k q)) :
    Γ ⊢[PRAAx] bounded (additiveCycle (clock q W) q k) q W := by
  refine GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (unit_positive _) hw ?_
    (nonidentity_additive_cycle_bound _ _ _ _ hq hk (le_add_right _ _) (floor q W))
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left q
    (le_trans (mul_le_mul_right W (le_add_left _ _)) (paid q W)))

#print axioms cap
#print axioms multiply
#print axioms norm
#print axioms cycle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable
