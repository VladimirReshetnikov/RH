import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussPrecision

/-! Round both coordinates of the sampled character root to
denominator W. The correlation of rounded entries at a and a+b
is within 11/W of the rounded entry at b. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (rootSample rootSample_canonical subst_rootSample)
open GaussianRationalHorner (qmul)
open GaussianRationalConjugation (point point_bound point_distance)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSquareGrid (nearest nearest_distance nearest_bound subst_nearest)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def sample (q W a : PTm n) := rootSample (clock q W) q a
def rounded (q W a : PTm n) := nearest two W (sample q W a)

ipra_subst cost [CharacterCyclicRootMultiplication.cyclicProductBudget,
  CharacterRootWrappedProduct.wrapBudget,CharacterRootPhaseCutoffs.productBudget,
  CharacterRootSeparation.separationDenominator,CharacterRootQuarterSeparation.halfTurnDenominator,
  CharacterRootQuarterFactors.separationFactor]
ipra_subst bits [CharacterRootSeparation.separationPrecision,GaussianRootSchedule.subst_binaryLength,
  CharacterRootQuarterProduct.fourthPowerBudget,CharacterRootComplement.complementProductBudget,
  CharacterRootPhaseCutoffs.productBudget,CharacterRootQuarterSeparation.halfTurnDenominator,
  CharacterRootQuarterFactors.separationFactor,subst_cost]
ipra_subst clock [CharacterRootPhaseCutoffs.subst_phasePrecisionFloor,subst_bits]
ipra_subst sample [subst_clock,subst_rootSample]
ipra_subst rounded [subst_nearest,subst_sample]

theorem close (q W a : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hw : Γ ⊢[PRAAx] le one W) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] distanceBounded (sample q W a) (rounded q W a) one W :=
  nearest_distance _ _ _ hw (cap q W a hq ha)

private theorem associate (a b : PTm n) :
    Γ ⊢[PRAAx] qmul (point a) (qmul a b) ≐ qmul b (qmul a (point a)) :=
  (qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_congr (.eqRefl _) (qmul_commutative _ _)))

theorem correlation (q W a b : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hw : Γ ⊢[PRAAx] le one W) (ha : Γ ⊢[PRAAx] lt a q) (hb : Γ ⊢[PRAAx] lt b q) :
    Γ ⊢[PRAAx] distanceBounded (qmul (point (sample q W a)) (sample q W (rem (a+b) q)))
      (sample q W b) (num 4) W := by
  have e := distance_mul_left_one hw (point_bound _ _ _ (le_refl _) (cap q W a hq ha))
    (distance_symmetric _ _ _ _ hw (multiply q W a b hq hw ha hb))
  have v := distance_mul_left_one hw (cap q W b hq hb) (norm q W a hq hw ha)
  have u := distance_congr (associate _ _).eqSymm (qmul_one_right _ (rootSample_canonical _ _ _))
    (.eqRefl _) (.eqRefl _) v
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hw e u)

theorem rounded_correlation (q W a b : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hw : Γ ⊢[PRAAx] le one W) (ha : Γ ⊢[PRAAx] lt a q) (hb : Γ ⊢[PRAAx] lt b q) :
    Γ ⊢[PRAAx] distanceBounded (qmul (point (rounded q W a)) (rounded q W (rem (a+b) q)))
      (rounded q W b) (num 11) W := by
  have hc : Γ ⊢[PRAAx] lt (rem (a+b) q) q := (div_mod_at (Common.pos_of_one_le hq)).andE₂
  have dt := GaussianNameArithmetic.product_distance _ _ _ _ _ _ _ _ _ hw
    (point_distance _ _ _ _ hw (distance_symmetric _ _ _ _ hw (close q W a hq hw ha)))
    (distance_symmetric _ _ _ _ hw (close q W _ hq hw hc))
    (nearest_bound _ _ _ hw (cap _ _ _ hq hc))
    (point_bound _ _ _ (le_refl _) (cap _ _ _ hq ha))
  have b' := distance_triangle_same _ _ _ _ _ _ hw (correlation q W a b hq hw ha hb)
    (close q W b hq hw hb)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hw dt b')

#print axioms rounded_correlation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTable
