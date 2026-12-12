import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShiftedSeed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourControl

/-! Weight a polynomial window at a fixed cost independent of its degree.
The same bound on the quadratic weight covers both the contour disks
and the auxiliary disk to the right of the starting point. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourWindowWeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinitePolePilotChain (diskCap)
open ChartDictionaryAffine (centreCap centre_cap_at centre_cap_of_disk)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open RHContourControl (caps meshCap columnCap diskBound automatic)
open RHContourShiftedSeed (rightCentre)
open RHContourWindowCosts (baseCap base_bound radius disk_cap)
open WeightedContourNode (windowTable window_table_evaluation)
open WeightedContourTables (weightTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (J H f r0 : PTm n) := one + diskBound J H (weightTable f r0)

ipra_subst cost

theorem cost_positive (J H f r0 : PTm n) : Γ ⊢[PRAAx] le one (cost J H f r0) :=
  le_add_right _ _

/-- The shifted disk still fits in the disk used to bound the fixed
degree tables. Applies both to the weight and to the linear correction. -/
theorem right_disk_of_cap (J H S P B : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (bound : Γ ⊢[PRAAx] diskCap P (two*radius J H+one) one B one) :
    Γ ⊢[PRAAx] centreCap P (rightCentre J S) one (two*S) B one := by
  have h8 : Γ ⊢[PRAAx] le one (num 8*S) := by ipra_pos with [hS]
  have base := base_bound (Γ := Γ) J one two zero (le_refl _)
  have d := bounded_radius_mono _ _ _ one one h8 (le_refl _)
    (by ipra_le! with [h8]) (radius_bounded one (num 8*S) h8)
  have c := bounded_sum_same _ _ _ _ _ (le_refl _) base d
  have fit : Γ ⊢[PRAAx] le (baseCap J one two zero+one+one) (two*radius J H+one) := by
    ipra_le! using [baseCap,radius]
  have cap : Γ ⊢[PRAAx] centreCap P (rightCentre J S) one one B one :=
    centre_cap_of_disk P _ _ _ _ _ _ _ (le_refl _) c fit bound
  unfold centreCap
  ipra_enter [hv] with [hS,cap]
  exact centre_cap_at _ _ _ _ _ _ _ cap (bounded_radius_mono _ _ _ _ _
    (Common.one_le_mul _ _ Common.one_le_two hS) (le_refl _) (by ipra_le! with [hS]) hv)

theorem right_disk (J H S P : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] centreCap P (rightCentre J S) one (two*S) (diskBound J H P) one :=
  right_disk_of_cap J H S P _ hS (disk_cap _ _ (le_add_left _ _))

theorem product_cap (Pw d f r0 c S B W : PTm n)
    (hP : Γ ⊢[PRAAx] length Pw ≐ succ d)
    (plain : Γ ⊢[PRAAx] centreCap Pw c one (two*S) B one)
    (weight : Γ ⊢[PRAAx] centreCap (weightTable f r0) c one (two*S) W one) :
    Γ ⊢[PRAAx] centreCap (windowTable Pw d f r0) c one (two*S) (B*(one+W)) one := by
  unfold centreCap
  ipra_enter [hv] with [hP,plain,weight]
  have a := centre_cap_at _ _ _ _ _ _ _ plain hv
  have b := centre_cap_at _ _ _ _ _ _ _ weight hv
  exact bound_congr (window_table_evaluation _ _ _ _ _ hP).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one_right (le_refl _) a
      (bounded_radius_mono _ _ _ _ _ (le_refl _) (le_refl _) (by ipra_le!) b))

theorem right_cap (J H S Pw d f r0 B : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hP : Γ ⊢[PRAAx] length Pw ≐ succ d)
    (plain : Γ ⊢[PRAAx] centreCap Pw (rightCentre J S) one (two*S) B one) :
    Γ ⊢[PRAAx] centreCap (windowTable Pw d f r0) (rightCentre J S) one (two*S)
      (B*cost J H f r0) one :=
  product_cap _ _ _ _ _ _ _ _ hP plain (right_disk J H S _ hS)

theorem contour_caps (J S X U H Pw d f r0 B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le X (two*S)) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hP : Γ ⊢[PRAAx] length Pw ≐ succ d)
    (plain : Γ ⊢[PRAAx] caps J S X U Pw S B) :
    Γ ⊢[PRAAx] caps J S X U (windowTable Pw d f r0) S (B*cost J H f r0) := by
  have weight := automatic J S X U H (weightTable f r0) S hS hX hU hS
  unfold caps
  ipra_enter [hA] with [hP,plain,weight]
  ipra_specialize plain at (var 0) as p with [hA] using [caps]
  ipra_specialize weight at (var 0) as w with [hA] using [caps]
  unfold meshCap
  ipra_enter [hon] with [hP,p,w]
  ipra_specialize p at (var 1) as c using [meshCap]
  ipra_specialize w at (var 1) as v using [meshCap]
  ipra_specialize c at (var 0) as plain with [hon] using [columnCap]
  ipra_specialize v at (var 0) as weight with [hon] using [columnCap]
  exact product_cap _ _ _ _ _ _ _ _ hP plain weight

#print axioms right_disk
#print axioms right_cap
#print axioms contour_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourWindowWeight
