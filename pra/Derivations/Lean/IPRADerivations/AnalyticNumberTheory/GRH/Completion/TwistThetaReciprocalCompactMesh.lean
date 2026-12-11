import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalCellDominance
import IPRADerivations.Analysis.Integration.Quadrature.ReciprocalSubstitution.GaussianRationalReciprocalScaledPartition

/-! On a compact reflected time interval the physical reciprocal mesh
is fine with a uniform bound in the original mesh denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalCompactMesh

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_order fraction_represents)
open GaussianEulerDecayOrder (fraction_embedding)
open GaussianPartitionedFiniteSum (cut_step)
open GaussianPartitionedFiniteSumDistance (blockLength)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (comparison_to_cleared)
open GaussianRationalReciprocalLattice (cut data firstAddress timeIndex lattice_positive lattice_cuts_increasing)
open GaussianRationalReciprocalScaledPartition (scaledMesh scaled_lattice_node scaled_lattice_cell_width)
open RationalGaussianEmbedding (embed rational_equal_of_embed)
open RationalGaussianRealPart (embed_congr)
open RationalArgmin (rationalLE rationalLE_congr rationalEq eq_le transitive)
open RationalNonnegativePowers (fraction_congr)
open TwistThetaReciprocalCellDominance (reflectedWidth width_rescale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- If the upper reflected endpoint is at most J, an original unit
cell maps to a physical reciprocal interval of width at most J²·P/V.
The detector uses J=16. -/
theorem unit_width_le (P V a J : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) (ha : Γ ⊢[PRAAx] le one a)
    (inside : Γ ⊢[PRAAx] le V (J*(P*a))) :
    Γ ⊢[PRAAx] rationalLE (reflectedWidth P V a (succ a)) (fraction ((J*J)*P) V) := by
  let b := succ a
  have hb : Γ ⊢[PRAAx] le one b := Common.one_le_succ a
  have hD : Γ ⊢[PRAAx] le one (P*(a*b)) := by ipra_pos with [hP, ha, hb]
  have step : Γ ⊢[PRAAx] monus b a ≐ one :=
    (congrMonus (succ_eq_add_one a) (.eqRefl a)).eqTrans (add_monus' one a)
  have read : Γ ⊢[PRAAx] reflectedWidth P V a b ≐ fraction V (P*(a*b)) :=
    fraction_congr ((congrMul (.eqRefl _) step).eqTrans (Common.mul_one_right V)) (.eqRefl _)
  have extend : Γ ⊢[PRAAx] le ((J*(P*a))*(J*(P*a))) (((J*J)*P)*(P*(a*b))) :=
    le_congr (by ipra_ring) (by dsimp only [b]; ipra_ring)
      (mul_le_mul_left ((J*J)*(P*P)*a) (le_succ_self a))
  exact rationalLE_congr read.eqSymm (.eqRefl _)
    (fraction_order _ _ _ _ hD hV (le_trans (Common.mul_le_mul inside inside) extend))

/-- A single computable lower bound on the original mesh denominator
pays any requested integer multiple of the physical reciprocal width. -/
theorem unit_width_budget (P V a J K : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) (ha : Γ ⊢[PRAAx] le one a)
    (hK : Γ ⊢[PRAAx] le one K) (inside : Γ ⊢[PRAAx] le V (J*(P*a)))
    (mesh : Γ ⊢[PRAAx] le (K*((J*J)*P)) V) :
    Γ ⊢[PRAAx] rationalLE (reflectedWidth P V a (succ a)) (fraction one K) :=
  RationalArgmin.transitive (unit_width_le P V a J hP hV ha inside)
    (fraction_order _ _ _ _ hV hK (le_congr (.eqRefl _) (one_mul _).eqSymm mesh))

/-- The physical cell estimate bounds the actual block length read by
the reciprocal partition program. -/
theorem block_width_paid (P V A N R i J K : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) (hA : Γ ⊢[PRAAx] le one A)
    (hR : Γ ⊢[PRAAx] le one R) (hK : Γ ⊢[PRAAx] le one K) (hi : Γ ⊢[PRAAx] lt i N)
    (inside : Γ ⊢[PRAAx] le V (J*(P*timeIndex A N (succ i)))) (meshPaid : Γ ⊢[PRAAx] le (K*((J*J)*P)) V) :
    Γ ⊢[PRAAx] le (K*blockLength cut i (data V A N R)) (scaledMesh P V A N R) := by
  let a := timeIndex A N (succ i)
  let b := timeIndex A N i
  let C := blockLength cut i (data V A N R)
  let M := scaledMesh P V A N R
  have hM : Γ ⊢[PRAAx] le one M := positive_product P _ hP (lattice_positive V A N R hR)
  have ha : Γ ⊢[PRAAx] le one a := le_trans hA (le_add_right A _)
  have hb : Γ ⊢[PRAAx] le one b := le_trans hA (le_add_right A _)
  have step : Γ ⊢[PRAAx] b ≐ succ a :=
    (congrAdd (.eqRefl A) (Common.monus_succ_of_lt hi)).eqTrans (add_succ A _)
  have read : Γ ⊢[PRAAx] reflectedWidth P V a b ≐ reflectedWidth P V a (succ a) :=
    fraction_congr (congrMul (.eqRefl V) (congrMonus step (.eqRefl a)))
      (congrMul (.eqRefl P) (congrMul (.eqRefl a) step))
  have exactCell : Γ ⊢[PRAAx] embed (fraction C M) ≐ embed (reflectedWidth P V a (succ a)) :=
    (fraction_embedding C M hM).eqTrans
      ((scaled_lattice_cell_width P V A N R i hP hA hi hR).eqTrans
        (embed_congr ((width_rescale P V a b hP ha hb).eqTrans read)))
  have paid := RationalArgmin.transitive
    (RationalArgmin.eq_le (rational_equal_of_embed (fraction C M) (reflectedWidth P V a (succ a)) exactCell))
    (unit_width_budget P V a J K hP hV ha hK inside meshPaid)
  exact le_congr (.eqRefl (K*C)) (one_mul M)
    (comparison_to_cleared _ _ _ _ _ _ (fraction_represents C M hM) (fraction_represents one K hK) paid)

private theorem scalar_node (P V A N R i : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hA : Γ ⊢[PRAAx] le one A) (hR : Γ ⊢[PRAAx] le one R)
    (hi : Γ ⊢[PRAAx] le i N) :
    let M := scaledMesh P V A N R
    let X := firstAddress V A N R+ap2 cut i (data V A N R)
    Γ ⊢[PRAAx] rationalEq (fraction X M) (fraction V (P*timeIndex A N i)) := by
  intro M X
  let b := timeIndex A N i
  have hb : Γ ⊢[PRAAx] le one b := le_trans hA (le_add_right A _)
  have hB := positive_product P b hP hb
  have hM : Γ ⊢[PRAAx] le one M := positive_product P _ hP (lattice_positive V A N R hR)
  exact rational_equal_of_embed _ _ ((fraction_embedding X M hM).eqTrans
    ((scaled_lattice_node P V A N R i hP hA hi hR).eqTrans (fraction_embedding V (P*b) hB).eqSymm))

/-- Compute the literal cross-multiplied time gap between an arbitrary
fine point of a reciprocal block and its coarse left endpoint. The
three outputs are the equality, the paid gap, and the compact cap
used by finite theta variation at separately encoded times. -/
theorem compact_block_coordinates (P V A N R i j J K : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) (hA : Γ ⊢[PRAAx] le one A)
    (hR : Γ ⊢[PRAAx] le one R) (hK : Γ ⊢[PRAAx] le one K) (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] le j (blockLength cut i (data V A N R)))
    (inside : Γ ⊢[PRAAx] le V (J*(P*timeIndex A N (succ i)))) (meshPaid : Γ ⊢[PRAAx] le (K*((J*J)*P)) V) :
    let M := scaledMesh P V A N R
    let B := P*timeIndex A N i
    let X := firstAddress V A N R+ap2 cut i (data V A N R)+j
    let W := j*B
    Γ ⊢[PRAAx] (V*M+W ≐ X*B) ⋏ (le (K*W) (B*M) ⋏ le X (J*M)) := by
  intro M B X W
  let L := blockLength cut i (data V A N R)
  let d := data V A N R
  let O := firstAddress V A N R
  let X₀ := O+ap2 cut i d
  let X₁ := O+ap2 cut (succ i) d
  let C := P*timeIndex A N (succ i)
  have hB : Γ ⊢[PRAAx] le one B := positive_product P _ hP (le_trans hA (le_add_right A _))
  have hC : Γ ⊢[PRAAx] le one C := positive_product P _ hP (le_trans hA (le_add_right A _))
  have hM : Γ ⊢[PRAAx] le one M := positive_product P _ hP (lattice_positive V A N R hR)
  have point := scalar_node P V A N R i hP hA hR (le_of_lt hi)
  have toOld := comparison_to_cleared _ _ _ _ _ _
    (fraction_represents X₀ M hM) (fraction_represents V B hB) (eq_le point)
  have toNew := comparison_to_cleared (fraction V B) (fraction X₀ M) V X₀ B M
    (fraction_represents V B hB) (fraction_represents X₀ M hM) (eq_le point.eqSymm)
  have start : Γ ⊢[PRAAx] V*M ≐ X₀*B :=
    le_antisymm (le_congr (mul_comm _ _) (.eqRefl _) toNew) (le_congr (mul_comm _ _) (.eqRefl _) toOld)
  have positiveGap : Γ ⊢[PRAAx] V*M+W ≐ X*B :=
    (congrAdd start (.eqRefl W)).eqTrans (by dsimp only [X, X₀, O, d, W]; ipra_ring)
  have paid := block_width_paid P V A N R i J K hP hV hA hR hK hi inside meshPaid
  have small : Γ ⊢[PRAAx] le (K*W) (B*M) :=
    le_congr (by dsimp only [W]; ipra_ring) (mul_comm M B)
      (mul_le_mul_right B (le_trans (mul_le_mul_left K hj) paid))
  have maxTime : Γ ⊢[PRAAx] rationalLE (fraction V C) (fraction J one) :=
    fraction_order _ _ _ _ hC (le_refl one) (le_congr (one_mul _).eqSymm (.eqRefl _) inside)
  have upper := scalar_node P V A N R (succ i) hP hA hR hi
  have final := transitive (eq_le upper) maxTime
  have high := comparison_to_cleared _ _ _ _ _ _ (fraction_represents X₁ M hM)
    (fraction_represents J one (le_refl one)) final
  have order := cut_step cut d i (lattice_cuts_increasing V A N R hA)
  have step : Γ ⊢[PRAAx] X₀+L ≐ X₁ := by
    exact (add_assoc O (ap2 cut i d) L).eqTrans (congrAdd (.eqRefl O) (eq_add_of_le order).eqSymm)
  have positions := le_congr (.eqRefl X) step (add_le_add_left X₀ hj)
  exact .andI positiveGap (.andI small (le_trans positions (le_congr (one_mul X₁) (.eqRefl _) high)))

#print axioms unit_width_budget
#print axioms block_width_paid
#print axioms compact_block_coordinates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalCompactMesh
