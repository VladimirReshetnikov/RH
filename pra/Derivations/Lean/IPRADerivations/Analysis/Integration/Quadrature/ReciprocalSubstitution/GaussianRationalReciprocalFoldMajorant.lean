import IPRADerivations.Analysis.Integration.Quadrature.ReciprocalSubstitution.GaussianRationalReciprocalScaledPartition
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFiniteSumReversal
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalAxisMajorant

/-! Real-axis majorants on the reciprocal partition bound the original
complex fold. The fine detector fold supplies the majorant's total
bound through the checked local block comparison. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalReciprocalFoldMajorant

open_ipra
open GaussianEulerDecayOrder (fraction_embedding)
open GaussianPartitionedFiniteSumDistance (blockAgreement)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalAxisMajorant (rows)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFiniteSumReversal (reverseBody sum_reverse)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalReciprocalCells (imageWidth)
open GaussianRationalReciprocalComparison (weightedData weightedBody weighted_at)
open GaussianRationalReciprocalLattice (cut data mesh timeIndex lattice_positive)
open GaussianRationalReciprocalScaledPartition (scaledMesh scaledIntegral scaled_reciprocal_partition_comparison)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open RationalGaussianEmbedding (embed embed_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledWeightedData (P V A N y : PTm n) : PTm n :=
  pairT (fraction one P) (weightedData V A N y)

def scaledWeightedBody (g : PTm 2) : PTm 2 := multiplyBody (weightedBody g)

/-- Read the actual majorant row with the exact conductor-scaled
reciprocal width, in the same order as the reversed original samples. -/
theorem scaled_weighted_at (g : PTm 2) (P V A N y i : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] inst2 (scaledWeightedBody g) i (scaledWeightedData P V A N y) ≐
      qmul (inst2 g i y)
        (embed (RationalArithmetic.multiply (GaussianEuclideanDistanceName.fraction one P)
          (imageWidth V (timeIndex A N (succ i)) (timeIndex A N i)))) := by
  let w := fraction one P
  let r := inst2 g i y
  let m := imageWidth V (timeIndex A N (succ i)) (timeIndex A N i)
  let s := embed m
  have row := (multiply_body_at (Γ := Γ) (weightedBody g) w i (weightedData V A N y)).eqTrans
    (qmul_congr (.eqRefl w) (weighted_at g V A N y i))
  have flip : Γ ⊢[PRAAx] qmul w (qmul r s) ≐ qmul r (qmul w s) :=
    (qmul_associative w r s).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative w r) (.eqRefl s)).eqTrans (qmul_associative r w s))
  exact row.eqTrans (flip.eqTrans (qmul_congr (.eqRefl r)
    ((qmul_congr (fraction_embedding one P hP).eqSymm (.eqRefl s)).eqTrans (embed_multiply _ _).eqSymm)))

theorem scaled_majorant_bound (f g : PTm 2) (P V A N x y L H : PTm n)
    (hH : Γ ⊢[PRAAx] le one H)
    (major : Γ ⊢[PRAAx] rows (reverseBody f) (scaledWeightedBody g) N
      (GaussianRationalFiniteSumReversal.data N x) (scaledWeightedData P V A N y))
    (bound : Γ ⊢[PRAAx] bounded (scaledIntegral g P V A N y) L H) :
    Γ ⊢[PRAAx] bounded (sum f N x) L H := by
  have read := (sum_multiply (Γ := Γ) (weightedBody g) (fraction one P) N (weightedData V A N y)).eqSymm
  have lifted := bound_congr read (.eqRefl _) (.eqRefl _) bound
  have upper := GaussianRationalAxisMajorant.sum_bound _ _ N _ _ L H hH major lifted
  exact bound_congr (sum_reverse f N x) (.eqRefl _) (.eqRefl _) upper

/-- Transfer an actual fine-grid bound through the reciprocal partition
and the original finite series reversal. -/
theorem original_fold_bound (f fine g : PTm 2) (P V A N J x z y E D L H : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hA : Γ ⊢[PRAAx] le one A)
    (hJ : Γ ⊢[PRAAx] le one J) (hD : Γ ⊢[PRAAx] le one D) (hH : Γ ⊢[PRAAx] le one H)
    (major : Γ ⊢[PRAAx] rows (reverseBody f) (scaledWeightedBody g) N
      (GaussianRationalFiniteSumReversal.data N x) (scaledWeightedData P V A N y))
    (localError : Γ ⊢[PRAAx] blockAgreement cut fine g N (data V A N J) z y E D) :
    let M := scaledMesh P V A N J
    let B := ap2 cut N (data V A N J)
    (Γ ⊢[PRAAx] bounded (qmul (fraction one M) (sum fine B z)) L H) →
    (Γ ⊢[PRAAx] bounded (sum f N x) ((B*E)*H+L*(M*D)) ((M*D)*H)) := by
  intro M B fineBound
  let a := qmul (fraction one M) (sum fine B z)
  let b := scaledIntegral g P V A N y
  have hM : Γ ⊢[PRAAx] le one M := positive_product P _ hP (lattice_positive V A N J hJ)
  have hMD := positive_product _ _ hM hD
  have compare := scaled_reciprocal_partition_comparison fine g P V A N J z y E D hP hA hJ hD localError
  have reflected := GaussianReconstructionRoots.norm_from_distance b a (B*E) (M*D) L H hMD hH
    (distance_symmetric a b (B*E) (M*D) hMD compare) fineBound
  exact scaled_majorant_bound f g P V A N x y _ _ (positive_product _ _ hMD hH) major reflected

#print axioms scaled_weighted_at
#print axioms original_fold_bound

end LeanProofs.IPRA.Analysis.GaussianRationalReciprocalFoldMajorant
