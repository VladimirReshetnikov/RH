import IPRADerivations.Analysis.Integration.Quadrature.ReciprocalSubstitution.GaussianRationalReciprocalComparison
import IPRADerivations.Analysis.Euler.Integration.Decay.Damping.GaussianEulerDampedTimeRate

/-! A common denominator multiplied by P reads the same reciprocal
partition in the coordinate V/(P·a). Every integer address is
unchanged, and the global comparison error scales by 1/P. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalReciprocalScaledPartition

open_ipra
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEulerDampedTimeRate (fraction_product)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerDecayOrder (fraction_embedding)
open GaussianPartitionedFiniteSumDistance (blockLength blockAgreement)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalReciprocalCells (imageWidth)
open GaussianRationalReciprocalComparison (integral reciprocal_partition_comparison)
open GaussianRationalReciprocalLattice (cut data firstAddress mesh timeIndex lattice_positive lattice_node lattice_cell_width)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open RationalGaussianEmbedding (embed embed_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledMesh (P V A N J : PTm n) : PTm n := P*mesh V A N J

def scaledIntegral (g : PTm 2) (P V A N y : PTm n) : PTm n :=
  qmul (fraction one P) (integral g V A N y)

private theorem divide_fraction (P a B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] qmul (fraction one P) (fraction a B) ≐ fraction a (P*B) :=
  (fraction_product one P a B hP hB).eqTrans
    (GaussianCompactRiemannName.fraction_congr _ _ _ _ (one_mul a) (.eqRefl _))

theorem scaled_lattice_node (P V A N J i : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hA : Γ ⊢[PRAAx] le one A)
    (hi : Γ ⊢[PRAAx] le i N) (hJ : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] fraction (firstAddress V A N J+ap2 cut i (data V A N J)) (scaledMesh P V A N J) ≐
      fraction V (P*timeIndex A N i) := by
  let a := firstAddress V A N J+ap2 cut i (data V A N J)
  let b := timeIndex A N i
  have hb := le_trans hA (le_add_right A (monus N i))
  exact (divide_fraction P a (mesh V A N J) hP (lattice_positive V A N J hJ)).eqSymm.eqTrans
    ((qmul_congr (.eqRefl _) (lattice_node V A N J i hA hi hJ)).eqTrans (divide_fraction P V b hP hb))

theorem scaled_lattice_cell_width (P V A N J i : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hA : Γ ⊢[PRAAx] le one A)
    (hi : Γ ⊢[PRAAx] lt i N) (hJ : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] fraction (blockLength cut i (data V A N J)) (scaledMesh P V A N J) ≐
      embed (RationalArithmetic.multiply (GaussianEuclideanDistanceName.fraction one P)
        (imageWidth V (timeIndex A N (succ i)) (timeIndex A N i))) := by
  let a := blockLength cut i (data V A N J)
  let w := imageWidth V (timeIndex A N (succ i)) (timeIndex A N i)
  exact (divide_fraction P a (mesh V A N J) hP (lattice_positive V A N J hJ)).eqSymm.eqTrans
    ((qmul_congr (fraction_embedding one P hP).eqSymm (lattice_cell_width V A N J i hA hi hJ)).eqTrans
      (embed_multiply (GaussianEuclideanDistanceName.fraction one P) w).eqSymm)

/-- The fine fold and the original reciprocal weighted fold use the
same integer blocks when the conductor factor is in the denominator. -/
theorem scaled_reciprocal_partition_comparison (f g : PTm 2) (P V A N J x y E D : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hA : Γ ⊢[PRAAx] le one A)
    (hJ : Γ ⊢[PRAAx] le one J) (hD : Γ ⊢[PRAAx] le one D)
    (localError : Γ ⊢[PRAAx] blockAgreement cut f g N (data V A N J) x y E D) :
    let M := scaledMesh P V A N J
    let length := ap2 cut N (data V A N J)
    Γ ⊢[PRAAx] distanceBounded (qmul (fraction one M) (sum f length x)) (scaledIntegral g P V A N y)
      (length*E) (M*D) := by
  intro M length
  let B := mesh V A N J
  let w := fraction one P
  let rows := sum f length x
  have hB := lattice_positive V A N J hJ
  have scale : Γ ⊢[PRAAx] bounded w one P :=
    bound_congr (fraction_is_radius_point one P hP).eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded one P hP)
  have old := reciprocal_partition_comparison f g V A N J x y E D hA hJ hD localError
  have rescaled := distance_mul_left hP (positive_product B D hB hD) scale old
  have read : Γ ⊢[PRAAx] qmul w (qmul (fraction one B) rows) ≐ qmul (fraction one M) rows :=
    (qmul_associative w (fraction one B) rows).eqSymm.eqTrans
      (qmul_congr (divide_fraction P one B hP hB) (.eqRefl rows))
  exact distance_congr read (.eqRefl _) (one_mul _) (by dsimp only [M, scaledMesh, B]; ipra_ring) rescaled

#print axioms scaled_lattice_node
#print axioms scaled_lattice_cell_width
#print axioms scaled_reciprocal_partition_comparison

end LeanProofs.IPRA.Analysis.GaussianRationalReciprocalScaledPartition
