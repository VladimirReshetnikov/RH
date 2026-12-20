import IPRADerivations.Analysis.Integration.Quadrature.ReciprocalSubstitution.GaussianRationalReciprocalCompactMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPanelRefinement

/-! The physical coordinates of a reciprocal block pay the native
theta variation theorem at the actual fine and coarse sample times. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalBlockVariation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPartitionedFiniteSumDistance (blockLength)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocalLattice (cut data firstAddress timeIndex lattice_positive)
open GaussianRationalReciprocalScaledPartition (scaledMesh)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPanelRefinement (refined_theta_distance)
open TwistThetaPanelSchedule (mesh precision)
open GaussianRationalReciprocalCompactMesh (compact_block_coordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem source_distance (f : PTm 2) (P V A N R i j S E prime k p q x z : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) (hA : Γ ⊢[PRAAx] le one A)
    (hR : Γ ⊢[PRAAx] le one R) (hE : Γ ⊢[PRAAx] le one E) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] le j (blockLength cut i (data V A N R)))
    (inside : Γ ⊢[PRAAx] le V (num 16*(P*timeIndex A N (succ i))))
    (meshPaid : Γ ⊢[PRAAx] le (mesh S E z*((num 16*num 16)*P)) V)
    (clockP : Γ ⊢[PRAAx] le (precision S E) p) (clockQ : Γ ⊢[PRAAx] le (precision S E) q)
    (hk : Γ ⊢[PRAAx] le k one) (coef : Γ ⊢[PRAAx] unitAmplitudes f S x) :
    let M := scaledMesh P V A N R
    let X := firstAddress V A N R+ap2 cut i (data V A N R)+j
    let B := P*timeIndex A N i
    Γ ⊢[PRAAx] distanceBounded (thetaSum f S (succ prime) X M k p x z)
      (thetaSum f S (succ prime) V B k q x z) (num 3) E := by
  intro M X B
  let W := j*B
  have hM : Γ ⊢[PRAAx] le one M := positive_product P _ hP (lattice_positive V A N R hR)
  have hB : Γ ⊢[PRAAx] le one B := positive_product P _ hP (le_trans hA (le_add_right A _))
  have hMesh : Γ ⊢[PRAAx] le one (mesh S E z) := by ipra_pos with [hS, hE] using [mesh, TwistThetaPanelSchedule.slope]
  ipra_rcases (compact_block_coordinates P V A N R i j (num 16) (mesh S E z)
    hP hV hA hR hMesh hi hj inside meshPaid) as ⟨gap, pay, ceiling⟩
  exact refined_theta_distance f S E prime V B X M W k p q x z hS hE hB hM hk ceiling gap pay clockP clockQ coef

#print axioms source_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalBlockVariation
