import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorGrid
import IPRADerivations.Analysis.Integration.Quadrature.ReciprocalSubstitution.GaussianRationalReciprocalScaledPartition
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianRationalPolynomialExponential

/-! Choose the base multiple of the reciprocal lattice to be the
literal detector denominator. Read the reflected interval as one
contiguous segment at the resulting positive detector refinement. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalDetectorRange

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.KhinchinConvergence (fact)
open GaussianEuclideanDistanceName (fraction fraction_order fraction_represents)
open GaussianEulerDecayOrder (fraction_embedding)
open GaussianEulerPositivePowerChartImageLattice (meshDenominator total)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (comparison_to_cleared)
open GaussianRationalPolynomialExponential (factorial_positive)
open GaussianRationalReciprocalLattice (cut data firstAddress sourceData timeIndex denominatorBody mesh lattice_cut_zero)
open GaussianRationalReciprocalScaledPartition (scaledMesh scaled_lattice_node)
open RationalArgmin (rationalEq eq_le transitive rationalLE_congr)
open RationalGaussianEmbedding (rational_equal_of_embed)
open RationalNonnegativePowers (fraction_congr)
open TwistThetaDetectorGrid (endpoint gridEnd panelCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def refinement (P V A N : PTm n) : PTm n := P*fact (total denominatorBody N (sourceData V A N))

def offset (P V A N K T : PTm n) : PTm n :=
  monus (firstAddress V A N (T*K)) (K*refinement P V A N)

theorem mesh_readback (P V A N K T : PTm n) :
    Γ ⊢[PRAAx] scaledMesh P V A N (T*K) ≐ (T*K)*refinement P V A N := by
  unfold scaledMesh mesh meshDenominator refinement
  ipra_ring

private theorem scalar_node (P V A N J i : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hA : Γ ⊢[PRAAx] le one A) (hJ : Γ ⊢[PRAAx] le one J)
    (hM : Γ ⊢[PRAAx] le one (scaledMesh P V A N J)) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] rationalEq
      (fraction (firstAddress V A N J+ap2 cut i (data V A N J)) (scaledMesh P V A N J))
      (fraction V (P*timeIndex A N i)) := by
  have hb := le_trans hA (le_add_right A (monus N i))
  exact rational_equal_of_embed _ _ ((fraction_embedding _ _ hM).eqTrans
    ((scaled_lattice_node P V A N J i hP hA hi hJ).eqTrans
      (fraction_embedding V (P*timeIndex A N i) (positive_product P _ hP hb)).eqSymm))

/-- When the entire reflected interval lies in [1/T,16], its actual
integer block addresses fit the original detector refinement exactly. -/
theorem detector_segment (P V A N K T : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hA : Γ ⊢[PRAAx] le one A) (hK : Γ ⊢[PRAAx] le one K)
    (hT : Γ ⊢[PRAAx] le one T)
    (floor : Γ ⊢[PRAAx] le (P*(A+N)) (T*V))
    (ceiling : Γ ⊢[PRAAx] le V (num 16*(P*A))) :
    let R := refinement P V A N
    let J := T*K
    let M := scaledMesh P V A N J
    let F := firstAddress V A N J
    let L := ap2 cut N (data V A N J)
    let a := offset P V A N K T
    Γ ⊢[PRAAx] le one R ⋏ ((M ≐ J*R) ⋏ ((F ≐ K*R+a) ⋏ le (a+L) (R*panelCount K T))) := by
  intro R J M F L a
  have hR : Γ ⊢[PRAAx] le one R := positive_product P _ hP (factorial_positive _)
  have hJ : Γ ⊢[PRAAx] le one J := positive_product T K hT hK
  have Mread : Γ ⊢[PRAAx] M ≐ J*R := mesh_readback P V A N K T
  have hM := le_congr (.eqRefl one) Mread.eqSymm (positive_product J R hJ hR)
  have aHi : Γ ⊢[PRAAx] timeIndex A N zero ≐ A+N := congrAdd (.eqRefl A) (monus_zero N)
  have aLo : Γ ⊢[PRAAx] timeIndex A N N ≐ A :=
    (congrAdd (.eqRefl A) (monus_self N)).eqTrans (add_zero A)
  have hHi : Γ ⊢[PRAAx] le one (P*(A+N)) := positive_product P _ hP (le_trans hA (le_add_right A N))
  have hLo : Γ ⊢[PRAAx] le one (P*A) := positive_product P A hP hA
  have start := scalar_node P V A N J zero hP hA hJ hM (zero_le N)
  have firstEq : Γ ⊢[PRAAx] F+ap2 cut zero (data V A N J) ≐ F :=
    (congrAdd (.eqRefl F) (lattice_cut_zero V A N J)).eqTrans (add_zero F)
  have low := fraction_order one T V (P*(A+N)) hT hHi
    (le_congr (Common.mul_one_right _).eqSymm (mul_comm T V) floor)
  have low' := rationalLE_congr (.eqRefl _) (fraction_congr (.eqRefl V) (congrMul (.eqRefl P) aHi.eqSymm)) low
  have startLE := rationalLE_congr (.eqRefl _)
    (fraction_congr firstEq (.eqRefl M)) (transitive low' (eq_le start.eqSymm))
  have startNat := comparison_to_cleared _ _ _ _ _ _ (fraction_represents one T hT) (fraction_represents F M hM) startLE
  have firstFloor : Γ ⊢[PRAAx] le (K*R) F := Common.mul_cancel_le hT
    (le_congr ((Common.mul_one_right M).eqTrans (Mread.eqTrans (by dsimp only [J]; ipra_ring))) (mul_comm F T) startNat)
  have split : Γ ⊢[PRAAx] F ≐ K*R+a := eq_add_of_le firstFloor
  have last := scalar_node P V A N J N hP hA hJ hM (le_refl N)
  have high := fraction_order V (P*A) (num 16) one hLo (le_refl one)
    (le_congr (one_mul V).eqSymm (.eqRefl _) ceiling)
  have high' := rationalLE_congr (fraction_congr (.eqRefl V) (congrMul (.eqRefl P) aLo.eqSymm)) (.eqRefl _) high
  have lastNat := comparison_to_cleared _ _ _ _ _ _ (fraction_represents (F+L) M hM)
    (fraction_represents (num 16) one (le_refl one)) (transitive (eq_le last) high')
  have readStart : Γ ⊢[PRAAx] one*(F+L) ≐ (a+L)+K*R :=
    (one_mul _).eqTrans ((congrAdd split (.eqRefl L)).eqTrans (by ipra_ring))
  have readGridEnd : Γ ⊢[PRAAx] num 16*(J*R) ≐ gridEnd K T*R := by
    dsimp only [J, gridEnd]
    ipra_ring
  have readEnd : Γ ⊢[PRAAx] num 16*M ≐ (R*panelCount K T)+K*R :=
    (congrMul (.eqRefl _) Mread).eqTrans (readGridEnd.eqTrans
      ((congrMul (endpoint K T hT).eqSymm (.eqRefl R)).eqTrans (by ipra_ring)))
  exact .andI hR (.andI Mread (.andI split (le_of_add_le_add_right (le_congr readStart readEnd lastNat))))

#print axioms mesh_readback
#print axioms detector_segment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalDetectorRange
