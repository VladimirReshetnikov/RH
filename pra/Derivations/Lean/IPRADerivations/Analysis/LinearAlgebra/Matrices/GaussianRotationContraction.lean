import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRotationThroughProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianRotationEnergy

/-! # Transfer a contraction estimate to a unit rotation

The assumption involves X alone acting on one rotated input.
On the unit circle the same rational bound holds after moving
both phase factors into X. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMatrixRotation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixCompression (energy energy_eq subst_energy)
open GaussianMinorProjection (rotate)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianPositiveRealArithmetic (positive positive_congr subst_positive)
open GaussianRationalMetric (qnormSq qsub subst_qsub)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def contracts (U X C A B s t : PTm n) :=
  positive (qsub (qmul (naturalPoint (s*s)) (energy U C A))
    (qmul (naturalPoint (t*t)) (energy (rightMap U X C A B) C B)))
ipra_subst contracts

theorem twist_energy (U X C A B z : PTm n) (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) :
    Γ ⊢[PRAAx] energy (rightMap U (twist X A B z) C A B) C B ≐
      energy (rightMap (rotate U A C one z) X C A B) C B :=
  (energy_eq (factor_twist U X C A B z)).eqTrans (rotate_energy _ B C zero z hz)

theorem twist_contraction (U X C A B s t z : PTm n) (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one)
    (cut : Γ ⊢[PRAAx] contracts (rotate U A C one z) X C A B s t) :
    Γ ⊢[PRAAx] contracts U (twist X A B z) C A B s t :=
  positive_congr (qsub_congr (qmul_congr (.eqRefl _) (rotate_energy U A C one z hz))
    (qmul_congr (.eqRefl _) (twist_energy U X C A B z hz).eqSymm)) cut

#print axioms twist_energy
#print axioms twist_contraction

end LeanProofs.IPRA.Analysis.GaussianMatrixRotation
