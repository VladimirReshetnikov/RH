import IPRADerivations.Core.Chain
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixTransport

/-! # Isometries of coded Gaussian forms

Pullbacks respect composition and inversion. If a left inverse for the source
form is known up to a positive natural factor, divide by that factor to
obtain a left inverse for the change of basis. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedSplitNeighborDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (ofGaussian)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalNaturalScale (naturalPoint)
open SpreadCodedHermitianNewton (pull_congr)
open SpreadCodedMatrixAlgebra (matScale matId canonicalCells same_refl adjoint_id)
open SpreadMatrixTrace (same chain flip pre)
open SpreadNeighborTraceForm (pull compose)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coded_isometry_refl (T N : PTm n)
    (hT : Γ ⊢[PRAAx] canonicalCells T N N) :
    Γ ⊢[PRAAx] same (pull T (matId N) N) T N N := by
  unfold pull
  ipra_gauss_mat_mul [adjoint_id (Γ := Γ) N]

theorem coded_isometry_trans (T T1 T2 X Y N : PTm n)
    (h1 : Γ ⊢[PRAAx] same (pull T X N) T1 N N)
    (h2 : Γ ⊢[PRAAx] same (pull T1 Y N) T2 N N) :
    Γ ⊢[PRAAx] same (pull T (GaussianRationalRightMapRank.rightMap X Y N N N) N) T2 N N :=
  ipra_chain chain [compose T X Y N, pull_congr h1 (same_refl Y N N), h2]

theorem coded_isometry_symm (T T1 X Y N : PTm n)
    (hT : Γ ⊢[PRAAx] canonicalCells T N N)
    (h1 : Γ ⊢[PRAAx] same (pull T X N) T1 N N)
    (hinv : Γ ⊢[PRAAx] same (GaussianRationalRightMapRank.rightMap X Y N N N) (matId N) N N) :
    Γ ⊢[PRAAx] same (pull T1 Y N) T N N :=
  ipra_chain chain [flip (pull_congr h1 (same_refl Y N N)), flip (compose T X Y N),
    pull_congr (same_refl T N N) hinv, coded_isometry_refl T N hT]

/-- Transport an isometry along an invertible change of basis.
Only the displayed one-sided identity is needed. -/
theorem conjugate_pair_pull {G B D X N : PTm n}
    (hG : Γ ⊢[PRAAx] canonicalCells G N N)
    (hBD : Γ ⊢[PRAAx] same (rightMap B D N N N) (matId N) N N)
    (h : Γ ⊢[PRAAx] same (pull (pull G B N) X N) (pull G B N) N N) :
    Γ ⊢[PRAAx] same (pull G (rightMap (rightMap B X N N N) D N N N) N) G N N :=
  coded_isometry_trans G (pull G B N) G (rightMap B X N N N) D N
    (chain (compose G B X N) h)
    (coded_isometry_symm G _ B D N hG (same_refl _ N N) hBD)

theorem coded_isometry_symm_of_scaled_inv (T T1 X Y d N : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (hT : Γ ⊢[PRAAx] canonicalCells T N N)
    (h1 : Γ ⊢[PRAAx] same (pull T X N) T1 N N)
    (hinv : Γ ⊢[PRAAx] same (GaussianRationalRightMapRank.rightMap X Y N N N)
      (matScale (naturalPoint d) (matId N) N N) N N) :
    Γ ⊢[PRAAx] same (pull T1 (matScale (ofGaussian ComplexLogarithmRemainder.oneCode d) Y N N) N) T N N :=
  coded_isometry_symm T T1 X (GaussianMatrixTransport.divideMap Y d N) N hT h1
    (GaussianMatrixTransport.divide_right_inverse hd hinv)

#print axioms conjugate_pair_pull
#print axioms coded_isometry_symm_of_scaled_inv

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedSplitNeighborDeterminant

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedTowerBoxes

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (oneCode)
open GaussianRationalHorner (ofGaussian)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalRightMapRank (rightMap)
open SpreadCodedMatrixAlgebra (matScale matId)
open SpreadMatrixTrace (same chain pre)
open SpreadNeighborTraceForm (pull)
open SpreadOrthogonalProjector (adjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coded_isometry_explicit_left_inverse {G' G A F d N : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hIso : Γ ⊢[PRAAx] same (pull G' F N) G N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    let F_L := matScale (ofGaussian oneCode d)
      (rightMap (rightMap A (adjoint F N N) N N N) G' N N N) N N
    Γ ⊢[PRAAx] same (rightMap F_L F N N N) (matId N) N N := by
  intro F_L
  refine GaussianMatrixTransport.divide_left_inverse hd ?_
  unfold GaussianMatrixTransport.clearMap
  unfold pull at hIso
  have h : Γ ⊢[PRAAx] SpreadCodedMatrixAlgebra.canonicalCells
      (matScale (naturalPoint d) (matId N) N N) N N := SpreadCodedMatrixAlgebra.matScale_canonical _ _ _ _
  ipra_gauss_mat_mul [hIso, hAG]

#print axioms coded_isometry_explicit_left_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedTowerBoxes
