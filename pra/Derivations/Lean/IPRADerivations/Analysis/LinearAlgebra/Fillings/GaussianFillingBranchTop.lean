import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchCurve
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeedAxis
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeedInsertion
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeedProjection
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingWitnessValue
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFixedPairing

/-! # The top coordinate of the projected branching map

The lower initial filling is a fixed coordinate vector. Move its
pairing through the projection and the adjoint to read the extended
minor on the original input. At the witness this gives precisely
the multiplier used to clear denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianFillingAction (assignedDimensions byGroup columns flag_orthogonal labelled labelled_count
  vector value subst_value initialFilling initialFilling_valid initialFilling_increasing
  seedIndex seedIndex_spec seed_axis seed_fixed seedAt_adjoint)
open GaussianFillingExtension (fits)
open GaussianFixedColumns (fixed_row)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul ofGaussian_canonical)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open SpreadCodedMatrixAlgebra (rightMap_scale_left matScale_at)
open SpreadMassFibers (covers)
open SpreadMatrixTrace (read subst_same)
open SpreadOrthogonalProjector (subst_adjoint)
open TerminalFillingProductAction (fillingValid retainedFillingCount subst_height subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g : PTm 2} {A D E F d M y : PTm n}

theorem room_fits (b : Γ ⊢[PRAAx] branches A D d) (r : Γ ⊢[PRAAx] room A D d) :
    Γ ⊢[PRAAx] fits A d := by
  unfold fits
  ipra_enter [hk] with [b,r] using [subst_branches,subst_room,subst_height,subst_dimension,subst_entry]
  exact le_trans (branch_at b hk).andE₁ (room_at r hk).andE₂

theorem restriction_top (a W : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (fit : Γ ⊢[PRAAx] fits A d) (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g A E d y)
    (init : Γ ⊢[PRAAx] columns A d ≐ initialFilling A d) :
    let k := retainedFillingCount A d
    let m := retainedFillingCount D d
    let R := restrictionMatrix g A D E d M y a
    Γ ⊢[PRAAx] cell (rightMap R (vector D W d) k m one) (seedIndex A d) zero ≐
      qmul (naturalPoint a) (value D W (extend A D (initialFilling A d) d) (columns D d) d) := by
  have hi := (seedIndex_spec ha fit).andE₁
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  have p := (flag_orthogonal (Γ := Γ) (labelled g A E d M y) d).andE₁
  ipra_rw [labelled_count g A E d M y] at p using [subst_same,subst_adjoint]
  have hp := initialFilling_valid fit
  have inc := initialFilling_increasing (Γ := Γ) A d
  have e := fixed_row (vector D W d) p (seed_fixed ha c h init)
    (insert_seed ha b hp inc) (seed_axis ha fit) hi hz
  exact ipra_chain [read (rightMap_scale_left _ _ _ _ _ _) hi hz,matScale_at _ _ _ _ _ _ hi hz,
    qmul_congr (.eqRefl _) (e.eqTrans (seedAt_adjoint _ hd (extend_valid b hp inc).andE₁))]

theorem restriction_witness (a : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g A E d y) (u : Γ ⊢[PRAAx] assignedDimensions g D F d y)
    (init : Γ ⊢[PRAAx] columns A d ≐ initialFilling A d)
    (src : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d) :
    let k := retainedFillingCount A d
    let m := retainedFillingCount D d
    let V := vector D (byGroup g (witnessInputs F M) d y) d
    Γ ⊢[PRAAx] cell (rightMap (restrictionMatrix g A D E d M y a) V k m one) (seedIndex A d) zero ≐
      naturalPoint a := by
  refine (restriction_top a _ ha hd b (room_fits b r) c h init).eqTrans ?_
  ipra_rw [src] using [GaussianRationalHorner.subst_qmul,subst_value]
  exact (qmul_congr (.eqRefl _) (witness_value b r c u)).eqTrans
    (qmul_one_right _ (ofGaussian_canonical _ _ (le_refl _)))

#print axioms room_fits
#print axioms restriction_top
#print axioms restriction_witness

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
