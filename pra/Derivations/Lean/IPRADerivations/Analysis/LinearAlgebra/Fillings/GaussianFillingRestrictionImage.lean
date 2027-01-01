import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchCurve
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFixedColumns

/-! # The target flag projection fixes the image of restriction

The projection is idempotent on the ambient filling coordinates.
Relabelling preserves their count for arbitrary group assignments. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFillingAction (flagProjection flag_orthogonal labelled labelled_count)
open GaussianFixedColumns (fixed_product fixed_scale)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMatrixTrace (same subst_same)
open SpreadOrthogonalProjector (adjoint)
open TerminalFillingProductAction (retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem restriction_fixed (g : PTm 2) (A D E d M y a Z N : PTm n) :
    let k := retainedFillingCount A d
    let m := retainedFillingCount D d
    let P := flagProjection (labelled g A E d M y) d
    let X := rightMap (restrictionMatrix g A D E d M y a) Z k m N
    Γ ⊢[PRAAx] same (rightMap P X k k N) X k N := by
  intro k m P X
  have fixed := (flag_orthogonal (Γ := Γ) (labelled g A E d M y) d).andE₂
  ipra_rw [labelled_count g A E d M y] at fixed using [subst_same,subst_rightMap]
  exact fixed_product Z N (fixed_scale (naturalPoint a)
    (fixed_product (adjoint (embedding A D d) m k) m fixed))

#print axioms restriction_fixed

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
