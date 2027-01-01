import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchPivot
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTailPullback
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPuncturedColumns

/-! # The adjoint of common-row insertion preserves the flag span

On the upper power curve every elimination pivot is a power of z.
For z nonzero we can therefore cancel the clearing factor. Testing
on this punctured curve suffices for the full coefficient table. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFillingAction
open GaussianPowerColumn (powerColumn subst_powerColumn fixesAway fixesAway_product)
open GaussianRationalHorner (canonical subst_canonical qzero subst_qzero)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (same subst_same chain pre flip)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount
  subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d E F M y z : PTm n} {g : PTm 2}

theorem tail_pullback_power (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (drop : Γ ⊢[PRAAx] dropped A D d)
    (ia : Γ ⊢[PRAAx] columns A d ≐ initialFilling A d)
    (id : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g A E d y)
    (u : Γ ⊢[PRAAx] assignedDimensions g D F d y)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] neg (z ≐ qzero)) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    let P := flagProjection (labelled g A E d M y) d
    let L := labelled g D F d M y
    let N := succ (flagDegree L d)
    let J := adjoint (embedding A D d) m k
    let V := rightMap J (rightMap (flagTable L d) (powerColumn z N) m N one) k m one
    Γ ⊢[PRAAx] same (rightMap P V k k one) V k one := by
  intro m k P L N J V
  have e := labelled_power z hd c u
  ipra_rw [labelled_count g D F d M y] at e using [subst_same,subst_rightMap]
  have pull := pre J k (chain e (labelled_group_values _ c u))
  have nz := clearingProduct_nonzero b c u hc hz
  exact ipra_chain chain [pre P k pull,tail_pullback _ ha hd b r drop ia id c h nz,flip pull]

theorem tail_pullback_span (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (drop : Γ ⊢[PRAAx] dropped A D d)
    (ia : Γ ⊢[PRAAx] columns A d ≐ initialFilling A d)
    (id : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g A E d y)
    (u : Γ ⊢[PRAAx] assignedDimensions g D F d y) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    let P := flagProjection (labelled g A E d M y) d
    let L := labelled g D F d M y
    let N := succ (flagDegree L d)
    let J := adjoint (embedding A D d) m k
    let X := rightMap J (flagTable L d) k m N
    Γ ⊢[PRAAx] same (rightMap P X k k N) X k N := by
  dsimp only
  apply fixesAway_product
  ipra_enter [hc,hz] with [ha,hd,b,r,drop,ia,id,c,h,u] using [fixesAway,
    subst_fillingValid,subst_branches,subst_room,subst_dropped,subst_columns,subst_initialFilling,
    subst_covers,subst_assignedDimensions,subst_canonical,subst_qzero,subst_same,subst_rightMap,
    subst_powerColumn,subst_retainedFillingCount,subst_labelled,subst_flagProjection,subst_flagTable,
    subst_flagDegree,subst_adjoint,subst_embedding]
  exact tail_pullback_power ha hd b r drop ia id c h u hc hz

#print axioms tail_pullback_power
#print axioms tail_pullback_span

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
