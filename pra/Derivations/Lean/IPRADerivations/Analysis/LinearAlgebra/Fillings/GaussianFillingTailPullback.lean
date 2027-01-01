import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagMinimal
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTailGroup
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianScaledFixed

/-! # Pulling back a flag through the adjoint of the row insertion

Elimination expresses the pullback, up to scalars, as the action
on a branch seed. Whenever the clearing factor is nonzero, the
lower projection therefore fixes the pullback itself. -/

set_option autoImplicit false
set_option maxHeartbeats 770000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFillingAction (assignedDimensions columns initialFilling byGroup flagProjection labelled vector)
open GaussianRationalHorner (canonical qzero)
open GaussianRationalRightMapRank (rightMap)
open SpreadCodedMatrixAlgebra (fixed_of_scale rightMap_canonical)
open SpreadMassFibers (covers)
open SpreadMatrixTrace (same)
open SpreadOrthogonalProjector (adjoint)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d E M y : PTm n} {g : PTm 2}

theorem tail_pullback (W : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (drop : Γ ⊢[PRAAx] dropped A D d)
    (ia : Γ ⊢[PRAAx] columns A d ≐ initialFilling A d)
    (id : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g A E d y)
    (nz : Γ ⊢[PRAAx] canonical (clearingProduct A D (byGroup g W d y) d) ⋏
      neg (clearingProduct A D (byGroup g W d y) d ≐ qzero)) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    let P := flagProjection (labelled g A E d M y) d
    let V := rightMap (adjoint (embedding A D d) m k) (vector D (byGroup g W d y) d) k m one
    Γ ⊢[PRAAx] same (rightMap P V k k one) V k one :=
  fixed_of_scale (branch_column _ ha hd b r id) (tail_fixed W ha b r drop ia c h)
    nz.andE₁ nz.andE₂ (rightMap_canonical _ _ _ _ _)

#print axioms tail_pullback

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
