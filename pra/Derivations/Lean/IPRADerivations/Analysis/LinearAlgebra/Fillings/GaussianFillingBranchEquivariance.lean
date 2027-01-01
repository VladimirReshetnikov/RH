import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchBlockGram
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchCurve
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagCommute
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixIntertwiner

/-! # Equivariance of the projected branching map

Copy each block to all the slots assigned to its group. The flag
projection commutes with the resulting lower action. Projection and
clearing denominators therefore preserve the intertwining identity. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianFillingAction (assignedDimensions subst_assignedDimensions assigned_dimension_at
  byGroup subst_byGroup byGroup_at assigned_byGroup operator flag_commute)
open GaussianFillingOccupancy (assigned_at)
open GaussianFinalBlock (subst_finalBlock)
open GaussianMatrixIntertwiner (compose scale)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalRightMapRank (rightMap)
open SpreadCodedMatrixAlgebra (matScale)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (right_map_code)
open TerminalFillingProductAction (fillingValid retainedFillingCount subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D E F W S d M y : PTm n} {g : PTm 2}

theorem finalBlocks_byGroup (c : Γ ⊢[PRAAx] covers g d M y)
    (a : Γ ⊢[PRAAx] assignedDimensions g A E d y) (h : Γ ⊢[PRAAx] finalBlocks E F W S M) :
    Γ ⊢[PRAAx] finalBlocks A (byGroup g F d y) (byGroup g W d y) (byGroup g S d y) d := by
  dsimp only [finalBlocks]
  ipra_enter [hk] with [c,a,h] using [subst_assignedDimensions,subst_covers,subst_finalBlocks,
    subst_byGroup,subst_finalBlock,subst_dimension,subst_entry]
  ipra_scope k sh Δ shifting [F,W,S,y]
  have hx := assigned_at (assigned_byGroup F' c) hk
  ipra_rw [hx.andE₂,byGroup_at g W' y' hk,byGroup_at g S' y' hk,assigned_dimension_at a hk]
    using [subst_finalBlock]
  exact finalBlocks_at h hx.andE₁

theorem restriction_equivariant (z : PTm n)
    (ha : Γ ⊢[PRAAx] fillingValid A d) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (b : Γ ⊢[PRAAx] branches A D d) (r : Γ ⊢[PRAAx] room A D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (a : Γ ⊢[PRAAx] assignedDimensions g A E d y)
    (h : Γ ⊢[PRAAx] finalBlocks E F W S M) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    let R := restrictionMatrix g A D E d M y z
    let χ := blockWeight A D (byGroup g S d y) d
    let X := operator D (byGroup g F d y) d
    let Y := operator A (byGroup g W d y) d
    Γ ⊢[PRAAx] rightMap R X k m m ≐ rightMap (matScale χ Y k k) R k k m := by
  intro m k R χ X Y
  have e := block_adjoint_embedding ha hd b r (finalBlocks_byGroup c a h)
  have p := scale χ (flag_commute W ha c a).eqSymm
  exact scale (naturalPoint z) (compose (right_map_code e) p.eqSymm)

#print axioms finalBlocks_byGroup
#print axioms restriction_equivariant

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
