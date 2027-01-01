import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchSeed
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagCommute
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianProjectedColumn

/-! # Projected branching through a fixed vector

Only the smaller dimension and the input matrix enter the column
operations. Different heights inside the same group are allowed.
Consequently we may first project the seed, then act on it. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open GaussianFillingAction (byGroup subst_byGroup assignedDimensions subst_assignedDimensions
  assigned_byGroup assigned_dimension_at byGroup_at flagProjection labelled operator subst_operator
  flag_commute columns initialFilling vector)
open GaussianFillingOccupancy (assigned_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra (matScale projected_column)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (same)
open SpreadOrthogonalProjector (adjoint)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d E M y : PTm n} {g : PTm 2}

theorem transformed_byGroup (W : PTm n) (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g A E d y) :
    Γ ⊢[PRAAx] transformed A (byGroup g W d y) d ≐ byGroup g (transformed E W M) d y := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hk] with [c,h] using [subst_covers,subst_assignedDimensions,subst_entry,
    subst_transformed,subst_byGroup]
  ipra_scope k sh Δ shifting [W]
  have hx := assigned_at (assigned_byGroup W' c) hk
  refine (transformed_at _ _ hk).eqTrans (Prf.eqTrans ?_
    ((byGroup_at g _ _ hk).eqTrans (transformed_at _ _ hx.andE₁)).eqSymm)
  ipra_rw [hx.andE₂,assigned_dimension_at h hk] using [subst_transform]

theorem transformed_commute (W : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g A E d y) :
    let k := retainedFillingCount A d
    let P := flagProjection (labelled g A E d M y) d
    let U := operator A (transformed A (byGroup g W d y) d) d
    Γ ⊢[PRAAx] rightMap P U k k k ≐ rightMap U P k k k := by
  dsimp only
  ipra_rw [transformed_byGroup W c h] using [subst_rightMap,subst_operator]
  exact flag_commute _ ha c h

theorem projected_branch (W : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g A E d y) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    let X := byGroup g W d y
    let P := flagProjection (labelled g A E d M y) d
    let V := rightMap (adjoint (embedding A D d) m k) (vector D X d) k m one
    let U := operator A (transformed A X d) d
    let S := rightMap P (branchSeed A D d) k k one
    Γ ⊢[PRAAx] same (matScale (clearingProduct A D X d) (rightMap P V k k one) k one)
      (matScale (multiplierProduct A D X d) (rightMap U S k k one) k one) k one :=
  projected_column (transformed_commute W ha c h) (branch_column _ ha hd b r init)

#print axioms transformed_byGroup
#print axioms transformed_commute
#print axioms projected_branch

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
