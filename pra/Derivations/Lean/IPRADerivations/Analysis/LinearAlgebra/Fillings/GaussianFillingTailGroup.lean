import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchGroup
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTailAction

/-! # Removing a row from every positive column

After elimination, deleting the first column of each group matrix
turns the action on the branch seed into an ordinary flag vector.
It follows that the lower flag projection fixes this vector. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open GaussianFillingAction (byGroup subst_byGroup assignedDimensions subst_assignedDimensions
  assigned_byGroup assigned_dimension_at byGroup_at flagProjection labelled operator subst_operator
  orbit_fixed columns initialFilling vector subst_vector)
open GaussianFillingOccupancy (assigned_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (same subst_same chain pre flip)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d E M y : PTm n} {g : PTm 2}

theorem nextInputs_byGroup (W : PTm n) (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g A E d y) :
    Γ ⊢[PRAAx] nextInputs A (byGroup g W d y) d ≐ byGroup g (nextInputs E W M) d y := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hk] with [c,h] using [subst_covers,subst_assignedDimensions,subst_entry,
    subst_nextInputs,subst_byGroup]
  ipra_scope k sh Δ shifting [W]
  have hx := assigned_at (assigned_byGroup W' c) hk
  refine (nextInputs_at _ _ hk).eqTrans (Prf.eqTrans ?_
    ((byGroup_at g _ _ hk).eqTrans (nextInputs_at _ _ hx.andE₁)).eqSymm)
  ipra_rw [hx.andE₂,assigned_dimension_at h hk] using [subst_nextColumns]

theorem tail_fixed (W : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (b : Γ ⊢[PRAAx] branches A D d) (r : Γ ⊢[PRAAx] room A D d)
    (drop : Γ ⊢[PRAAx] dropped A D d) (init : Γ ⊢[PRAAx] columns A d ≐ initialFilling A d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g A E d y) :
    let k := retainedFillingCount A d
    let P := flagProjection (labelled g A E d M y) d
    let U := operator A (transformed A (byGroup g W d y) d) d
    let V := rightMap U (branchSeed A D d) k k one
    Γ ⊢[PRAAx] same (rightMap P V k k one) V k one := by
  let T := transformed A (byGroup g W d y) d
  have input : Γ ⊢[PRAAx] nextInputs A T d ≐ byGroup g (nextInputs E (transformed E W M) M) d y := by
    unfold T
    ipra_rw [transformed_byGroup W c h] using [subst_nextInputs]
    exact nextInputs_byGroup _ c h
  have e := tail_action T ha b r drop init
  dsimp only at e
  ipra_rw [input] at e using [subst_vector,subst_same]
  exact ipra_chain chain [pre _ _ e,orbit_fixed _ ha c h,flip e]

#print axioms nextInputs_byGroup
#print axioms tail_fixed

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
