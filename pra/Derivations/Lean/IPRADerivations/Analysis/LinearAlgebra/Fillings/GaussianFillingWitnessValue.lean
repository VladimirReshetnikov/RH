import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchRoom
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRadial
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingWitnessMinor
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalProductAlgebra

/-! # One simultaneous witness for all branching minors

Use one input per group, chosen from its dimension alone. The same
matrix gives determinant one in every slot of the group, for either
choice of extending the initial row selector. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open GaussianFillingAction (assignedDimensions subst_assignedDimensions assigned_dimension_at
  byGroup subst_byGroup byGroup_at factor factor_at initialFilling subst_initialFilling
  initialFilling_at value)
open GaussianFillingBlocks (groups groups_at)
open GaussianRationalProductAlgebra (product_one_of_terms)
open GaussianRationalSyntheticDivision (qone)
open GaussianScalarDeterminant (subst_scalarDet)
open SpreadMassFibers (covers subst_covers)
open TerminalFillingMinorAction (subst_minorTable)
open TerminalFillingProductAction (dimension subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g : PTm 2} {A D E d M y k p : PTm n}

def witnessInputs (E M : PTm n) :=
  sequence (witnessMatrix (pred (dimension (entry (var 1) (var 0))))) M E

ipra_subst witnessInputs

theorem witnessInputs_at (E : PTm n) (hp : Γ ⊢[PRAAx] lt p M) :
    Γ ⊢[PRAAx] entry (witnessInputs E M) p ≐ witnessMatrix (pred (dimension (entry E p))) := by
  ipra_seq hp [subst_witnessMatrix,subst_dimension,subst_entry]

theorem witness_group_at (R : PTm n) (hp : Γ ⊢[PRAAx] lt p M) :
    Γ ⊢[PRAAx] entry (witnessInputs (groups M R) M) p ≐ witnessMatrix (pred R) := by
  ipra_rw [witnessInputs_at _ hp,groups_at R hp] using [subst_witnessMatrix]

theorem witness_slot (r : Γ ⊢[PRAAx] room A D d) (c : Γ ⊢[PRAAx] covers g d M y)
    (a : Γ ⊢[PRAAx] assignedDimensions g D E d y) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (byGroup g (witnessInputs E M) d y) k ≐ witnessMatrix (dimension (entry A k)) := by
  have hp : Γ ⊢[PRAAx] lt (inst2 g k y) M := by
    ipra_elim c at k with [hk] using [covers,subst_inst2]
  have m := (assigned_dimension_at a hk).eqSymm.eqTrans (room_at r hk).andE₁
  ipra_rw [byGroup_at g _ y hk,witnessInputs_at E hp,m,pred_succ] using [subst_witnessMatrix]

theorem witness_factor (b : Γ ⊢[PRAAx] branches A D d) (r : Γ ⊢[PRAAx] room A D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (a : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] factor D (byGroup g (witnessInputs E M) d y)
      (extend A D (initialFilling A d) d) (initialFilling D d) k ≐ qone := by
  dsimp only [factor]
  have u := branch_at b hk
  have v := room_at r hk
  ipra_rw [witness_slot r c a hk,extend_at A D _ hk,initialFilling_at A hk,initialFilling_at D hk,
    v.andE₁] using [subst_minorTable,subst_scalarDet,subst_selector]
  exact witness_minor_one u.andE₁ u.andE₂.andE₁ v.andE₂

theorem witness_value (b : Γ ⊢[PRAAx] branches A D d) (r : Γ ⊢[PRAAx] room A D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (a : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    Γ ⊢[PRAAx] value D (byGroup g (witnessInputs E M) d y)
      (extend A D (initialFilling A d) d) (initialFilling D d) d ≐ qone := by
  refine product_one_of_terms _ _ _ ?_
  ipra_enter [hk] with [b,r,c,a] using [subst_branches,subst_room,subst_covers,subst_assignedDimensions,
    subst_byGroup,subst_witnessInputs,subst_extend,subst_initialFilling]
  exact (factor_at _ _ _ _ _).eqTrans (witness_factor b r c a hk)

#print axioms subst_witnessInputs
#print axioms witnessInputs_at
#print axioms witness_group_at
#print axioms witness_slot
#print axioms witness_factor
#print axioms witness_value

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
