import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchRoom
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagCommute
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeedIntegral
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianTailCycle

/-! # Cycling the coordinates after the first at each diagram column

The lower dimension determines the permutation. It is integral and
unitary in the upper dimension. Since the dimension is constant within
each group, its action commutes with the upper flag projection. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open GaussianFillingAction (unitaryInputs integerInputs byGroup subst_byGroup assignedDimensions
  subst_assignedDimensions assigned_byGroup assigned_dimension_at flagProjection labelled operator
  subst_operator flag_commute)
open GaussianFillingOccupancy (assigned_at)
open GaussianIntegerCells (integerCells_congr subst_integerCells)
open GaussianRationalRightInverseRank (subst_identityCells)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra (matId_identityCells)
open SpreadMassFibers (covers subst_covers)
open SpreadOrthogonalProjector (subst_gram)
open TerminalFillingProductAction (dimension subst_dimension fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d k E F M y : PTm n} {g : PTm 2}

private def permutationBody : PTm 2 := GaussianTailCycle.matrix (dimension (entry (var 1) (var 0)))

def permutations (A d : PTm n) := sequence permutationBody d A

ipra_subst permutations

theorem permutations_at (A : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (permutations A d) k ≐ GaussianTailCycle.matrix (dimension (entry A k)) := by
  ipra_seq hk [permutationBody,GaussianTailCycle.subst_matrix,subst_dimension,subst_entry]

theorem permutations_unitary (r : Γ ⊢[PRAAx] room A D d) :
    Γ ⊢[PRAAx] unitaryInputs D (permutations A d) d := by
  unfold unitaryInputs
  ipra_enter [hk] with [r] using [subst_permutations,subst_room,subst_identityCells,subst_gram,
    subst_dimension,subst_entry]
  ipra_scope k sh Δ shifting [A]
  ipra_rw [permutations_at A' hk,(room_at r hk).andE₁,GaussianTailCycle.gram_matrix]
    using [subst_identityCells,subst_gram]
  exact matId_identityCells _

theorem permutations_integer (r : Γ ⊢[PRAAx] room A D d) :
    Γ ⊢[PRAAx] integerInputs D (permutations A d) d := by
  unfold integerInputs
  ipra_enter [hk] with [r] using [subst_permutations,subst_room,subst_integerCells,subst_dimension,subst_entry]
  exact integerCells_congr (permutations_at _ hk).eqSymm (room_at r hk).andE₁.eqSymm
    (GaussianTailCycle.integer _)

theorem permutations_byGroup (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g A E d y) :
    Γ ⊢[PRAAx] byGroup g (permutations E M) d y ≐ permutations A d := by
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hk] with [c,h] using [subst_assignedDimensions,subst_covers,subst_permutations,
    subst_byGroup,subst_entry]
  ipra_scope k sh Δ shifting [E,M]
  have hx := assigned_at (assigned_byGroup (permutations E' M') c) hk
  refine ipra_chain [hx.andE₂,permutations_at _ hx.andE₁,?_,← permutations_at _ hk]
  ipra_rw [assigned_dimension_at h hk] using [GaussianTailCycle.subst_matrix]

theorem permutations_commute (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g A E d y)
    (u : Γ ⊢[PRAAx] assignedDimensions g D F d y) :
    let m := retainedFillingCount D d
    let P := flagProjection (labelled g D F d M y) d
    let U := operator D (permutations A d) d
    Γ ⊢[PRAAx] rightMap P U m m m ≐ rightMap U P m m m := by
  dsimp only
  ipra_rw [← permutations_byGroup c h] using [subst_rightMap,subst_operator]
  exact flag_commute _ hd c u

#print axioms subst_permutations
#print axioms permutations_at
#print axioms permutations_unitary
#print axioms permutations_integer
#print axioms permutations_byGroup
#print axioms permutations_commute

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
