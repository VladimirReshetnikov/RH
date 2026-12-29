import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionAverage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndividualRows

/-! # Retraction onto orbit representatives fixes the action sum

The translation sending a row to its representative may depend on the
row. Each translation fixes the entire action sum, so applying the
selected translation separately in each row fixes it as well. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (rationalEq_congr subst_rationalEq)
open RationalDivision (rationalEq_trans)
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalInnerInverse (nextRow_entry)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalMatrixAlgebra
open RationalMatrixValuation (nextRow_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U p q : PTm 2} {N x y V S m d r i : PTm n}

def orbitRepresentativeAt (U : PTm 2) (N x V S m d r : PTm n) :=
  Fm.ex (lt (var 0) (Syn.shift N) ⋏
    matEq (nextRow (matMul (Syn.shift V) (Syn.shift S) (Syn.shift m) (Syn.shift d)
      (Syn.shift m)) (Syn.shift r) (Syn.shift m))
      (nextRow (inst2 U (var 0) (Syn.shift x)) (Syn.shift r) (Syn.shift m)) one (Syn.shift m))

def orbitRepresentatives (U : PTm 2) (N x V S m d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ orbitRepresentativeAt U (Syn.shift N) (Syn.shift x)
    (Syn.shift V) (Syn.shift S) (Syn.shift m) (Syn.shift d) (var 0))

ipra_subst orbitRepresentativeAt [Syn.shift_subst,Syn.subst_shift,subst_matEq,
  subst_nextRow,subst_matMul,subst_inst2]
ipra_subst orbitRepresentatives [Syn.shift_subst,Syn.subst_shift,subst_orbitRepresentativeAt]

theorem orbitRepresentativeAt_of (hi : Γ ⊢[PRAAx] lt i N)
    (row : Γ ⊢[PRAAx] matEq (nextRow (matMul V S m d m) r m)
      (nextRow (inst2 U i x) r m) one m) :
    Γ ⊢[PRAAx] orbitRepresentativeAt U N x V S m d r := by
  unfold orbitRepresentativeAt
  ipra_witness i using [subst_lt,subst_matEq,subst_nextRow,subst_matMul,subst_inst2]
  exact .andI hi row

theorem orbitRepresentatives_at (e : Γ ⊢[PRAAx] orbitRepresentatives U N x V S m d)
    (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] orbitRepresentativeAt U N x V S m d r := by
  ipra_elim e at r with [hr] using [orbitRepresentatives,subst_orbitRepresentativeAt]

theorem orbitRepresentatives_project (h : Γ ⊢[PRAAx] leftAction U p q N m x y)
    (e : Γ ⊢[PRAAx] orbitRepresentatives U N x V S m d) :
    Γ ⊢[PRAAx] matEq (matMul V (matMul S (matSum U N x m) d m m) m d m)
      (matSum U N x m) m m := by
  refine matEq_trans (matEq_symm (matMul_assoc V S _ m d m m)) ?_
  unfold matEq matEqRow
  ipra_enter [hr,hj] with [h,e] using [subst_leftAction,subst_orbitRepresentatives,
    subst_rationalEq,subst_cell,subst_matMul,subst_matSum]
  have a := orbitRepresentatives_at e hr
  unfold orbitRepresentativeAt at a
  ipra_obtain ⟨hi,row⟩ := a with [h,hr,hj] using [subst_leftAction,subst_rationalEq,
    subst_cell,subst_matMul,subst_matSum,subst_matEq,subst_nextRow,subst_inst2]
  refine rationalEq_trans ?_ (matEq_at (action_sum_fixed h hi) hr hj)
  refine rationalEq_congr (nextRow_entry _ _ hj) (nextRow_entry _ _ hj) ?_
  refine matEq_at ?_ (zero_lt_succ zero) hj
  refine matEq_trans (matEq_symm (nextRow_mul _ _ _ _ hr)) ?_
  exact matEq_trans (matMul_congr_left _ _ _ _ row) (nextRow_mul _ _ _ _ hr)

#print axioms orbitRepresentativeAt_of
#print axioms orbitRepresentatives_at
#print axioms orbitRepresentatives_project

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
