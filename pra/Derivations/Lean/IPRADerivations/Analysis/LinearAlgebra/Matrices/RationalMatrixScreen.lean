import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGroupedCancellation

/-! # Splitting a matrix family by a computed test

The test compares two natural codes. Both parts keep the original
index range and use an explicit zero matrix outside their support. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalBlockTriangular
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {a b d M m : PTm n}

def retain (a b d M : PTm n) := condVal (eqb a b) M (zeroMat d d)
def omitAt (a b d M : PTm n) := condVal (eqb a b) (zeroMat d d) M

ipra_subst retain [subst_condVal,subst_eqb,subst_zeroMat]
ipra_subst omitAt [subst_condVal,subst_eqb,subst_zeroMat]

theorem retain_hit (d M : PTm n) (ok : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] retain a b d M ≐ M := condVal_one (eqb_of_eq ok)

theorem retain_miss (d M : PTm n) (bad : Γ ⊢[PRAAx] neg (a ≐ b)) :
    Γ ⊢[PRAAx] retain a b d M ≐ zeroMat d d := condVal_zero (eqb_of_ne bad)

theorem retained_value (width : Γ ⊢[PRAAx] d ≐ m)
    (nz : Γ ⊢[PRAAx] neg (matEq (retain a b d M) (zeroMat m m) m m)) :
    Γ ⊢[PRAAx] (a ≐ b) ⋏ (retain a b d M ≐ M) := by
  ipra_rcases eq_or_ne a b as hit | miss with [width,nz]
  · exact .andI hit (retain_hit _ _ hit)
  have e := retain_miss d M miss
  have z : neg (a ≐ b) :: Γ ⊢[PRAAx] zeroMat d d ≐ zeroMat m m := by
    ipra_rw [width] using [subst_zeroMat]
  exact .botE _ (nz.impE (matEq_of_eq (e.eqTrans z)))

theorem split_value (a b M : PTm n) (width : Γ ⊢[PRAAx] d ≐ m) :
    Γ ⊢[PRAAx] matEq M (matAdd (retain a b d M) (omitAt a b d M) m m) m m := by
  ipra_rw [width] using [subst_matEq,subst_matAdd,subst_retain,subst_omitAt]
  apply matEq_symm
  ipra_rcases eq_or_ne a b as hit | miss
  · exact matEq_trans (matAdd_congr_matEq (matEq_of_eq (retain_hit m M hit))
      (matEq_of_eq (condVal_one (eqb_of_eq hit)))) (matAdd_zero_right _ _ _)
  exact matEq_trans (matAdd_congr_matEq (matEq_of_eq (retain_miss m M miss))
    (matEq_of_eq (condVal_zero (eqb_of_ne miss)))) (matAdd_zero_left _ _ _)

variable {A B D X tag : PTm 2} {N i z x j : PTm n}

def widths (D : PTm 2) (N x m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 D (var 0) (Syn.shift x) ≐ Syn.shift m)

ipra_subst widths [Syn.shift_subst,Syn.subst_shift]

theorem split_screen (A B X : PTm 2) (size : Γ ⊢[PRAAx] widths D N x m) :
    Γ ⊢[PRAAx] splits X (retain A B D X) (omitAt A B D X) N x x x m := by
  have rows := size.allOpen
  unfold splits
  ipra_enter [hk] using [subst_matEq,subst_matAdd,subst_inst2]
  simp only [inst2,subst_retain,subst_omitAt]
  exact split_value _ _ _ (rows.wk.impE hk)

theorem screen_output (size : Γ ⊢[PRAAx] widths D N (pairT i x) m)
    (cancel : Γ ⊢[PRAAx] matEq (inst2 (byOutput tag (omitAt A B D X)) j
      (pairT i (groupData N m z x))) (zeroMat m m) m m) :
    let w := pairT i (groupData N m z x)
    Γ ⊢[PRAAx] inst2 (byOutput tag X) j w ≐ inst2 (byOutput tag (retain A B D X)) j w :=
  output_cancellation (split_screen _ _ _ size) cancel

#print axioms retained_value
#print axioms split_screen
#print axioms screen_output

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
