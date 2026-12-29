import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFixedClassFunctions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitRetraction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuotientAction

/-! # Reaching a chosen representative by a translation

It suffices to send each point to the representative of its own
class. The translating label may depend on the point. No uniform
orbit sizes are required. -/

set_option autoImplicit false
set_option maxHeartbeats 1160000
set_option maxRecDepth 22100

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra


open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (rationalEq_congr subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalInnerInverse (nextRow_entry)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalMatrixAlgebra
open RationalProjectedEnergy (orbitRepresentativeAt orbitRepresentativeAt_of orbitRepresentatives)
open RationalProjectedEnergy.Regular (pointAction pointAction_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P q a : PTm 2} {N x w m d r i : PTm n}

def reachesClassAt (P q a : PTm 2) (N x w r : PTm n) :=
  Fm.ex (lt (var 0) (Syn.shift N) ⋏
    (inst2 P (Syn.shift r) (pairT (var 0) (Syn.shift x)) ≐
      inst2 a (inst2 q (Syn.shift r) (Syn.shift w)) (Syn.shift w)))

def reachesClasses (P q a : PTm 2) (N m x w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    reachesClassAt P q a (Syn.shift N) (Syn.shift x) (Syn.shift w) (var 0))

ipra_subst reachesClassAt [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_pairT]
ipra_subst reachesClasses [Syn.shift_subst,Syn.subst_shift,subst_reachesClassAt]

theorem representative_row (hr : Γ ⊢[PRAAx] lt r m) (b : Γ ⊢[PRAAx] lt (inst2 q r w) d)
    (e : Γ ⊢[PRAAx] inst2 P r (pairT i x) ≐ inst2 a (inst2 q r w) w) :
    Γ ⊢[PRAAx] matEq (nextRow (matMul (rows q m d w) (rows a d m w) m d m) r m)
      (nextRow (inst2 (pointAction P) i (pairT m x)) r m) one m := by
  ipra_rw [pointAction_at] using [subst_matEq,subst_nextRow]
  unfold matEq matEqRow
  ipra_enter [hz,hj] with [hr,b,e] using [subst_rows,subst_nextRow,subst_matMul,subst_inst2,
    subst_cell,subst_rationalEq,subst_pairT,RationalPermutationMatrix.subst_matrix]
  ipra_rw [Order.eq_zero_of_lt_one hz] using [subst_cell,subst_rationalEq]
  refine rationalEq_congr (nextRow_entry _ _ hj).eqSymm (nextRow_entry _ _ hj).eqSymm ?_
  refine rationalEq_trans (pullback_at _ hr hj b) (rationalEq_of_eq ?_)
  exact ipra_chain [rows_at a _ _ _ b,cell_congr (.eqRefl _) e.eqSymm (.eqRefl _),← rows_at P _ _ _ hr]

theorem reachesClassAt_row (hr : Γ ⊢[PRAAx] lt r m) (b : Γ ⊢[PRAAx] lt (inst2 q r w) d)
    (h : Γ ⊢[PRAAx] reachesClassAt P q a N x w r) :
    Γ ⊢[PRAAx] orbitRepresentativeAt (pointAction P) N (pairT m x) (rows q m d w) (rows a d m w) m d r := by
  unfold reachesClassAt at h
  ipra_obtain ⟨hi,e⟩ := h with [hr,b] using [RationalProjectedEnergy.subst_orbitRepresentativeAt,
    subst_rows,subst_pairT,subst_inst2]
  exact orbitRepresentativeAt_of hi (representative_row hr b e)

theorem class_orbitRepresentatives (b : Γ ⊢[PRAAx] classBounded q m d w)
    (h : Γ ⊢[PRAAx] reachesClasses P q a N m x w) :
    Γ ⊢[PRAAx] orbitRepresentatives (pointAction P) N (pairT m x) (rows q m d w) (rows a d m w) m d := by
  unfold orbitRepresentatives
  ipra_enter [hr] with [b] using [RationalProjectedEnergy.subst_orbitRepresentativeAt,subst_rows,
    subst_pairT,subst_classBounded]
  exact reachesClassAt_row hr (classBounded_at b hr) (h.allOpen.wk.impE hr)

#print axioms representative_row
#print axioms reachesClassAt_row
#print axioms class_orbitRepresentatives

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
