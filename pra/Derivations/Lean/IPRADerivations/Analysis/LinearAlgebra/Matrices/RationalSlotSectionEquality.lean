import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotSection

/-! # Equality from sections through a tensor coordinate

Test a matrix equality one pair of outside indices at a time.
Dividing a full column index twice recovers the section and its
column. No positivity assumptions on the dimensions are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 20500

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E l a m b r t : PTm n}

def slotSectionEqAt (D E l a m b r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift b) ⟶
    matEq (slotSection (Syn.shift D) (Syn.shift l) (Syn.shift a) (Syn.shift m) (Syn.shift b)
      (Syn.shift r) (var 0))
      (slotSection (Syn.shift E) (Syn.shift l) (Syn.shift a) (Syn.shift m) (Syn.shift b)
        (Syn.shift r) (var 0)) (Syn.shift l) (Syn.shift m))

def slotSectionEq (D E l a m b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift a) ⟶
    slotSectionEqAt (Syn.shift D) (Syn.shift E) (Syn.shift l) (Syn.shift a) (Syn.shift m)
      (Syn.shift b) (var 0))

ipra_subst slotSectionEqAt [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_slotSection]
ipra_subst slotSectionEq [Syn.shift_subst,Syn.subst_shift,subst_slotSectionEqAt]

theorem slotSectionEq_at (h : Γ ⊢[PRAAx] slotSectionEq D E l a m b)
    (hr : Γ ⊢[PRAAx] lt r a) (ht : Γ ⊢[PRAAx] lt t b) :
    Γ ⊢[PRAAx] matEq (slotSection D l a m b r t) (slotSection E l a m b r t) l m := by
  ipra_elim h at r with [hr] using [slotSectionEq,subst_slotSectionEqAt]
    at t with [ht] using [slotSectionEqAt,subst_matEq,subst_slotSection]

theorem slotSectionEq_cell {i j : PTm n} (h : Γ ⊢[PRAAx] slotSectionEq D E l a m b)
    (hi : Γ ⊢[PRAAx] lt i l) (hj : Γ ⊢[PRAAx] lt j (a*(m*b))) :
    Γ ⊢[PRAAx] rationalEq (cell D i j) (cell E i j) := by
  ipra_obtain ⟨hr,hk,e⟩ := tensorIndex_parts hj
  ipra_obtain ⟨hv,ht,f⟩ := tensorIndex_parts hk
  have u := e.eqTrans (congrAdd (.eqRefl _) f)
  refine RationalArgmin.rationalEq_congr (cell_congr (.eqRefl D) (.eqRefl i) u.eqSymm)
    (cell_congr (.eqRefl E) (.eqRefl i) u.eqSymm) ?_
  exact ipra_chain rationalEq_trans with rationalEq_symm [← slotSection_at D hr ht hi hv,
    matEq_at (slotSectionEq_at h hr ht) hi hv,slotSection_at E hr ht hi hv]

theorem matEq_of_slotSections (h : Γ ⊢[PRAAx] slotSectionEq D E l a m b) :
    Γ ⊢[PRAAx] matEq D E l (a*(m*b)) := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_slotSectionEq,subst_ap2,subst_rationalEq,subst_cell]
  exact slotSectionEq_cell h hi hj

#print axioms slotSectionEq_at
#print axioms slotSectionEq_cell
#print axioms matEq_of_slotSections

end LeanProofs.IPRA.Analysis.RationalTensorPower
