import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiNormSlots

/-! # Reading the projectors on the conjugate factor

For an integral row K on the last tensor factor, take the selected
unit row tensored with K, then multiply on the right by Q. This
avoids a choice of coordinate on the quadratic component. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Algebra.QuadraticPrimitive (inverse)
open ReducedResidues (label subst_label below label_unit)
open RationalKroneckerProduct (matKron subst_matKron integralRect_matKron)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalDoubleCoset (slotReads subst_slotOn norm_selection_on_factor)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalNormRows (conjugatePair subst_conjugatePair subst_pair)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def normSlotRow (M H m K r Q j : PTm n) :=
  matMul (matKron (nextRow H (label M j) m) K one m one r) Q one (m*r) (m*r)

ipra_subst normSlotRow [subst_matMul,subst_matKron,subst_nextRow,subst_label]

variable {p h M T m r H X E a C P Q k : PTm n} {v u err : ZT n}

theorem norm_slot_reads {K j : PTm n} (d : Γ ⊢[PRAAx] selectionData p h M T m H X E a C r)
    (div : Γ ⊢[PRAAx] dvd p k) (pq : Γ ⊢[PRAAx] RationalNormRows.pair P Q (m*r) k)
    (cg : Γ ⊢[PRAAx] conjugatePair E a C (m*r) P Q)
    (tr : Γ ⊢[PRAAx] matEq (matAdd P Q (m*r) (m*r))
      (scaleMat (normalize v one) (identityMat (m*r)) (m*r) (m*r)) (m*r) (m*r))
    (inv : Γ ⊢[PRAAx] inverse v k u err)
    (ik : Γ ⊢[PRAAx] integralRect p K one r) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] slotReads normSlots p E C (m*r) m (normSlotArgs p h M T m r Q (normalize u one))
      (normSlotRow M H m K r Q j) j := by
  unfold slotReads
  ipra_enter [hi] with [d,div,pq,cg,tr,inv,ik,hj] using [subst_selectionData,dvd,rem,subst_ap2,subst_pair,
    subst_conjugatePair,subst_matEq,subst_matAdd,subst_scaleMat,subst_identityMat,
    subst_normalize,inverse,ZT.subst_eq,ZT.subst_mul,ZT.subst_add,ZT.subst_ofNat,
    subst_slotOn,subst_inst2,subst_normSlotArgs,subst_integralRect,subst_normSlotRow,subst_eqb]
  ipra_rw [norm_slot] using [subst_slotOn]
  ipra_obtain ⟨hp,hh,level,size,it,ix,rows,norm,b,rt⟩ := d
  have sel := slot_selector hp hh level size it ix rows norm b.andE₂.andE₁.andE₁.andE₁ rt hi
  have act := slot_selector_action hp hh level size it rows ik hi hj
  have pj := lt_of_lt_of_le hj size
  have left := ((split_at rows (below _ _ pj)).andE₁.impE (label_unit pj)).andE₁
  have row := integralRect_matKron _ _ _ _ _ _ _ hp left ik
  ipra_rw [one_mul one] at row using [subst_integralRect]
  exact norm_selection_on_factor hp div b pq cg tr inv sel.andE₁ sel.andE₂.andE₁ row act

#print axioms subst_normSlotRow
#print axioms norm_slot_reads

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
