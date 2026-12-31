import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiSlotDimension

/-! # Uniform row tests for the norm projectors

Bind the label and the integral row inside the object language.
After a change of parameters the row can therefore still be
chosen independently of the prime certificate. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Algebra.QuadraticPrimitive (inverse)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalDoubleCoset (slotReads subst_slotReads)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalMatrixAlgebra
open ReducedResidues (below label_unit)
open RationalIntegralBlocks (integral_of_integer)
open RationalKroneckerProduct (integralRect_matKron)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalNormRows (conjugatePair subst_conjugatePair subst_pair)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def normLabelTests (p E C N m s M H r Q j : PTm n) :=
  Fm.all (integralRect (Syn.shift p) (var 0) one (Syn.shift r) ⟶
    integralRect (Syn.shift p) (normSlotRow (Syn.shift M) (Syn.shift H)
      (Syn.shift m) (var 0) (Syn.shift r) (Syn.shift Q) (Syn.shift j)) one (Syn.shift N) ⋏
    slotReads normSlots (Syn.shift p) (Syn.shift E) (Syn.shift C) (Syn.shift N)
      (Syn.shift m) (Syn.shift s) (normSlotRow (Syn.shift M) (Syn.shift H)
        (Syn.shift m) (var 0) (Syn.shift r) (Syn.shift Q) (Syn.shift j)) (Syn.shift j))

def normTests (p E C N m s M H r Q : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    normLabelTests (Syn.shift p) (Syn.shift E) (Syn.shift C) (Syn.shift N)
      (Syn.shift m) (Syn.shift s) (Syn.shift M) (Syn.shift H) (Syn.shift r) (Syn.shift Q) (var 0))

ipra_subst normLabelTests [subst_integralRect,subst_slotReads,subst_normSlotRow]
ipra_subst normTests [subst_normLabelTests]

variable {p h M T m r H X E a C P Q k N s j K : PTm n} {v u err : ZT n}

theorem norm_test_at (b : Γ ⊢[PRAAx] normTests p E C N m s M H r Q)
    (hj : Γ ⊢[PRAAx] lt j m) (ik : Γ ⊢[PRAAx] integralRect p K one r) :
    Γ ⊢[PRAAx] integralRect p (normSlotRow M H m K r Q j) one N ⋏
      slotReads normSlots p E C N m s (normSlotRow M H m K r Q j) j := by
  ipra_specialize b at j as l with [hj] using [normTests,subst_normLabelTests]
  ipra_specialize l at K as f with [ik] using
    [normLabelTests,subst_integralRect,subst_slotReads,subst_normSlotRow]
  exact f

theorem norm_row_integral (e : Γ ⊢[PRAAx] m*r ≐ N)
    (d : Γ ⊢[PRAAx] selectionData p h M T m H X E a C r)
    (pair : Γ ⊢[PRAAx] RationalNormRows.pair P Q N k ⋏ conjugatePair E a C N P Q)
    (ik : Γ ⊢[PRAAx] integralRect p K one r) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] integralRect p (normSlotRow M H m K r Q j) one N := by
  ipra_rw [← e] at pair using [subst_pair,subst_conjugatePair]
  ipra_rw [← e] using [subst_integralRect]
  ipra_obtain ⟨hp,_,_,size,_,_,rows,_⟩ := d
  have pj := lt_of_lt_of_le hj size
  have left := ((split_at rows (below _ _ pj)).andE₁.impE (label_unit pj)).andE₁
  have row := integralRect_matKron _ _ _ _ _ _ _ hp left ik
  ipra_rw [one_mul one] at row using [subst_integralRect]
  exact integralRect_matMul _ _ _ _ _ _ hp row (integral_of_integer hp pair.andE₁.andE₂.andE₁)

theorem norm_tests (e : Γ ⊢[PRAAx] m*r ≐ N)
    (d : Γ ⊢[PRAAx] selectionData p h M T m H X E a C r)
    (div : Γ ⊢[PRAAx] dvd p k)
    (pair : Γ ⊢[PRAAx] RationalNormRows.pair P Q N k ⋏ conjugatePair E a C N P Q)
    (tr : Γ ⊢[PRAAx] matEq (matAdd P Q N N)
      (scaleMat (normalize v one) (identityMat N) N N) N N)
    (inv : Γ ⊢[PRAAx] inverse v k u err) :
    Γ ⊢[PRAAx] normTests p E C N m (normSlotArgs p h M T m r Q (normalize u one)) M H r Q := by
  unfold normTests normLabelTests
  ipra_enter [hj,ik] with [e,d,div,pair,tr,inv] using [subst_selectionData,dvd,rem,subst_ap2,
    subst_pair,subst_conjugatePair,subst_matEq,subst_matAdd,subst_scaleMat,subst_identityMat,
    subst_normalize,inverse,ZT.subst_eq,ZT.subst_mul,ZT.subst_add,ZT.subst_ofNat,
    subst_slotReads,subst_normSlotArgs,subst_integralRect,subst_normSlotRow]
  exact .andI (norm_row_integral e d pair ik hj) (slot_reads_at e d div pair tr inv ik hj)

#print axioms subst_normLabelTests
#print axioms subst_normTests
#print axioms norm_test_at
#print axioms norm_row_integral
#print axioms norm_tests

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
