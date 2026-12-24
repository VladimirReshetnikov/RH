import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.InterlacedSums
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.SignVariation
import IPRADerivations.Core.Pairing

/-! # Interlaced sign counts from a finite difference table

The j-th difference at position i is read at (j, ⟨i,x⟩). Its
nonpositivity bit uses the same convention at zeros everywhere.
The degree and the length of the line are both arithmetic terms. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.IntOrder (selector)
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open NaturalDistance

def differences (M : PRAModel) (x : M.V) (f : ZT 2) (d N : PTm 1) : Prop :=
  ∀ i, lt i N ∈ theory M x →
    let a := pairT i (var 0)
    let b := pairT (succ i) (var 0)
    ZT.eq (entry f d a) (entry f d b) ∈ theory M x ∧
      ∀ j, lt j d ∈ theory M x →
        ZT.eq (entry f j b) (entry f j a + entry f (succ j) a) ∈ theory M x

def sign (f : ZT 2) : PTm 2 := inst2 (selector f) zero (pairT (var 0) (var 1))

def allowance (f : ZT 2) (d : PTm 1) : PTm 2 :=
  V (selector f) (inst1 d (var 1)) (pairT (var 0) (var 1))

theorem sign_at (f : ZT 2) (i : PTm 1) :
    inst2 (sign f) i (var 0) = inst2 (selector f) zero (pairT i (var 0)) := by
  unfold sign
  rw [inst2,subst_inst2,subst_pairT,ConciseIPRA.PTm.subst_zero]
  rfl

theorem allowance_at (f : ZT 2) (d i : PTm 1) :
    inst2 (allowance f d) i (var 0) = V (selector f) d (pairT i (var 0)) := by
  unfold allowance
  simp only [inst2,subst_V,subst_pairT,subst_inst1,Syn.subst_var,Matrix.cons_val_one,
    Matrix.cons_val_zero,inst1_var]

variable {M : PRAModel} {x : M.V} {f : ZT 2} {d N : PTm 1}

theorem differences.controls (h : differences M x f d N) :
    RowVariation.controls M x (sign f) (allowance f d) N (var 0) := by
  intro i hi
  simp only [sign_at,allowance_at]
  obtain ⟨last,rows⟩ := h i hi
  exact change _ _ _ _ last rows

theorem allowance_bound {Γ : List (Fm PTm 1)} (f : ZT 2) (d i : PTm 1) :
    Γ ⊢[PRAAx] le (inst2 (allowance f d) i (var 0)) d := by
  rw [allowance_at]
  exact selector_bound _ _ _

theorem differences.interlaced (h : differences M x f d N) (a b w : PTm 2) (L : PTm 1)
    (inside : intervals M x a b w L N (var 0)) :
    le (absd (ap2 (sumF (sample (sign f) a)) L (var 0))
      (ap2 (sumF (sample (sign f) b)) L (var 0))) d ∈ theory M x := by
  ipra_derive [total := h.controls.interlaced a b w L inside]
  exact le_trans (le_add_right _ _) (le_trans total (allowance_bound _ _ _))

#print axioms differences.controls
#print axioms allowance_bound
#print axioms differences.interlaced

end LeanProofs.IPRA.Analysis.RowVariation
