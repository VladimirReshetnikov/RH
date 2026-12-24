import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPaddedBound
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.DampedPrefix
import IPRADerivations.Core.PredecessorBounds

/-! # The size program for a bounded multiplication table

The monotonicity and the size bounds hold in every generated model
at every position in the reserved interval. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

def tableSizes (E e d D v : PTm 1) : PTm 2 :=
  paddedSize (inst1 E (var 1)) (inst1 e (var 1)) (inst1 d (var 1))
    (inst1 D (var 1)) (inst1 v (var 1)) (var 0)

theorem tableSizes_at (E e d D v r : PTm 1) :
    inst2 (tableSizes E e d D v) r (var 0) = paddedSize E e d D v r := by
  simp only [inst2,tableSizes,subst_paddedSize,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

variable {M : PRAModel} {x : M.V} {E e d D C : PTm 1}

theorem tableSizes_sorted (E e d D v N : PTm 1) :
    BinaryDamping.sorted M x (tableSizes E e d D v) N := by
  intro i _
  rw [tableSizes_at,tableSizes_at]
  ipra_derive []
  exact padded_mono _ _ _ _ _ (Common.predecessor_le i)

theorem tableSizes_bounds (v : PTm 1) (ord : orderData E e d D ∈ theory M x)
    (cap : le (tableFactor e d D) C ∈ theory M x) :
    ∀ r, lt r (C * v) ∈ theory M x →
      le one (inst2 (tableSizes E e d D v) r (var 0)) ∈ theory M x ∧
      lt r (C * inst2 (tableSizes E e d D v) r (var 0)) ∈ theory M x := by
  intro r hr
  rw [tableSizes_at]
  exact ⟨ipra_fact [a := ord,b := cap,c := hr] => (padded_bounds a b c).andE₁,
    ipra_fact [a := ord,b := cap,c := hr] => padded_index_bound a b c⟩

#print axioms tableSizes_at
#print axioms tableSizes_sorted
#print axioms tableSizes_bounds

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
