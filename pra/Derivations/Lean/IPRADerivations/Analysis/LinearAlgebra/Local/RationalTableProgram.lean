import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableProduct
import IPRADerivations.Core.MultiSums

/-! # One multiplication program for a list of kernels

At factor address t, read the two multipliers and modulus. The
program uses the same order, reference ideal, capacity coefficient
and cutoff at every address. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

structure ClassTable where
  E : PTm 1
  e : PTm 1
  d : PTm 1
  D : PTm 1
  A : PTm 1
  C : PTm 1
  v : PTm 1
  T : PTm 2
  S : PTm 2
  m : PTm 2

namespace ClassTable

variable (b : ClassTable)

def left (t : PTm 1) := inst2 b.T t (var 0)
def right (t : PTm 1) := inst2 b.S t (var 0)
def modulus (t : PTm 1) := inst2 b.m t (var 0)
def degree (t : PTm 1) := kernelDegree b.E b.A b.d (b.left t) (b.modulus t)
def count := rowTotal b.E b.e b.d b.D b.v b.v
def limit := b.C * b.v
def test (t l : PTm 1) := indexTest b.E b.e b.d b.D (b.left t) (b.modulus t) b.v l
def mul (t l : PTm 1) :=
  tableProduct b.E b.e b.d b.D b.A (b.left t) (b.right t) (b.modulus t) b.C b.v l

def tableProducts : PTm 3 :=
  let lift (u : PTm 1) : PTm 3 := inst1 u (var 2)
  let read (u : PTm 2) : PTm 3 := inst2 u (var 0) (var 2)
  tableProduct (lift b.E) (lift b.e) (lift b.d) (lift b.D) (lift b.A)
    (read b.T) (read b.S) (read b.m) (lift b.C) (lift b.v) (var 1)

theorem tableProducts_at (t l : PTm 1) :
    inst3 b.tableProducts t l (var 0) = b.mul t l := by
  simp only [inst3,tableProducts,subst_tableProduct,subst_inst1,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,inst1_var]
  rfl

#print axioms tableProducts_at

end ClassTable
end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
