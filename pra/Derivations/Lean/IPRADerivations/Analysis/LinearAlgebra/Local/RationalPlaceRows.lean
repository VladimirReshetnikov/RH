import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianRowTest
import IPRADerivations.Core.QuaternaryTerms

/-! # A rectangular family of integral row pairs -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianL1 (norm1)
open RationalRowEvaluation (evaluate subst_evaluate)

/-- Two row programs, indexed by the same pair of indices as the seed units. -/
structure PlaceRows where
  realPart : PTm 3
  imagPart : PTm 3

def PlaceRows.real (g : PlaceRows) (i j : PTm 1) := inst3 g.realPart i j (var 0)
def PlaceRows.imag (g : PlaceRows) (i j : PTm 1) := inst3 g.imagPart i j (var 0)

def PlaceRows.read (g : PlaceRows) (d : PTm 1) : PTm 4 :=
  evaluate (inst3 g.realPart (var 0) (var 1) (var 3)) (inst3 g.imagPart (var 0) (var 1) (var 3))
    (inst1 d (var 3)) (var 2)

theorem PlaceRows.read_at (g : PlaceRows) (d i j v : PTm 1) :
    inst4 (g.read d) i j v (var 0) = evaluate (g.real i j) (g.imag i j) d v := by
  simp only [inst4,read,real,imag,subst_evaluate,subst_inst3,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,inst1_var]

def PlaceRows.tests (g : PlaceRows) (M : PRAModel) (x : M.V) (p : OrderProgram)
    (n q Q L Δ : PTm 1) : Prop :=
  ∀ i j, lt i n ∈ theory M x → lt j q ∈ theory M x →
    GaussianRowTest M x p (g.real i j) (g.imag i j) Q L Δ

def PlaceRows.detects (g : PlaceRows) (M : PRAModel) (x : M.V) (p : OrderProgram)
    (n q R : PTm 1) : Prop :=
  ∀ {v}, UnitColumn M x p v →
    ∃ i j, lt i n ∈ theory M x ∧ lt j q ∈ theory M x ∧
      le (R * unitSize p.d p.D v) (norm1 (evaluate (g.real i j) (g.imag i j) p.d v)) ∈ theory M x

#print axioms PlaceRows.read_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
