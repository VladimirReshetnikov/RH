import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Cancellation.GaussianRowBounds

/-! One integer count supplies the character part of both level tests.
The denominator is shared by the two residue groups. The trace
identities are along the axes of their product. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum_canonical)
open SpreadLevelProduct (Factor first second data product)

structure Program (n : ℕ) where
  left : Factor n
  right : Factor n
  character : PTm 2
  inverse : PTm 2
  multiply : PTm 2
  divide : PTm 2
  shift : PTm 2
  undo : PTm 2
  length : PTm 2
  charge : PTm 2
  denominator : PTm n
  input : PTm n
  parameters : PTm n

namespace Program

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Program n)

def size := a.left.size*a.right.size

def checks (b d : PTm n) :=
  let G := a.size
  let p := product a.left.perm a.right.perm
  let w := data a.right.size (a.left.parameters b d) (a.right.parameters b d)
  a.left.conditions a.character first G b d a.right.size a.input ⋏
  a.right.conditions a.character second G b d a.right.size a.input ⋏
  action p a.inverse a.multiply a.divide G G w a.input ⋏
  le one a.denominator ⋏
  le (ap2 (sumF a.charge) G a.parameters) (a.denominator*(G*two)) ⋏
  rowChecks (entry a.character p) a.shift a.undo a.length a.charge G G a.denominator
    a.parameters (table G w a.input)

theorem level_tests (b d : PTm n) (h : Γ ⊢[PRAAx] a.checks b d) :
    Γ ⊢[PRAAx] (a.left.level a.size).tests b d ⋏ (a.right.level a.size).tests b d := by
  dsimp only [checks] at h
  ipra_rcases h as ⟨left,right,act,hd,cost,rows⟩
  have bound := from_rows _ _ _ _ _ _ _ _ _ _ rows
  exact levels a.left a.right a.character a.inverse a.multiply a.divide b d a.input
    left right act (pay _ _ _ _ hd (sum_canonical _ _ _) bound cost)

#print axioms level_tests

end Program
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
