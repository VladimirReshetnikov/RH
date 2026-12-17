import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMeasuredInverse
import IPRADerivations.Analysis.Polynomials.Products.RationalConstantChange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisMeasurement

/-! # Recover the selected supports from the orbit measurement

The integer recovery map of a measurement returns its local frame.
Undo that frame after the graph change. Only the inverse frame needs
a local weight, independently of the selected basis. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Measurement

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalConstantMatrix (constantTable constant_graph_of_left)
open RationalFullRankSolver (leftInverse)
open RationalGraphColumns (changeTable S measured_inverse)
open RationalIntegralColumns (weightedTail)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matMul integralRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U : PTm 2} {g : Measurement n}
variable {p b R L X N y A B r d : PTm n}

def inverseBound (g : Measurement n) (p b X : PTm n) :=
  integralRect p (scaleMat b (leftInverse (g.frame p) X X) X X) X X

theorem changed_support (hp : Γ ⊢[PRAAx] prime p)
    (target : Γ ⊢[PRAAx] g.checks U p R L X N y)
    (inv : Γ ⊢[PRAAx] g.inverseBound p b X)
    (eq : Γ ⊢[PRAAx] constantTable A B X r d) :
    Γ ⊢[PRAAx] weightedTail p b (changeTable A (S (matMul R B L X r) L r) X r r d) X zero r d := by
  have full := (g.measured_frame hp target).andE₁
  unfold checks at target
  ipra_rcases target as ⟨_,_,_,_,_,_,_,_,back,_,int⟩
  have e := measured_inverse hp full back int inv
  exact constant_graph_of_left hp eq e.andE₁ e.andE₂

#print axioms changed_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Measurement
