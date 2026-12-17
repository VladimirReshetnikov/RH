import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMeasuredInverse
import IPRADerivations.Analysis.Polynomials.Products.RationalConstantChange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeasuredReadout

/-! # Recover the selected supports from the orbit measurement

The integer recovery map of a measurement returns its local frame.
Undo that frame after the graph change. Only the inverse frame needs
a local weight, independently of the selected basis. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing.Readout

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalConstantMatrix (constantTable constant_graph_of_left)
open RationalFullRankSolver (leftInverse)
open RationalGraphColumns (changeTable S measured_inverse)
open RationalIntegralColumns (weightedTail)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matMul integralRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U : PTm 2} {g : Readout n}
variable {p b R L X N y A B r d : PTm n}

def inverseBound (g : Readout n) (p b X : PTm n) :=
  integralRect p (scaleMat b (leftInverse g.F X X) X X) X X

theorem changed_support (hp : Γ ⊢[PRAAx] prime p)
    (target : Γ ⊢[PRAAx] g.checks U p R L X N y)
    (inv : Γ ⊢[PRAAx] g.inverseBound p b X)
    (eq : Γ ⊢[PRAAx] constantTable A B X r d) :
    Γ ⊢[PRAAx] weightedTail p b (changeTable A (S (matMul R B L X r) L r) X r r d) X zero r d := by
  ipra_rcases g.recovery target as ⟨full,back,int⟩
  have e := measured_inverse hp full back int inv
  exact constant_graph_of_left hp eq e.andE₁ e.andE₂

#print axioms changed_support

end LeanProofs.IPRA.Analysis.RationalLocalClearing.Readout
