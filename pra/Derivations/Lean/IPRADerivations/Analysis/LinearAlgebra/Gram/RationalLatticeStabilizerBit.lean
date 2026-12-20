import IPRADerivations.Foundations.BoundedInduction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeSourceInverse
import IPRADerivations.Foundations.BoundedRetention

/-! # Compile the four modular stabilizer tests to one bit -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit bit_subst bit_nonzero_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_bounded stabilizes (G J Z X M q t h) as stabilizesB formula_stabilizesB

private def test : BFm 8 :=
  stabilizesB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)

def stabilizerBit (G J Z X M q t h : PTm n) := bit test ![G,J,Z,X,M,q,t,h]

ipra_subst stabilizerBit [bit_subst]

theorem stabilizerBit_iff (G J Z X M q t h : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (neg (stabilizerBit G J Z X M q t h ≐ zero)) (stabilizes G J Z X M q t h) := by
  have eq := bit_nonzero_iff (Γ := Γ) test ![G,J,Z,X,M,q,t,h]
  rw [test,formula_stabilizesB,subst_stabilizes] at eq
  exact eq

#print axioms stabilizerBit_iff

end LeanProofs.IPRA.Analysis.RationalLatticeBox
