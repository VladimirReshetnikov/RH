import IPRADerivations.Foundations.BoundedInduction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeStabilizerBit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMatrixBits

/-! # Compile the catalogue of integral form and scalar residues -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalIntegralBlocks (integerRect)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit bit_subst bit_nonzero_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_bounded integerRect (X q t) as integerRectB formula_integerRectB
ipra_bounded matchesType (G J H T M q h) as matchesTypeB formula_matchesTypeB
  using [RationalSplitColumn.OrbitMap.formula_integerB, formula_integerRectB]

private def sourceTest : BFm 7 :=
  matchesTypeB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)

def sourceBit (G J H T M q h : PTm n) := bit sourceTest ![G,J,H,T,M,q,h]

ipra_subst sourceBit [bit_subst]

theorem sourceBit_iff (G J H T M q h : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (neg (sourceBit G J H T M q h ≐ zero)) (matchesType G J H T M q h) := by
  have eq := bit_nonzero_iff (Γ := Γ) sourceTest ![G,J,H,T,M,q,h]
  rw [sourceTest,formula_matchesTypeB,subst_matchesType] at eq
  exact eq

#print axioms sourceBit_iff

end LeanProofs.IPRA.Analysis.RationalLatticeBox
