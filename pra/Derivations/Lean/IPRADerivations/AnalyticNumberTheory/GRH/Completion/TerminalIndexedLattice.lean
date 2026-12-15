import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedPrice
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralMatrixIteration

/-! Re-export RationalIntegralMatrixIteration for the determinant argument. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedLattice

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix)
open RationalMatrixProductDeterminant (product)
open RationalPrimeValuation (ratio)
open TerminalCrossScalar (rows)
open TerminalLocalIndex (allowance repetitions)
open TerminalLocalRemainder (iterate)

export LeanProofs.IPRA.Analysis.RationalIntegralMatrixIteration
  (at_cell compose walk subst_walk start advance integral_walk readback
   output)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def test (p F m G S v B H U : PTm n) (a : ZT n) :=
  let j := repetitions m v
  let t := allowance m v a
  let X := iterate (rows F m) (rows G m) m (ratio p t.pos t.neg) (j*S)
  integralMatrix p B m ⋏ integralMatrix p H m ⋏ integralMatrix p U m ⋏
    readback X (product B (walk H U m j) m) m

theorem digits (p F m G S v B H U : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] test p F m G S v B H U a) :
    Γ ⊢[PRAAx] TerminalIndexedPrice.digits p F m G S v a := by
  unfold test at h
  ipra_rcases h as ⟨b,h,u,e⟩
  exact output _ _ _ _ _ _ _ hp b h u e

#print axioms digits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedLattice
