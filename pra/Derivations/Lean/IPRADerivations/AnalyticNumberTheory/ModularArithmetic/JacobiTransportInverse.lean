import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingRetraction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiRowInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiSplitTransport

/-! # Invertibility from transported split rows

If HJ has a left inverse R, associativity makes RH a left inverse
of J. The inverse of the normalized row table is exact, although
the rows need only satisfy their tests modulo q. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open Totient (phi)
open LeanProofs.IPRA.Analysis
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMetricPairing (nonzero_det_of_left_inverse)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M T C J X v m H : PTm n}

theorem transport_nonzero (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (size : Γ ⊢[PRAAx] le m (phi M))
    (ic : Γ ⊢[PRAAx] integerRect C m m) (iv : Γ ⊢[PRAAx] integralRect q v m one)
    (ij : Γ ⊢[PRAAx] integralRect q J m m)
    (law : Γ ⊢[PRAAx] matEq (matMul T J m m m) (matMul J C m m m) m m)
    (read : Γ ⊢[PRAAx] matEq (matMul J v m m one) X m one)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H) (norm : Γ ⊢[PRAAx] normalized q M H X m) :
    Γ ⊢[PRAAx] nonzero (determinant J m) := by
  have transported := transport_rows hq ij law read rows norm
  have inv := row_inverse hq hh level size ic iv transported.andE₁ transported.andE₂
  let R := rowInverse q h M C v m (matMul H J M m m)
  exact nonzero_det_of_left_inverse (matMul R H m M m) J m
    (matEq_trans (matMul_assoc R H J m M m m) inv.andE₂)

#print axioms transport_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
