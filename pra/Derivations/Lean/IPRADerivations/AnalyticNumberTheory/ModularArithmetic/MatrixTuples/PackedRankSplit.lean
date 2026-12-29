import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTraceSplit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSmallTrace

/-! # The rank test for a scaled projector

For a polynomial value with trace pᵃ r the two trace tests follow
from 0 < r < m and m < p^(3a+1). Only the scaled projector law
requires twice the working precision. -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 21500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra (matMul matEq)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalMatrixValuation (modAt eqAt small_nat_not_atLeast small_gap_not_atLeast)
open RationalPrimeSumFloor (subst_atLeast)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a m r A : PTm n}

theorem traceSplit_of_rank (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] le one r) (hrm : Γ ⊢[PRAAx] lt r m)
    (hs : Γ ⊢[PRAAx] lt m (pw p (a+(a+(a+one)))))
    (sq : Γ ⊢[PRAAx] modAt p (pieceDepth a + pieceDepth a)
      (matMul A A m m m) (scaleMat (natCode (pw p a)) A m m) m m)
    (tr : Γ ⊢[PRAAx] matTrace A m ≐ natCode (pw p a*r)) :
    Γ ⊢[PRAAx] traceSplit p a m A := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) a
  have low := Common.one_le_mul _ _ pos hr
  have high := Order.mul_lt_mul_left pos hrm
  have bound : Γ ⊢[PRAAx] lt (pw p a*m) (pw p (pieceDepth a)) :=
    lt_congr (.eqRefl _) (pw_add _ _ _).eqSymm (Order.mul_lt_mul_left pos hs)
  refine .andI sq ?_
  ipra_rw [tr] using [subst_atLeast,RationalDivision.subst_subtract]
  exact .andI (small_nat_not_atLeast (k := pieceDepth a) hp low (lt_of_le_of_lt (le_of_lt high) bound))
    (small_gap_not_atLeast (k := pieceDepth a) hp high (lt_of_le_of_lt (Common.monus_le_self _ _) bound))

theorem traceSplit_of_projector (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] le one r) (hrm : Γ ⊢[PRAAx] lt r m)
    (hs : Γ ⊢[PRAAx] lt m (pw p (a+(a+(a+one)))))
    (sq : Γ ⊢[PRAAx] matEq (matMul A A m m m) (scaleMat (natCode (pw p a)) A m m) m m)
    (tr : Γ ⊢[PRAAx] matTrace A m ≐ natCode (pw p a*r)) :
    Γ ⊢[PRAAx] traceSplit p a m A :=
  traceSplit_of_rank hp hr hrm hs (eqAt hp sq) tr

#print axioms traceSplit_of_rank
#print axioms traceSplit_of_projector

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
