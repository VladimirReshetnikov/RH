import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiImageCriterion

/-! # An exact solution and its integrality test for a split Jacobi sum

The canonical quotient X = C B / q always solves J X = B. For
integer B, this quotient is integral precisely when the vanishing
tests at the selected split rows hold. The hypotheses concern the
field, cyclic action, and split rows and contain no product identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField)
open RationalCyclicAction (power)
open RationalIntegralBlocks (integerRect integral_of_integer primeSolution prime_solution)
open RationalLevelPrefix (nextRow)
open RationalLocalModuleLength (peDivRect)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt)
open RationalStarAlgebraTraceForm (inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M T m H R j v E e B r : PTm n}

theorem split_solution (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hm : Γ ⊢[PRAAx] le two M) (unit : Γ ⊢[PRAAx] gcd v M ≐ one)
    (hj : Γ ⊢[PRAAx] neg (dvd M j)) (next : Γ ⊢[PRAAx] neg (dvd M (succ j)))
    (field : Γ ⊢[PRAAx] isRatField E e m) (reg : Γ ⊢[PRAAx] inRegAlg E e m T)
    (ht : Γ ⊢[PRAAx] integerRect T m m)
    (period : Γ ⊢[PRAAx] matEq (power T m M) (identityMat m) m m)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H)
    (live : Γ ⊢[PRAAx] neg (peDivRect q one (nextRow H one m) one m))
    (ir : Γ ⊢[PRAAx] integralRect q R m M)
    (sep : Γ ⊢[PRAAx] modAt q one (matMul R H m M m) (identityMat m) m m)
    (ib : Γ ⊢[PRAAx] integerRect B m r) :
    let X := primeSolution q (companionMatrix q j v T m) B m m r
    Γ ⊢[PRAAx] matEq (matMul (jacobiMatrix q j v T m) X m m r) B m r ⋏
      Fm.iff (integerRect X m r) (imageTest q h M j v H B m r) := by
  have fac := product_of_rows hq hh level hm unit hj next field reg ht period rows live
  have solve := prime_solution B r hq fac
  have it := integral_of_integer hq ht
  have ic := (matrix_integers q j v ht).andE₂
  refine .andI solve (.iffI (.impI ?_) (.impI ?_))
  · exact image_test hq.wk hh.wk level.wk hm.wk unit.wk hj.wk it.wk rows.wk
      (integral_of_integer hq.wk .hyp0) solve.wk
  · exact (image_solve hq.wk hh.wk level.wk hm.wk unit.wk hj.wk it.wk rows.wk ir.wk
      sep.wk ic.wk ib.wk fac.wk .hyp0).andE₁

#print axioms split_solution

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
