import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiImageRows

/-! # Image of a Jacobi matrix at a split prime

Assume the rows separate modulo q and the companion identity holds.
Then J X = B has an integral solution exactly when the rows selected by
the Jacobi bits kill B modulo q. In this case C B / q is a solution. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalIntegralBlocks (integerRect integral_of_integer primeSolution prime_solution solution_integer)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalLocalModuleLength (subst_peDivRect)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt rowsDivisible separate_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M T m H R j v B X r : PTm n}

def imageTest (q h M j v H B m r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    imageRow (Syn.shift q) (Syn.shift h) (Syn.shift M) (Syn.shift j) (Syn.shift v) (var 0)
      (nextRow (Syn.shift H) (var 0) (Syn.shift m)) (Syn.shift B) (Syn.shift m) (Syn.shift r))

ipra_subst imageTest [subst_imageRow,subst_nextRow]

theorem image_test (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hm : Γ ⊢[PRAAx] le two M) (uv : Γ ⊢[PRAAx] gcd v M ≐ one)
    (hj : Γ ⊢[PRAAx] neg (dvd M j)) (ht : Γ ⊢[PRAAx] integralRect q T m m)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H)
    (ix : Γ ⊢[PRAAx] integralRect q X m r)
    (eq : Γ ⊢[PRAAx] matEq (matMul (jacobiMatrix q j v T m) X m m r) B m r) :
    Γ ⊢[PRAAx] imageTest q h M j v H B m r := by
  unfold imageTest
  ipra_enter [hu] with [hq,hh,level,hm,uv,hj,ht,ix,eq] using [Fermat.subst_prime,
    ↓Gcd.subst_gcd,dvd,rem,subst_ap2,subst_integralRect,subst_matEq,subst_matMul,subst_jacobiMatrix]
  exact image_row hq hh level hm uv hj ht (rows.allOpen.wk.impE hu) ix eq

theorem image_solve (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hm : Γ ⊢[PRAAx] le two M) (uv : Γ ⊢[PRAAx] gcd v M ≐ one)
    (hj : Γ ⊢[PRAAx] neg (dvd M j)) (ht : Γ ⊢[PRAAx] integralRect q T m m)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H)
    (ir : Γ ⊢[PRAAx] integralRect q R m M)
    (sep : Γ ⊢[PRAAx] modAt q one (matMul R H m M m) (identityMat m) m m)
    (ic : Γ ⊢[PRAAx] integerRect (companionMatrix q j v T m) m m)
    (ib : Γ ⊢[PRAAx] integerRect B m r)
    (fac : Γ ⊢[PRAAx] matEq (matMul (jacobiMatrix q j v T m) (companionMatrix q j v T m) m m m)
      (scaleMat (RationalSignedInteger.natCode q) (identityMat m) m m) m m)
    (test : Γ ⊢[PRAAx] imageTest q h M j v H B m r) :
    let X := primeSolution q (companionMatrix q j v T m) B m m r
    Γ ⊢[PRAAx] integerRect X m r ⋏ matEq (matMul (jacobiMatrix q j v T m) X m m r) B m r := by
  refine .andI (solution_integer hq ic ib (separate_rows hq ir sep ?_)) (prime_solution B r hq fac)
  have c := integral_of_integer hq ic
  have b := integral_of_integer hq ib
  unfold rowsDivisible
  ipra_enter [hu] with [hq,hh,level,hm,uv,hj,ht,c,b,fac] using [Fermat.subst_prime,
    ↓Gcd.subst_gcd,dvd,rem,subst_ap2,subst_integralRect,subst_matEq,subst_matMul,subst_jacobiMatrix,
    subst_companionMatrix,subst_scaleMat,subst_identityMat,RationalSignedInteger.subst_natCode,
    subst_peDivRect,subst_nextRow]
  exact quotient_row hq hh level hm uv hj ht (rows.allOpen.wk.impE hu) c b fac
    (test.allOpen.wk.impE hu)

#print axioms subst_imageTest
#print axioms image_test
#print axioms image_solve

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
