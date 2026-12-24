import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeFactorRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiSplitRows

/-! # The image test at an individual split place

A unit index contributes a constraint exactly when its translated
Jacobi bit is one. Every integral image satisfies the constraint.
Conversely it makes the companion product divisible at this place. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalLocalInversion (scaleMat)
open RationalLocalModuleLength (peDivRect subst_peDivRect peDivRect_matMul_right peDivRect_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixValuation (row_kills_factor row_quotient)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M u T m L j v B X r : PTm n}

def imageRow (q h M j v u L B m r : PTm n) :=
  (gcd u M ≐ one) ⟶ (jacobiBit q h M (rem (v*u) M) j ≐ one) ⟶
    peDivRect q one (matMul L B one m r) one r

ipra_subst imageRow [↓Gcd.subst_gcd,subst_jacobiBit,rem,subst_ap2,subst_peDivRect,subst_matMul]

theorem image_row (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hm : Γ ⊢[PRAAx] le two M) (uv : Γ ⊢[PRAAx] gcd v M ≐ one)
    (hj : Γ ⊢[PRAAx] neg (dvd M j)) (ht : Γ ⊢[PRAAx] integralRect q T m m)
    (slot : Γ ⊢[PRAAx] splitRow q h M T m L u)
    (ix : Γ ⊢[PRAAx] integralRect q X m r)
    (eq : Γ ⊢[PRAAx] matEq (matMul (jacobiMatrix q j v T m) X m m r) B m r) :
    Γ ⊢[PRAAx] imageRow q h M j v u L B m r := by
  unfold imageRow
  ipra_enter [uu,bit] with [hq,hh,level,hm,uv,hj,ht,slot,ix,eq]
  have l := slot.andE₁.impE uu
  have read := matrix_residues hq hh level hm uu uv hj ht l.andE₁ l.andE₂
  have zeroAt := (translated_zero_iff q h M j v u).iffMpr bit
  have off := (rem_of_eq (M := q) zeroAt).eqTrans (rem_zero q)
  have kill := row_kills_factor hq l.andE₁ read.andE₁ off
  exact peDivRect_congr_matEq hq (matEq_trans (matMul_congr_right L one m r (matEq_symm eq))
    (matEq_symm (matMul_assoc _ _ _ _ _ _ _))) (peDivRect_matMul_right hq kill ix)

theorem quotient_row (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hm : Γ ⊢[PRAAx] le two M) (uv : Γ ⊢[PRAAx] gcd v M ≐ one)
    (hj : Γ ⊢[PRAAx] neg (dvd M j)) (ht : Γ ⊢[PRAAx] integralRect q T m m)
    (slot : Γ ⊢[PRAAx] splitRow q h M T m L u)
    (ic : Γ ⊢[PRAAx] integralRect q (companionMatrix q j v T m) m m)
    (ib : Γ ⊢[PRAAx] integralRect q B m r)
    (fac : Γ ⊢[PRAAx] matEq (matMul (jacobiMatrix q j v T m) (companionMatrix q j v T m) m m m)
      (scaleMat (natCode q) (identityMat m) m m) m m)
    (target : Γ ⊢[PRAAx] imageRow q h M j v u L B m r) :
    Γ ⊢[PRAAx] peDivRect q one (matMul L (matMul (companionMatrix q j v T m) B m m r) one m r)
      one r := by
  ipra_cases eq_or_ne (gcd u M) one as [uu,off] with [hq,hh,level,hm,uv,hj,ht,slot,ic,ib,fac,target]
  · have l := slot.andE₁.impE uu
    have read := matrix_residues hq hh level hm uu uv hj ht l.andE₁ l.andE₂
    have small := Euler.rem_small hq.andE₁ (translated_residue_lt h M j v u hq)
    refine row_quotient hq fac l.andE₁ ic ib read.andE₁ read.andE₂ ?_
    exact .impI ((target.impE uu).wk.impE ((translated_zero_iff q h M j v u).iffMp
      (small.wk.eqSymm.eqTrans .hyp0)))
  · exact peDivRect_matMul_right hq (slot.andE₂.impE off)
      (integralRect_matMul _ _ _ _ _ _ hq ic ib)

#print axioms subst_imageRow
#print axioms image_row
#print axioms quotient_row

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
