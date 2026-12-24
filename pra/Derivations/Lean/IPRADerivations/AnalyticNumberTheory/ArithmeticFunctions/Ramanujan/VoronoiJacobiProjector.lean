import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPrefixProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiImageRows

/-! # Comparing the final projector with the Jacobi image

The full product U has its columns in the tested image. Conversely,
if B passes the tests, I − U kills it modulo q. Both statements
hold row by row, before using the left inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open Primes (prime)
open ModularArithmetic (jacobiBit)
open ModularArithmetic.Jacobi (splitRow imageRow)
open LeanProofs.IPRA.Analysis
open RationalIntegralBlocks (integerRect integer_mul integral_of_integer)
open RationalLocalModuleLength (peDivRect peDivRect_matMul_right)
open RationalMatrixAlgebra
open RationalMatrixValuation (actsLeft_complement subst_actsLeft row_kills_factor)
open RationalResidueProjector (complement complement_integer kills_left kills_right)
open RationalStarAlgebraTraceForm (isRatAlg inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M T m u L E e j v B : PTm n}

theorem mask_at_unit (q h j v : PTm n) (unit : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] primeMask q h M j v u ≐ jacobiBit q h M (rem (v*u) M) j :=
  (congrMul (.eqRefl _) (eqb_of_eq unit)).eqTrans (Common.mul_one_right _)

theorem selectors_image_row (j v : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hu : Γ ⊢[PRAAx] lt u M) (alg : Γ ⊢[PRAAx] isRatAlg E e m)
    (reg : Γ ⊢[PRAAx] inRegAlg E e m T) (ht : Γ ⊢[PRAAx] integerRect T m m)
    (slot : Γ ⊢[PRAAx] splitRow q h M T m L u) :
    Γ ⊢[PRAAx] imageRow q h M j v u L (selectors q h M j v T m M) m m := by
  unfold imageRow
  ipra_enter [unit,bit] with [hq,hh,level,hu,alg,reg,ht,slot]
  have row := slot.andE₁.impE unit
  have act := (selectors_read j v hq hh level hu (le_refl M) alg reg ht
    row.andE₁ row.andE₂).andE₂.impE hu
  have on := (mask_at_unit q h j v unit).eqTrans bit
  ipra_rw [on,monus_self] at act using [subst_actsLeft]
  exact row_kills_factor hq row.andE₁ act (rem_zero _)

theorem complement_image_row (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hu : Γ ⊢[PRAAx] lt u M) (alg : Γ ⊢[PRAAx] isRatAlg E e m)
    (reg : Γ ⊢[PRAAx] inRegAlg E e m T) (ht : Γ ⊢[PRAAx] integerRect T m m)
    (slot : Γ ⊢[PRAAx] splitRow q h M T m L u)
    (ib : Γ ⊢[PRAAx] integerRect B m m) (test : Γ ⊢[PRAAx] imageRow q h M j v u L B m m) :
    Γ ⊢[PRAAx] peDivRect q one (matMul L
      (matMul (complement (selectors q h M j v T m M) m) B m m m) one m m) one m := by
  ipra_cases eq_or_ne (gcd u M) one as [unit,off] with [hq,hh,level,hu,alg,reg,ht,slot,ib,test]
  · have l := slot.andE₁.impE unit
    have read := selectors_read j v hq hh level hu (le_refl M) alg reg ht l.andE₁ l.andE₂
    have act := actsLeft_complement hq (mask_complement q h M j v u) (read.andE₂.impE hu)
    ipra_cases mask_bit q h M j v u as [no,yes] with [hq,ib,act,l,unit,test]
    · exact kills_left hq ib (row_kills_factor hq l.andE₁ act ((rem_of_eq no).eqTrans (rem_zero q)))
    · exact kills_right hq ib act ((test.impE unit).impE ((mask_at_unit _ _ _ _ unit).eqSymm.eqTrans yes))
  · have iu := (selectors_closed q h M j v M alg reg ht).andE₁
    exact peDivRect_matMul_right hq (slot.andE₂.impE off)
      (integral_of_integer hq (integer_mul (complement_integer iu) ib))

#print axioms mask_at_unit
#print axioms selectors_image_row
#print axioms complement_image_row

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
