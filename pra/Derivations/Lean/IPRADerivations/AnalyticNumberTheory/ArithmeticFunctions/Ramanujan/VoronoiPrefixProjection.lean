import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiSelectorAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiSelectorProjection

/-! # The prefix projector and the next place

Modulo the split prime, each product U of selected factors is an
idempotent. For the next selector D the product (I − U)(I − D)
vanishes, even when the next place will be skipped. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open Primes (prime)
open ModularArithmetic.Jacobi (splitRows splitRow placeSelector subst_placeSelector selector_before)
open LeanProofs.IPRA.Analysis
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul integral_of_integer)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalLocalModuleLength (peDivRect subst_peDivRect peDivRect_matMul_right)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt subst_actsLeft actsLeft_complement
  rowsDivisible separate_rows rowSelector_integer)
open RationalResidueProjector
open RationalStarAlgebraTraceForm (isRatAlg inRegAlg subst_isRatAlg subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M T m i H R u L E e : PTm n}

theorem selectors_binary (j v : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hu : Γ ⊢[PRAAx] lt u M) (hi : Γ ⊢[PRAAx] le i M)
    (alg : Γ ⊢[PRAAx] isRatAlg E e m) (reg : Γ ⊢[PRAAx] inRegAlg E e m T)
    (ht : Γ ⊢[PRAAx] integerRect T m m) (slot : Γ ⊢[PRAAx] splitRow q h M T m L u) :
    Γ ⊢[PRAAx] binaryRow q (selectors q h M j v T m i) L m := by
  ipra_cases eq_or_ne (gcd u M) one as [unit,off] with [hq,hh,level,hu,hi,alg,reg,ht,slot]
  · have l := slot.andE₁.impE unit
    have read := selectors_read j v hq hh level hu hi alg reg ht l.andE₁ l.andE₂
    refine .orI₂ (.andI l.andE₁ ?_)
    ipra_cases lt_or_le u i as [before,later] with [read]
    · have act := read.andE₂.impE before
      ipra_cases mask_bit q h M j v u as [no,yes] with [act]
      · ipra_rw [no,monus_zero] at act using [subst_actsLeft]
        exact .orI₂ act
      · ipra_rw [yes,monus_self] at act using [subst_actsLeft]
        exact .orI₁ act
    · exact .orI₂ (read.andE₁.impE later)
  · exact .orI₁ (slot.andE₂.impE off)

theorem selectors_project (j v : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hi : Γ ⊢[PRAAx] le i M) (alg : Γ ⊢[PRAAx] isRatAlg E e m)
    (reg : Γ ⊢[PRAAx] inRegAlg E e m T) (ht : Γ ⊢[PRAAx] integerRect T m m)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H) (ir : Γ ⊢[PRAAx] integralRect q R m M)
    (inv : Γ ⊢[PRAAx] modAt q one (matMul R H m M m) (identityMat m) m m) :
    Γ ⊢[PRAAx] projects q (selectors q h M j v T m i) m := by
  refine projects_of_rows hq (selectors_closed q h M j v i alg reg ht).andE₁ ir inv ?_
  ipra_enter [hu] with [hq,hh,level,hi,alg,reg,ht] using [Fermat.subst_prime,subst_isRatAlg,
    subst_inRegAlg,subst_integerRect,subst_binaryRow,subst_selectors,subst_nextRow]
  exact selectors_binary _ _ hq hh level hu hi alg reg ht (rows.allOpen.wk.impE hu)

theorem mask_complement (q h M j v u : PTm n) :
    Γ ⊢[PRAAx] primeMask q h M j v u + monus one (primeMask q h M j v u) ≐ one := by
  ipra_cases mask_bit q h M j v u as [no,yes]
  · ipra_rw [no,monus_zero,zero_add]
  · ipra_rw [yes,monus_self,add_zero]

private theorem separate_step (j v : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hu : Γ ⊢[PRAAx] lt u M) (hi : Γ ⊢[PRAAx] lt i M)
    (alg : Γ ⊢[PRAAx] isRatAlg E e m) (reg : Γ ⊢[PRAAx] inRegAlg E e m T)
    (ht : Γ ⊢[PRAAx] integerRect T m m) (rows : Γ ⊢[PRAAx] splitRows q h M T m H) :
    let A := complement (selectors q h M j v T m i) m
    let B := complement (placeSelector q h T m i) m
    Γ ⊢[PRAAx] peDivRect q one (matMul (nextRow H u m) (matMul A B m m m) one m m) one m := by
  have ib := complement_integer (rowSelector_integer q (pw (ModularArithmetic.primitiveSeed q) (h*i)) ht)
  have slot := ModularArithmetic.Jacobi.split_at rows hu
  ipra_cases eq_or_ne (gcd u M) one as [unit,off] with [hq,hh,level,hu,hi,alg,reg,ht,slot,rows,ib]
  · have l := slot.andE₁.impE unit
    have read := selectors_read j v hq hh level hu (le_of_lt hi) alg reg ht l.andE₁ l.andE₂
    ipra_cases lt_or_le u i as [before,later] with [hq,hh,level,hi,ht,rows,unit,read,ib]
    · have kill := selector_before hq hh level ht rows hi before unit
      have act := read.andE₂.impE before
      exact kills_right hq ib (actsLeft_complement hq (mask_complement _ _ _ _ _ _) act) kill
    · exact kills_left hq ib (kills_complement hq (read.andE₁.impE later))
  · have ia := complement_integer (selectors_closed q h M j v i alg reg ht).andE₁
    exact peDivRect_matMul_right hq (slot.andE₂.impE off)
      (integral_of_integer hq (integer_mul ia ib))

theorem selectors_separate (j v : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hi : Γ ⊢[PRAAx] lt i M) (alg : Γ ⊢[PRAAx] isRatAlg E e m)
    (reg : Γ ⊢[PRAAx] inRegAlg E e m T) (ht : Γ ⊢[PRAAx] integerRect T m m)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H) (ir : Γ ⊢[PRAAx] integralRect q R m M)
    (inv : Γ ⊢[PRAAx] modAt q one (matMul R H m M m) (identityMat m) m m) :
    Γ ⊢[PRAAx] orthogonal q (complement (selectors q h M j v T m i) m)
      (complement (placeSelector q h T m i) m) m := by
  unfold orthogonal
  refine separate_rows hq ir inv ?_
  unfold rowsDivisible
  ipra_enter [hu] with [hq,hh,level,hi,alg,reg,ht,rows] using [Fermat.subst_prime,
    subst_isRatAlg,subst_inRegAlg,subst_integerRect,ModularArithmetic.Jacobi.subst_splitRows,
    subst_peDivRect,subst_nextRow,subst_matMul,subst_complement,subst_selectors,subst_placeSelector]
  exact separate_step _ _ hq hh level hu hi alg reg ht rows

#print axioms selectors_binary
#print axioms selectors_project
#print axioms mask_complement
#print axioms selectors_separate

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
