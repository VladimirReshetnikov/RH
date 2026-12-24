import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiSelectorProducts

/-! # The action of a prefix of the selected factors

A residue row is unchanged until its own index. From that step on,
the scalar is one minus the mask at the index. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open Primes (prime)
open ModularArithmetic (primitiveSeed subst_primitiveSeed selector_zero selector_one)
open LeanProofs.IPRA.Analysis
open RationalIntegralBlocks (integerRect subst_integerRect integral_of_integer)
open RationalMatrixAlgebra
open RationalMatrixValuation (actsLeft subst_actsLeft actsLeft_selector actsLeft_mul
  actsLeft_id actsLeft_congr)
open RationalStarAlgebraTraceForm (isRatAlg inRegAlg subst_isRatAlg subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M j v T m E e i u L b : PTm n}

private theorem other_step (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hu : Γ ⊢[PRAAx] lt u M) (hi : Γ ⊢[PRAAx] lt i M) (ne : Γ ⊢[PRAAx] neg (u ≐ i))
    (ht : Γ ⊢[PRAAx] integerRect T m m) (il : Γ ⊢[PRAAx] integralRect q L one m)
    (row : Γ ⊢[PRAAx] actsLeft q one T L m one (pw (primitiveSeed q) (h*u)))
    (int : Γ ⊢[PRAAx] integralRect q (selectors q h M j v T m i) m m)
    (prev : Γ ⊢[PRAAx] actsLeft q one (selectors q h M j v T m i) L m one b) :
    Γ ⊢[PRAAx] actsLeft q one (selectors q h M j v T m (succ i)) L m one b := by
  have keep := actsLeft_selector hq ht il row (selector_one hq hh level hu hi ne)
  have hit := actsLeft_congr hq (matEq_refl _ _ _) (one_mul b) (actsLeft_mul hq int keep prev)
  ipra_cases mask_bit q h M j v i as [off,on] with [prev,hit]
  · ipra_rw [selectors_skip _ _ off] using [subst_actsLeft]
    exact prev
  · ipra_rw [selectors_take _ _ on] using [subst_actsLeft]
    exact hit

private theorem own_step (hq : Γ ⊢[PRAAx] prime q)
    (ht : Γ ⊢[PRAAx] integerRect T m m) (il : Γ ⊢[PRAAx] integralRect q L one m)
    (row : Γ ⊢[PRAAx] actsLeft q one T L m one (pw (primitiveSeed q) (h*i)))
    (int : Γ ⊢[PRAAx] integralRect q (selectors q h M j v T m i) m m)
    (prev : Γ ⊢[PRAAx] actsLeft q one (selectors q h M j v T m i) L m one one) :
    Γ ⊢[PRAAx] actsLeft q one (selectors q h M j v T m (succ i)) L m one
      (monus one (primeMask q h M j v i)) := by
  have kill := actsLeft_selector hq ht il row (selector_zero _ hq)
  have hit := actsLeft_congr hq (matEq_refl _ _ _) (zero_mul one) (actsLeft_mul hq int kill prev)
  ipra_cases mask_bit q h M j v i as [off,on] with [prev,hit]
  · ipra_rw [selectors_skip _ _ off,off,monus_zero] using [subst_actsLeft]
    exact prev
  · ipra_rw [selectors_take _ _ on,on,monus_self] using [subst_actsLeft]
    exact hit

theorem selectors_read (j v : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hu : Γ ⊢[PRAAx] lt u M) (hi : Γ ⊢[PRAAx] le i M)
    (alg : Γ ⊢[PRAAx] isRatAlg E e m) (reg : Γ ⊢[PRAAx] inRegAlg E e m T)
    (ht : Γ ⊢[PRAAx] integerRect T m m) (il : Γ ⊢[PRAAx] integralRect q L one m)
    (row : Γ ⊢[PRAAx] actsLeft q one T L m one (pw (primitiveSeed q) (h*u))) :
    Γ ⊢[PRAAx] (le i u ⟶ actsLeft q one (selectors q h M j v T m i) L m one one) ⋏
      (lt u i ⟶ actsLeft q one (selectors q h M j v T m i) L m one
        (monus one (primeMask q h M j v u))) := by
  ipra_binduct_upto i using [subst_actsLeft,subst_selectors,subst_primeMask,PTm.subst_monus]
  · ipra_rw [selectors_zero] using [subst_actsLeft]
    exact .andI (.impI (actsLeft_id _ _ _ _ hq.wk))
      (.impI (lt_irrefl zero _ (lt_of_le_of_lt (zero_le u) .hyp0)))
  · ipra_step [ih,hk] with [hq,hh,level,hu,hi,alg,reg,ht,il,row] using
      [Fermat.subst_prime,subst_isRatAlg,subst_inRegAlg,subst_integerRect,subst_integralRect,
        subst_actsLeft,subst_selectors,subst_primeMask,PTm.subst_monus,pw,subst_primitiveSeed]
    have small := lt_of_lt_of_le hk hi
    have int := integral_of_integer hq
      (selectors_closed (Syn.shift q) (Syn.shift h) (Syn.shift M)
        (Syn.shift j) (Syn.shift v) (var 0) alg reg ht).andE₁
    refine .andI (.impI ?_) ?_
    · have step := other_step (b := one) hq.wk hh.wk level.wk hu.wk small.wk
        (.impI ((Common.ne_of_lt (a := var 0) (b := Syn.shift u) Prf.hyp0).wk.impE
          Prf.hyp0.eqSymm)) ht.wk il.wk row.wk int.wk
      exact step (ih.andE₁.wk.impE (le_of_lt .hyp0))
    · ipra_enter [later] with [hq,hh,level,hu,small,ht,il,row,int,ih]
      ipra_cases lt_or_eq_of_le (Order.le_of_lt_succ later) as [before,eq]
        with [hq,hh,level,hu,small,ht,il,row,int,ih]
      · exact other_step hq hh level hu small (Common.ne_of_lt before) ht il row int
          (ih.andE₂.impE before)
      · ipra_rw [eq] at row using [subst_actsLeft,pw]
        ipra_rw [eq] using [subst_actsLeft,subst_primeMask]
        exact own_step hq ht il row int (ih.andE₁.impE (le_congr (.eqRefl _) eq.eqSymm (le_refl _)))

#print axioms selectors_read

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
