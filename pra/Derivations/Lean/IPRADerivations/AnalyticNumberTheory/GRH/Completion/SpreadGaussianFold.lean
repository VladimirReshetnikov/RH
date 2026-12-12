import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGaussianScale
import IPRADerivations.Analysis.Polynomials.Horner.GaussianReciprocalHorner
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum
import IPRADerivations.Foundations.SignedSums
import IPRADerivations.Core.InductTactics

/-! Transfer a Gaussian-rational linear form to two signed sums at a
fixed common denominator. Zero of the original form forces both
integer sums to vanish, regardless of the normalization of the terms. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGaussianFold

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qmul represents represents_congr subst_represents
  ofGaussian ofGaussian_represents zero_represents qadd_represents qmul_represents)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianReciprocalHorner (numerator_unique)
open GaussianRootAlgebra (equal_of_values equal_re equal_im equal_refl re_add im_add
  re_zero im_zero re_mul im_mul)
open ComplexLogarithmRemainder (re im code subst_code eval_re_code eval_im_code)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalar (u : ZT n) := ofGaussian (code u (ZT.ofNat zero)) one

def sums (a b : ZB) (N x y : PTm n) := code (a.sum N x) (b.sum N y)

ipra_subst sums [ZB.sum,ZT.subst]

theorem product (u v w : ZT n) (q Q D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hq : Γ ⊢[PRAAx] represents q Q D)
    (hr : ZT.toZ Γ v = ZT.toZ Γ u * ZT.toZ Γ (re Q))
    (hi : ZT.toZ Γ w = ZT.toZ Γ u * ZT.toZ Γ (im Q)) :
    Γ ⊢[PRAAx] represents (qmul (scalar u) q) (code v w) D := by
  refine represents_congr (.eqRefl _) ?_ (one_mul D)
    (qmul_represents _ _ _ _ _ _ (le_refl one) hd (ofGaussian_represents _ _ (le_refl _)) hq)
  apply equal_of_values <;>
    simp only [re_mul,im_mul,eval_re_code,eval_im_code,ZT.toZ_ofNat,IPRA.Q.mk_zero,map_zero,
      hr,hi] <;> ring

theorem accumulate (t : PTm 2) (a b : ZB) (N x y z D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      represents (inst2 t (var 0) (Syn.shift z))
        (code (a.val (var 0) (Syn.shift x)) (b.val (var 0) (Syn.shift y))) (Syn.shift D))) :
    Γ ⊢[PRAAx] represents (sum t N z) (sums a b N x y) D := by
  ipra_induct_upto N (⟨trivial,trivial⟩) using [subst_represents,subst_sum,subst_sums]
  · refine represents_congr (GaussianRationalFiniteSum.sum_zero _ _).eqSymm ?_ (.eqRefl _)
      (zero_represents _)
    apply equal_of_values <;> simp only [sums,re_zero,im_zero,eval_re_code,eval_im_code,ZB.toZ_sum_zero]
  · ipra_step [ih,hj] with [hd] using [subst_represents,subst_sum,subst_sums]
    have now := h.allOpen.wk2.impE hj
    refine represents_congr (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm ?_ (.eqRefl _)
      (qadd_represents _ _ _ _ _ hd ih now)
    apply equal_of_values <;>
      simp only [sums,re_add,im_add,eval_re_code,eval_im_code,ZB.toZ_sum_succ,Syn.shift]

theorem zero_sums (t : PTm 2) (a b : ZB) (N x y z D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      represents (inst2 t (var 0) (Syn.shift z))
        (code (a.val (var 0) (Syn.shift x)) (b.val (var 0) (Syn.shift y))) (Syn.shift D)))
    (hz : Γ ⊢[PRAAx] sum t N z ≐ qzero) :
    ZT.toZ Γ (a.sum N x) = 0 ∧ ZT.toZ Γ (b.sum N y) = 0 := by
  have eq := numerator_unique _ _ _ _
    (represents_congr hz (equal_refl _) (.eqRefl _) (accumulate _ _ _ _ _ _ _ _ hd h))
    (zero_represents _)
  simpa only [sums,eval_re_code,eval_im_code,re_zero,im_zero] using
    And.intro (equal_re eq) (equal_im eq)

#print axioms zero_sums

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGaussianFold
