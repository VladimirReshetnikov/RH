import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalIntegralMultiplicationMatrix
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstant
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConvolutionPlace

/-! A finite-place test in the power basis. Compute p^(a-b) G^S
modulo the monic polynomial. Its m coefficient denominators, together
with the m original coefficients of F, suffice for the signed bound.
Only the final remainder must be integral. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.Analysis.RationalMonicIteration

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open Primes (prime)
open RationalArgmin (rationalEq_congr)
open RationalDeterminantPrimeIntegral (denominator_valuation_zero)
open RationalMonicConvolutionPlace (remainder_valuation)
open RationalMonicScalarNorm (norm subst_norm)
open RationalMonicSplitProduct (productRemainder product_remainder_shape subst_productRemainder)
open RationalPrimeValuation (ratio value nonzero congr_value)
open RationalIntegralCompanion (rows)
open RationalMonicConstant (constant)
open RationalIntegralMultiplicationMatrix (integral_norm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def next : PTm 3 :=
  let d := sndT (var 2)
  productRemainder (fstT d) (var 1) (fstT (sndT d)) (sndT (sndT d))

def iterate (F G m x S : PTm n) :=
  ap2 (rec2 (fstT (var 0)) next) S (pairT (constant x m) (pairT F (pairT G m)))
ipra_subst iterate

theorem start (F G m x : PTm n) :
    Γ ⊢[PRAAx] iterate F G m x zero ≐ constant x m := by
  refine (rec2_zero (fstT (var 0)) next (pairT (constant x m) (pairT F (pairT G m)))).eqTrans ?_
  simp only [subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
  exact fst_pair _ _

theorem advance (F G m x S : PTm n) :
    Γ ⊢[PRAAx] iterate F G m x (succ S) ≐ productRemainder F (iterate F G m x S) G m := by
  let d := pairT (constant x m) (pairT F (pairT G m))
  have h := snd_pair (Γ := Γ) (constant x m) (pairT F (pairT G m))
  refine (rec2_succ (fstT (var 0)) next S d).eqTrans ?_
  ipra_congr (productRemainder (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [h.fstE,.eqRefl (iterate F G m x S),h.sndE.fstE,h.sndE.sndE]
    using [next,iterate,subst_productRemainder,d]

theorem shape (F G m x S : PTm n) : Γ ⊢[PRAAx] rowShape (iterate F G m x S) m zero := by
  ipra_cases (zero_or_succ S) as [hz,hs]
  · ipra_rw [hz,start F G m x] using [subst_rowShape,subst_iterate]
    exact RationalMonicConstant.shape _ _
  · ipra_rw [hs,advance F G m x (pred S)] using [subst_rowShape,subst_iterate]
    exact product_remainder_shape _ _ _ _

def invariant (p F G m a b S : PTm n) :=
  let y := norm F (iterate F G m (ratio p a b) S) m
  nonzero y ⋏ ZT.eq (value p y) (ZT.ofNat m*⟨a,b⟩+ZT.ofNat S*value p (norm F G m))

private theorem subst_signed {k : ℕ} (σ : Fin n → PTm k) (a b : PTm n) :
    ZT.subst σ ⟨a,b⟩ = ⟨Syn.subst σ a,Syn.subst σ b⟩ := rfl

ipra_subst invariant [subst_signed]

private theorem norm_congr {A B : PTm n} (F m : PTm n) (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] norm F A m ≐ norm F B m := by
  ipra_congr (norm (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl F,h,.eqRefl m]

private theorem step (p F G m a b S : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm F G m)) (ih : Γ ⊢[PRAAx] invariant p F G m a b S) :
    Γ ⊢[PRAAx] invariant p F G m a b (succ S) := by
  let X := iterate F G m (ratio p a b) S
  have prod := remainder_valuation F X G m p hp hm len hF (shape _ _ _ _ _) hG ih.andE₁ hn
  have eq := norm_congr (Γ := Γ) F m (advance F G m (ratio p a b) S)
  have result := congr_value p _ _ hp prod.andE₁ (rationalEq_congr eq.eqSymm (.eqRefl _) (.eqRefl _))
  refine .andI result.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq result.andE₂,ZT.toZ_eq prod.andE₂,ZT.toZ_add,ZT.toZ_eq ih.andE₂]
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]
  ipra_simps
  ring

theorem valuations (p F G m a b S : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm F G m)) : Γ ⊢[PRAAx] invariant p F G m a b S := by
  ipra_induct_upto S (by exact ⟨le_QF _ _,trivial⟩)
  · have base := RationalMonicConstant.valuation p F m a b hp hm hF
    have eq := norm_congr (Γ := Γ) F m (start F G m (ratio p a b))
    have result := congr_value p _ _ hp base.andE₁ (rationalEq_congr eq.eqSymm (.eqRefl _) (.eqRefl _))
    refine .andI result.andE₁ (ZT.derive ?_)
    rw [ZT.toZ_eq result.andE₂,ZT.toZ_eq base.andE₂]
    simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_zero,map_zero]
    ring
  · ipra_step [ih,_hlt] with [hp,hm,len,hF,hG,hn] using [Fermat.subst_prime,subst_length,subst_rowShape]
    exact step _ _ _ _ _ _ _ hp hm len hF hG hn ih

theorem sound (p F G m S : PTm n) (e : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm F G m)) (f : Γ ⊢[PRAAx] rows p F m)
    (test : Γ ⊢[PRAAx] rows p (iterate F G m (ratio p e.pos e.neg) S) m) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (norm F G m))) (ZT.ofNat m*e) := by
  let X := iterate F G m (ratio p e.pos e.neg) S
  let v := value p (norm F X m)
  have hv := denominator_valuation_zero _ _ hp
    (integral_norm p F X m hp hm hF (shape _ _ _ _ _) f test)
  have integral : Γ ⊢[PRAAx] zle (ZT.ofNat zero) v := by
    change Γ ⊢[PRAAx] le (zero+v.neg) (v.pos+zero)
    exact le_congr ((zero_add _).eqTrans hv).eqSymm (.eqRefl _) (zero_le _)
  have valueEq := ZT.toZ_eq (valuations p F G m e.pos e.neg S hp hm len hF hG hn).andE₂
  apply zle_of_toZ (PolynomialBisection.slack (ZT.ofNat zero) v)
  have ord := zle_toZ integral
  unfold PolynomialBisection.slack
  simp only [ZT.toZ_neg,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_zero,map_zero] at valueEq ord ⊢
  linear_combination ord + valueEq

#print axioms valuations
#print axioms sound

end LeanProofs.IPRA.Analysis.RationalMonicIteration
