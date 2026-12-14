import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeIntegralSum
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeFactors
import IPRADerivations.Core.CertificateTactics

/-! # Signed lower bounds on valuations of finite rational sums -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalPrimeSumFloor

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalPrimeValuation (nonzero value ratio value_ratio value_multiply congr_value)
open RationalArithmetic (multiply multiply_guard)
open RationalDeterminantPrimeIntegral (integral denominator_valuation_zero)
open RationalPrimeIntegralSum (integral_of_nonnegative integral_of_scaled_terms)
open RationalArgmin (rationalEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A common lower bound imposes no constraint on a zero term. -/
def atLeast (p : PTm n) (k : ZT n) (x : PTm n) :=
  nonzero x ⟶ zle k (value p x)
ipra_subst atLeast [RationalPrimeValuation.subst_nonzero,RationalPrimeValuation.subst_value]

/-- Scaling by p raised to the negative of the bound gives a normalized
code. In particular this works for negative bounds and unreduced inputs. -/
theorem scale_iff (p x : PTm n) (k : ZT n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (atLeast p k x) (integral p (multiply (ratio p k.neg k.pos) x)) := by
  let r := ratio p k.neg k.pos
  have e : Γ ⊢[PRAAx] nonzero r ⋏ ZT.eq (value p r) (-k) := value_ratio p k.neg k.pos hp
  refine .andI ?_ ?_
  · ipra_enter [h] with [hp,e]
    apply integral_of_nonnegative _ _ hp (multiply_guard _ _)
    ipra_enter [nz] with [hp,e,h]
    have hx := (RationalPrimeFactors.factors _ _ nz).andE₂
    have m := value_multiply p r x hp e.andE₁ hx
    ipra_zle zsl (h.impE hx) with ZT.toZ_eq m.andE₂ + ZT.toZ_eq e.andE₂
  · unfold atLeast
    ipra_enter [h,hx] with [hp,e]
    have m := value_multiply p r x hp e.andE₁ hx
    have d := denominator_valuation_zero p (multiply r x) hp h
    have z : _ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (multiply r x)) :=
      le_congr ((zero_add _).eqTrans d).eqSymm (.eqRefl _) (zero_le _)
    ipra_zle zsl z with -ZT.toZ_eq m.andE₂ - ZT.toZ_eq e.andE₂

theorem floor_of_equal (p x y : PTm n) (k : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] rationalEq x y) (h : Γ ⊢[PRAAx] atLeast p k y) :
    Γ ⊢[PRAAx] atLeast p k x := by
  unfold atLeast
  ipra_enter [hx] with [hp,h,eq]
  have v := congr_value _ _ _ hp hx eq.eqSymm
  ipra_zle zsl (h.impE v.andE₁) with -ZT.toZ_eq v.andE₂

theorem sum_floor (f : PTm 2) (p N x : PTm n) (k : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      atLeast (Syn.shift p) ⟨Syn.shift k.pos,Syn.shift k.neg⟩ (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] atLeast p k (RationalFiniteSum.sum f N x) := by
  refine (scale_iff _ _ _ hp).iffMpr (integral_of_scaled_terms f p _ N x hp ?_)
  ipra_enter [hi] with [hp] using [RationalPrimeValuation.subst_ratio]
  exact (scale_iff _ _ ⟨Syn.shift k.pos,Syn.shift k.neg⟩ hp).iffMp (terms.allOpen.wk.impE hi)

#print axioms scale_iff
#print axioms floor_of_equal
#print axioms sum_floor

end LeanProofs.IPRA.Analysis.RationalPrimeSumFloor
