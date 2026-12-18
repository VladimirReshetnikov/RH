import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics

/-! # A finite prime product with prescribed exponents

Use an arbitrary binary term to specify each exponent. At a prime
below the cutoff the valuation reads back that exponent exactly.
Above the cutoff the product is a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerProduct

open_ipra
open FactorVector (f_pos f_zero f_one prime_dvd_pw subst_val)
open Fermat (subst_prime)
open Primes (prime)
open Valuation (isP isP_01 prime_of_isP isP_of_prime val pw_pos')
open ValuationMul (val_mul val_one val_congr val_zero_of_not_dvd val_unique not_dvd_one)
open LeanProofs.IPRA.Probability.ProductReplacement (prod_succ')

variable {n : ℕ} {Γ : List (Fm PTm n)} {p i : PTm n} (f : PTm 2) (x : PTm n)

def body (f : PTm 2) : PTm 2 := pw (var 0) (isP (var 0) * f)
def product (N : PTm n) := ap2 (prodF (body f)) N x

ipra_subst product

theorem body_at (i : PTm n) : inst2 (body f) i x = pw i (isP i * inst2 f i x) := by
  simp [body,inst2]

theorem positive (N : PTm n) : Γ ⊢[PRAAx] product f x N ≐ succ (pred (product f x N)) := by
  apply prod_pos_bounded (body f) x N
  ipra_enter [_hi]
  rw [body_at]
  exact f_pos _ _

theorem off (e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (ne : Γ ⊢[PRAAx] neg (p ≐ i)) :
    Γ ⊢[PRAAx] val p (pw i (isP i * e)) ≐ zero := by
  ipra_cases isP_01 i as [no,yes] with [hp,ne]
  · exact (val_congr p (f_zero no)).eqTrans (val_one hp.andE₁)
  apply val_zero_of_not_dvd hp.andE₁ (f_pos _ _)
  exact .impI (ne.wk.impE (prime_eq_of_dvd (prime_of_isP yes.wk) hp.wk.andE₁
    (prime_dvd_pw hp.wk .hyp0)))

theorem at_prime (e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] val p (pw p (isP p * e)) ≐ e :=
  (val_congr p (f_one (isP_of_prime hp))).eqTrans
    (val_unique hp.andE₁ (pw_pos' (Common.pos_of_two_le hp.andE₁) e)
      (Common.mul_one_right _).eqSymm (not_dvd_one hp.andE₁))

theorem valuation (N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] (lt p N ⟶ val p (product f x N) ≐ inst2 f p x) ⋏
      (le N p ⟶ val p (product f x N) ≐ zero) := by
  ipra_induct N using [subst_val,subst_product,subst_inst2]
  · refine .andI (.impI (lt_irrefl _ _ (le_trans Prf.hyp0 (zero_le _)))) (.impI ?_)
    exact (val_congr _ (prod_zero _ _)).eqTrans (val_one hp.wk.andE₁)
  · ipra_step [ih] with [hp] using [subst_prime,subst_val,subst_product,subst_inst2]
    ipra_scope j sh Δ shifting [x,p]
    have eq := prod_succ' (Γ := Δ) (body f) j x'
    rw [body_at] at eq
    have expand := (val_congr p' eq).eqTrans (val_mul hp (positive f x' j) (f_pos _ _))
    refine .andI ?_ (.impI ?_)
    · ipra_enter [hlt] with [hp,ih,expand]
      have hj := Common.le_of_lt_succ hlt
      ipra_cases eq_or_ne p' j as [same,ne] with [hp,ih,hj,expand]
      · have above := ih.andE₂.impE (le_congr same (.eqRefl _) (le_refl _))
        refine expand.eqTrans ((congrAdd above (.eqRefl _)).eqTrans ((zero_add _).eqTrans ?_))
        ipra_rw [← same] using [subst_val,FactorVector.subst_isP,subst_inst2]
        exact at_prime _ hp
      · have below := ih.andE₁.impE (Order.lt_of_le_of_ne hj ne)
        exact expand.eqTrans ((congrAdd below (off _ hp ne)).eqTrans (add_zero _))
    · have ne : lt j p' :: Δ ⊢[PRAAx] neg (p' ≐ j) := Order.ne_symm (Common.ne_of_lt (a := j) (b := p') Prf.hyp0)
      exact expand.wk.eqTrans ((congrAdd (ih.wk.andE₂.impE (le_trans (le_succ_self _) Prf.hyp0))
        (off _ hp.wk ne)).eqTrans (zero_add _))

#print axioms positive
#print axioms valuation

end LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerProduct
