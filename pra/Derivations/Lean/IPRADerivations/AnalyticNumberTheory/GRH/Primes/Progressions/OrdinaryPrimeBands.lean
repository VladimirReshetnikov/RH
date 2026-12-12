import IPRADerivations.Core.EuclidLemma
import IPRADerivations.Core.Powers
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! Multiplicative separation for prime bands of period log q.
After cancelling a common power of the integer q, one point is
a prime and the other a multiple of a different prime. A bound on
the former alone controls the relative gap, regardless of the lift. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul' dvd_self')
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def apart (B x y : PTm n) := le (succ B*x) (B*y) ⋎ le (succ B*y) (B*x)

theorem multiple (p r B k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] le two r) (ne : Γ ⊢[PRAAx] neg (r ≐ p)) (cap : Γ ⊢[PRAAx] le p B) :
    Γ ⊢[PRAAx] apart B p (r*k) := by
  have h := Common.pos_of_one_le (le_trans (Common.one_le_succ one) hr)
  have div := dvd_mul' h k (dvd_self' h)
  have miss : Γ ⊢[PRAAx] neg (r*k ≐ p) :=
    .impI (ne.wk.impE (prime_eq_of_dvd hp.wk hr.wk (dvd_congr Prf.hyp0 div.wk)))
  ipra_cases (Order.lt_or_gt_of_ne miss) as [lo,hi] with [cap]
  · refine .orI₂ ?_
    ipra_le (𝔞 B+1)*sl lo + sl cap + 1
  · refine .orI₁ ?_
    ipra_le 𝔞 B*sl hi + sl cap

theorem scale (B x y c : PTm n) (h : Γ ⊢[PRAAx] apart B x y) :
    Γ ⊢[PRAAx] apart B (x*c) (y*c) := by
  unfold apart at h ⊢
  ipra_cases h as [l,r]
  · refine .orI₁ ?_
    ipra_le 𝔞 c*sl l
  · refine .orI₂ ?_
    ipra_le 𝔞 c*sl r

private theorem lift (p r B q a b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] le two r) (ne : Γ ⊢[PRAAx] neg (r ≐ p))
    (cap : Γ ⊢[PRAAx] le p B) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] apart B (p*pw q a) (r*pw q b) := by
  have h := scale _ _ _ (pw q a) (multiple _ _ _ (pw q (monus b a)) hp hr ne cap)
  have e : Γ ⊢[PRAAx] r*pw q b ≐ r*pw q (monus b a)*pw q a := by
    refine (congrMul (.eqRefl _) ((congrAp2 powF (eq_add_of_le hab) (.eqRefl q)).eqTrans
      (pw_add _ _ _))).eqTrans ?_
    ipra_ring
  unfold apart at h ⊢
  ipra_rw [e]
  exact h

theorem separate (p r B q a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] prime r) (ne : Γ ⊢[PRAAx] neg (r ≐ p))
    (cp : Γ ⊢[PRAAx] le p B) (cr : Γ ⊢[PRAAx] le r B) :
    Γ ⊢[PRAAx] apart B (p*pw q a) (r*pw q b) := by
  ipra_cases (le_total a b) as [l,r'] with [hp,hr,ne,cp,cr]
  · exact lift _ _ _ _ _ _ hp hr.andE₁ ne cp l
  · exact .orE (lift _ _ _ q b a hr hp.andE₁ (Order.ne_symm ne) cr r')
      (.orI₂ Prf.hyp0) (.orI₁ Prf.hyp0)

/-- At a fixed dilation, the whole prime range can be used at once.
The endpoints may be scaled by a common denominator. The same
criterion applies to enlarged cells that include adjacent cuts. -/
theorem unique_in_band (p r B q a b s L U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hr : Γ ⊢[PRAAx] prime r)
    (cp : Γ ⊢[PRAAx] le p B) (cr : Γ ⊢[PRAAx] le r B)
    (width : Γ ⊢[PRAAx] lt (B*U) (succ B*L))
    (x : Γ ⊢[PRAAx] le L (p*pw q a*s) ⋏ le (p*pw q a*s) U)
    (y : Γ ⊢[PRAAx] le L (r*pw q b*s) ⋏ le (r*pw q b*s) U) :
    Γ ⊢[PRAAx] r ≐ p := by
  ipra_cases (eq_or_ne r p) as [hit,miss] with [hp,hr,cp,cr,width,x,y]
  · exact hit
  have h := scale _ _ _ s (separate _ _ _ q a b hp hr miss cp cr)
  refine le_lt_absurd _ ?_ width
  unfold apart at h
  ipra_cases h as [l,r'] with [x,y]
  · exact le_trans (mul_le_mul_left _ x.andE₁) (le_trans l (mul_le_mul_left _ y.andE₂))
  · exact le_trans (mul_le_mul_left _ y.andE₁) (le_trans r' (mul_le_mul_left _ x.andE₂))

#print axioms multiple
#print axioms separate
#print axioms unique_in_band

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
