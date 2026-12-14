import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerPower
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PowerPrecision

/-! # Coherence of finite Teichmüller lifts

Increasing precision preserves earlier residues. A multiplicative
inverse at the first residue also lifts to an inverse at each precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_right_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem teichmuller_coherent (p k r g : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hr : Γ ⊢[PRAAx] le k r) (hg : Γ ⊢[PRAAx] neg (dvd p g)) :
    Γ ⊢[PRAAx] rem (teichmullerPower p r g) (pw p k) ≐ rem (teichmullerPower p k g) (pw p k) := by
  let d := monus r k
  let z := teichmullerPower p k g
  have idx : Γ ⊢[PRAAx] pred r ≐ pred k + d := by
    unfold d
    ipra_lc natEq (eq_add_of_le hr) + natEq (Common.pos_of_one_le hk) -
      natEq (Common.pos_of_one_le (le_trans hk hr))
  have raise : Γ ⊢[PRAAx] teichmullerPower p r g ≐ pw z (pw p d) :=
    (congrAp2 powF ((congrAp2 powF idx (.eqRefl _)).eqTrans (pw_add _ _ _))
      (.eqRefl _)).eqTrans (pw_pow _ _ _).eqSymm
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have unit := teichmuller_period p k d g hp hk hg
  have pos := Common.pos_pw (Euler.N_pos hp.andE₁) d
  refine (congrAp2 remF (raise.eqTrans ((congrAp2 powF pos (.eqRefl _)).eqTrans (pw_succ _ _)))
    (.eqRefl _)).eqTrans ?_
  exact (rem_mul_right_congr z (Euler.N_pos hq) (unit.eqTrans (Euler.rem_small hq hq).eqSymm)).eqTrans
    (congrAp2 remF (one_mul _) (.eqRefl _))

theorem teichmuller_congr (p k a b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hk : Γ ⊢[PRAAx] le one k) (hab : Γ ⊢[PRAAx] rem a p ≐ rem b p) :
    Γ ⊢[PRAAx] rem (teichmullerPower p k a) (pw p k) ≐ rem (teichmullerPower p k b) (pw p k) := by
  have lifted := power_precision p (pred k) a b hp hab
  ipra_rw [← Common.pos_of_one_le hk] at lifted using [rem,pw]
  exact lifted

theorem teichmuller_inverse (p k a b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hab : Γ ⊢[PRAAx] rem (a*b) p ≐ one) :
    Γ ⊢[PRAAx] rem (teichmullerPower p k a * teichmullerPower p k b) (pw p k) ≐ one := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have eq := hab.eqTrans (Euler.rem_small hp.andE₁ hp.andE₁).eqSymm
  refine (congrAp2 remF (pw_mul_bases _ _ _).eqSymm (.eqRefl _)).eqTrans ?_
  refine (teichmuller_congr _ _ _ _ hp.andE₁ hk eq).eqTrans ?_
  exact (congrAp2 remF (pw_base_one _) (.eqRefl _)).eqTrans (Euler.rem_small hq hq)

#print axioms teichmuller_coherent
#print axioms teichmuller_congr
#print axioms teichmuller_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
