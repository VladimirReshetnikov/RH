import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OppositeOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullShortCoverage

/-! # An order test for inert stages with arbitrary marks -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : PrimeStage n)

/-- When the order excludes short odd hits there is no marking condition. -/
theorem covered_of_order (L : PTm n) (ok : Γ ⊢[PRAAx] a.valid)
    (hq : Γ ⊢[PRAAx] le one a.q) (hd : Γ ⊢[PRAAx] dvd a.q a.D)
    (inert : a.branch = .inert) (gate : Γ ⊢[PRAAx] OppositeOrder.test a.p a.q L) :
    Γ ⊢[PRAAx] a.earlyCovered L one := by
  apply a.covered_of_short_pairs L one ok hq hd
  have hp := le_trans Common.one_le_two ok.andE₁.andE₁
  have cop := Gcd.coprime_divisors (gcd_prime ok.andE₁ ok.andE₂.andE₁) (dvd_refl a.p) hd
  unfold shortPairs
  rw [inert]
  ipra_enter [_hi,early,_near,hit] with [hp,hq,cop,gate] using
    [OppositeOrder.subst_test,↓Gcd.subst_gcd,LiftSubst.Theta.CurveBranch.step,
      dvd,rem,pw,one,two,subst_ap2]
  have bound := OppositeOrder.hit_covers _ _ _ (var 0) hp hq cop gate hit
  exact le_lt_absurd _ (le_congr (.eqRefl _) (one_mul _).eqSymm bound) early

#print axioms covered_of_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
