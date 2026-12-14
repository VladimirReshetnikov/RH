import IPRADerivations.Core.InductTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.MonicProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.BinomialReduction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DivisorReduction

/-! The defining relations for X^D = p and X^D = −p vanish in characteristic p. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MonicProjection

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open ModularArithmetic (divisor_of_difference divisor_of_negative base_divides_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem low_constant (p Q I c : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hc : Γ ⊢[PRAAx] lt c Q) (hdiv : Γ ⊢[PRAAx] dvd p c) :
    Γ ⊢[PRAAx] lowZero p Q I c := by
  unfold lowZero
  ipra_enter [_hj] with [hQ,hc,hdiv] using [dvd,coef,rem,quo,pw,subst_ap2]
  ipra_scope j sh Δ shifting [Q,c]
  ipra_cases (zero_or_succ j) as [z,s] with [hQ,hc,hdiv]
  · exact dvd_congr ((coef_congr (.eqRefl _) (.eqRefl _) z).eqTrans (coef_const_zero hQ hc)).eqSymm hdiv
  · have pos := le_congr (.eqRefl _) s.eqSymm (Common.one_le_succ _)
    exact (congrAp2 remF (coef_const hQ hc pos) (.eqRefl _)).eqTrans (rem_zero _)

theorem low_binomial (p Q I c : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hc : Γ ⊢[PRAAx] dvd p c) (bound : Γ ⊢[PRAAx] le c Q) :
    Γ ⊢[PRAAx] lowZero p Q I (rootOf Q c) :=
  low_constant _ _ _ _ hQ (rem_lt _ _ hQ)
    (divisor_of_negative _ _ _ hp hQ hd hc bound)

theorem low_signed_powers (p k I : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hk : Γ ⊢[PRAAx] le one k) :
    let Q := pw p k
    Γ ⊢[PRAAx] lowZero p Q I (rootOf Q p) ⋏ lowZero p Q I (rootOf Q (monus Q p)) := by
  intro Q
  have pos := le_trans Common.one_le_two hp
  have hd := base_divides_power p k hp hk
  have bound : Γ ⊢[PRAAx] le p Q := le_base_pw hk
  have hQ := le_trans pos bound
  have self := dvd_self' (Common.pos_of_one_le pos)
  exact .andI (low_binomial _ _ _ _ pos hQ hd self bound)
    (low_binomial _ _ _ _ pos hQ hd (divisor_of_difference _ _ _ pos hd self bound)
      (Common.monus_le_self _ _))

#print axioms low_constant
#print axioms low_binomial
#print axioms low_signed_powers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MonicProjection
