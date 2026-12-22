import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDirectedBound
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ExponentialScales

/-! # Rate and geometric identities for positive exponents

The inert rate uses the odd columns. At the ramified prime the
positive columns have stride one, and the zero column is left for
a separate fee calculation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
  (positiveGaps subst_positiveGaps positive_gap_at gapPowerSum odd_gap_sum unit_stride_sum)
open ExponentialScales (inertDegree inert_square_of_pos ramifiedDegree)
open TerminalNullChoice (inert_multiplicity ramified_multiplicity)
open TerminalOriginalPrimeGainSum (subst_multiplicity)

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem inert_rates (d p r : PTm k) (ne : Γ ⊢[PRAAx] neg (p ≐ d))
    (inert : Γ ⊢[PRAAx] inst2 quadM p d ≐ one) :
    Γ ⊢[PRAAx] uniformRates d p (positiveGaps two r) r (inertDegree p) (inertDegree p) := by
  unfold uniformRates
  ipra_enter [ha] with [ne,inert] using [subst_positiveGaps,ExponentialScales.subst_inertDegree,subst_inst2,neg]
  ipra_rw [positive_gap_at _ _ _ ha,inert_multiplicity _ ne inert,mul_comm] using [subst_multiplicity]

theorem ramified_rates (d p r : PTm k) (ram : Γ ⊢[PRAAx] p ≐ d) :
    Γ ⊢[PRAAx] uniformRates d p (positiveGaps one r) r (ramifiedDegree p) (monus p one) := by
  unfold uniformRates
  ipra_enter [ha] with [ram] using [subst_positiveGaps,ExponentialScales.subst_ramifiedDegree]
  ipra_rw [positive_gap_at _ _ _ ha,ramified_multiplicity _ ram] using [subst_multiplicity]
  unfold ramifiedDegree
  ipra_ring

theorem inert_factor (p r : PTm k) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] le (inertDegree p*gapPowerSum p (two*r) (positiveGaps two r) r)
      (monus (p+one) one*pw p (two*r)) :=
  le_congr (odd_gap_sum p r (inert_square_of_pos p hp)).eqSymm
    (congrMul (add_monus p one).eqSymm (.eqRefl _)) (mul_le_mul_left p (Common.monus_le_self _ _))

theorem ramified_factor (p r : PTm k) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] le (monus p one*gapPowerSum p r (positiveGaps one r) r)
      (monus two one*pw p r) := by
  have two_eq : Γ ⊢[PRAAx] monus two one ≐ one :=
    (congrMonus (succ_eq_add_one one) (.eqRefl _)).eqTrans (add_monus one one)
  ipra_rw [unit_stride_sum _ _ hp,two_eq,one_mul]
  exact Common.monus_le_self _ _

#print axioms inert_rates
#print axioms ramified_rates
#print axioms inert_factor
#print axioms ramified_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
