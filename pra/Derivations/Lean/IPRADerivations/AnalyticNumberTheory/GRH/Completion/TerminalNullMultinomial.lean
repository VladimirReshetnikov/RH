import IPRADerivations.Combinatorics.Multinomial.Point
import IPRADerivations.Combinatorics.Multinomial.Decrement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetPrimePower
import IPRADerivations.Combinatorics.Multinomial.Valuation

/-! # Multinomial identities used by the substitution and degree arguments -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

export LeanProofs.IPRA.Combinatorics.Multinomial
  (multinomial subst_multinomial exactFactorial subst_exactFactorial degree_zero degree_succ
   coordinate_bound multinomial_zero split_factorial multinomial_exact multinomial_succ
   carry_one carry_valuation binomial_prime_power lastPositive subst_lastPositive last_skip last_take
   multinomial_skip multinomial_empty multinomial_first concentrated subst_concentrated alternative
   subst_alternative prime_power_split degree_mono distinct_bound other_zero pureAt subst_pureAt pure_of_full
   pure_other multinomial_dichotomy mixed_divisible multinomial_positive multinomial_valuation
   mixed_strict interior_mixed interior_divisible two_positive_divisible before_empty)

namespace LiftSubst

export LeanProofs.IPRA.Combinatorics.Multinomial
  (decreaseAt subst_decreaseAt decrease_at degree_decrease multifactor_decrease multinomial_decrease)

end LiftSubst

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
