import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJoinRows

/-!
# The four terminal rows do not give the constant ten

`TerminalJoinRows.main_of_rows` derives `t ≤ s + 11·U` from the four rows `TerminalJoinRows.rows`
(rank fraction, rounding reserve, upper and lower volume row) at arbitrary terms. The external report
`docs/reports/external_research_2026-12-10/determinant_audit_b` states that the same rows do not give
`t ≤ s + 10·U`, with three explicit assignments. This module derives those assignments in the object
language, for arbitrary terms `N`, `level` in an arbitrary context:

* `rows_with_excess_nine`: with `E = 2·N²·level`, the rows hold at `r = E`, `v = E + 1`, `U = E`,
  `t = 10·E + 9`, `s = H = 0`, no gain, no rounding error, volume halves `E²` and `E·(10·E + 9)`;
  `ten_fails_with_excess_nine`: there `s + 10·U < t`. The rank fraction and both volume rows are
  equalities, for every cutoff and every level, so a larger selected cutoff does not help;
* `rows_at_eleven`, `eleven_attained`, `ten_fails_at_eleven`: at `N = 1`, `level = 5`, `r = 10`,
  `v = 11`, `U = 10`, rounding error `el = 10`, the rows hold with `t = s + 11·U` exactly, so the
  constant eleven of `main_of_rows` is attained;
* `rows_at_full_rank`, `ten_fails_at_full_rank`: at `r = v = 1`, `U = 10`, `eu = 1` the rows hold and
  `t = 101 > 100 = s + 10·U`: the rounding reserve alone exceeds ten at full rank.

These are statements about the formula `rows` at arbitrary terms. They say nothing about the prime
remainders: the terms `t`, `s`, `U` here are not `leftAmount`, `rightAmount`, `lossUnit`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenCountermodel

open_ipra
open TerminalSignedComparison (upperVolume lowerVolume)
open TerminalJoinRows (rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The cleared rank denominator `2·N²·level` of the rank fraction in `rows`. -/
def rankE (N level : PTm n) : PTm n := two*(N*N)*level

/-- **The rows with excess nine, at every cutoff and level.** -/
theorem rows_with_excess_nine (N level : PTm n) :
    Γ ⊢[PRAAx] rows N level (rankE N level) (rankE N level+one) zero (rankE N level)
      (num 10*rankE N level+num 9) zero (rankE N level*rankE N level)
      (rankE N level*(num 10*rankE N level+num 9)) zero zero zero zero := by
  unfold rows upperVolume lowerVolume rankE
  exact .andI (by ipra_le 0)
    (.andI (by ipra_le 𝔞 (two*(N*N)*level) * 𝔞 (two*(N*N)*level))
      (.andI (by ipra_le 0) (by ipra_le 0)))

/-- At the assignment of `rows_with_excess_nine`, `s + 10·U < t`. -/
theorem ten_fails_with_excess_nine (N level : PTm n) :
    Γ ⊢[PRAAx] le (succ (zero+num 10*rankE N level)) (num 10*rankE N level+num 9) := by
  ipra_le 8

/-- The selected rank of `rows_with_excess_nine` is at most the dimension. -/
theorem rank_le_dim (N level : PTm n) :
    Γ ⊢[PRAAx] le (rankE N level) (rankE N level+one) := by
  ipra_le 1

/-- **The rows with the constant eleven attained.** -/
theorem rows_at_eleven :
    Γ ⊢[PRAAx] rows one (num 5) (num 10) (num 11) zero (num 10) (num 110) zero zero (num 1000)
      zero zero zero (num 10) := by
  unfold rows upperVolume lowerVolume
  exact .andI (by ipra_le 0) (.andI (by ipra_le 0) (.andI (by ipra_le 0) (by ipra_le 0)))

/-- At the assignment of `rows_at_eleven`, `t = s + 11·U`. -/
theorem eleven_attained : Γ ⊢[PRAAx] (num 110 : PTm n) ≐ zero+num 11*num 10 := by
  ipra_ring

/-- At the assignment of `rows_at_eleven`, `s + 10·U < t`. -/
theorem ten_fails_at_eleven : Γ ⊢[PRAAx] le (succ (zero+num 10*num 10)) (num 110 : PTm n) := by
  ipra_le 9

/-- **The rows at full rank with a rounding error.** -/
theorem rows_at_full_rank :
    Γ ⊢[PRAAx] rows one (num 5) one one zero (num 10) (num 101) zero (num 11) (num 101)
      zero zero one zero := by
  unfold rows upperVolume lowerVolume
  exact .andI (by ipra_le 1) (.andI (by ipra_le 0) (.andI (by ipra_le 0) (by ipra_le 0)))

/-- At the assignment of `rows_at_full_rank`, `s + 10·U < t`. -/
theorem ten_fails_at_full_rank : Γ ⊢[PRAAx] le (succ (zero+num 10*num 10)) (num 101 : PTm n) := by
  ipra_le 0

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenCountermodel

#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenCountermodel.rows_with_excess_nine
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenCountermodel.ten_fails_with_excess_nine
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenCountermodel.rank_le_dim
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenCountermodel.rows_at_eleven
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenCountermodel.eleven_attained
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenCountermodel.ten_fails_at_eleven
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenCountermodel.rows_at_full_rank
#print axioms LeanProofs.IPRA.AnalyticNumberTheory.GRH.DeterminantTenCountermodel.ten_fails_at_full_rank
