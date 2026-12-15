import IPRADerivations.Algebra.PolynomialWords.RootDegreeReading
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RatioEndpoint

/-!
# GRH in iPRA, step 8: the exponent bound reduced to the finite-field factor count

The trivial range (`GRH/Primes/Bounds/TrivialRange`) uses the open-formula premise `degreeBound`:
`rootDegree(m, 0, 0, 1, p, j) ≤ m`. The compiled symbol `PacketPolynomial.rootDegree` branches:

* at `p < 2` it is `0`;
* at `j = 0` it is the degree `m`;
* otherwise it is `factorSum(p, j, m, w)` with `w = residueWord(m, 0, 0, 1, p)`, the sum of the
  degrees of the distinct monic irreducible factors of `X^m − 1` over `F_p` whose degree divides `j`.

`Algebra/PolynomialWords/RootDegreeReading` reads that branching inside iPRA (`readRootDegree`) and settles the first two
branches, so `degreeBound` follows from the single remaining finite-field statement
`factorBound` (`degree_of_factor`): for `p` passing the prime test, `p ≥ 2` and `j ≥ 1`,
`factorSum(p, j, m, w) ≤ m`. That is
the counting half of obligation F2: distinct monic irreducible divisors of a monic polynomial of
degree `m` have total degree at most `m`. `grh_of_factor_and_ratio_bounds` restates the endpoint
with this premise.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage RiemannIPRA
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-- The exponent bound from the factor count. -/
theorem degree_of_factor (hf : ([] : List (Fm PTm 3)) ⊢[PRAAx] factorBound) :
    ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound :=
  .impI (degree_core hf.wk Prf.hyp0)

/-- The closed judgment from the factor count and the two ratio bounds for `m ≤ n`. -/
theorem grh_of_factor_and_ratio_bounds (hf : ([] : List (Fm PTm 3)) ⊢[PRAAx] factorBound)
    (forward : ([] : List (Fm PTm 2)) ⊢[PRAAx] smallRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[PRAAx] smallRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_degree_and_ratio_bounds (degree_of_factor hf) forward backward

/-- The same from classical-PRA derivations of the three quantifier-free premises. -/
theorem grh_of_classical_factor_and_ratio_bounds
    (hf : ([] : List (Fm PTm 3)) ⊢[CPRAAx] factorBound)
    (forward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] smallRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] smallRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_factor_and_ratio_bounds
    (qf_conservative ⟨le_QF _ _, le_QF _ _, le_QF _ _, le_QF _ _⟩ hf)
    (qf_conservative ⟨le_QF _ _, le_QF _ _⟩ forward) (qf_conservative ⟨le_QF _ _, le_QF _ _⟩ backward)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
