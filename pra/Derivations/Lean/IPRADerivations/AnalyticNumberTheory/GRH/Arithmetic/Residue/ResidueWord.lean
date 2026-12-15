import IPRADerivations.Algebra.PolynomialWords.CyclotomicWord
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.WideRange

/-!
# GRH in iPRA, step 11: the coefficient word of `X^m − 1`

The factor count of obligation F2 runs over the base-`p` word `residueWord(m, H, u, v, p)` of the
lower coefficients of the monic polynomial of the sentence. At `(H, u, v) = (0, 0, 1)` that
polynomial is `X^m − 1`: its constant coefficient is `−1 ≡ p − 1` and the others vanish. `Algebra/PolynomialWords/RootDegreeReading`
proves inside iPRA that `residueWord(m, 0, 0, 1, p) = p ∸ 1` for `m ≥ 1` and `p ≥ 2`
(`residue_eq`). It reads the packet's digit extraction through `Riemann/DivisionReading`, so every step
is a statement of `Core/Division`.

With it, the remaining finite-field premise no longer mentions the coefficient word:
`factorWordBound` states `factorSum(p, j, m, p ∸ 1) ≤ m` for `p` passing the prime test,
`p ≥ 2`, `j ≥ 1`, `m ≥ 1`, and
`Algebra/PolynomialWords/CyclotomicWord.factor_of_word` derives `factorBound` from it (the case `m = 0` is an empty sum).
`grh_of_word_and_ratio_bounds_wide` restates the endpoint.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-- The closed judgment from the word form of the factor count and the two ratio bounds for
`n > K(m)²`. -/
theorem grh_of_word_and_ratio_bounds_wide (hw : ([] : List (Fm PTm 3)) ⊢[PRAAx] factorWordBound)
    (forward : ([] : List (Fm PTm 2)) ⊢[PRAAx] largeRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[PRAAx] largeRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_factor_and_ratio_bounds_wide (factor_of_word hw) forward backward

/-- The same from classical-PRA derivations of the three quantifier-free premises. -/
theorem grh_of_classical_word_and_ratio_bounds_wide
    (hw : ([] : List (Fm PTm 3)) ⊢[CPRAAx] factorWordBound)
    (forward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] largeRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] largeRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_word_and_ratio_bounds_wide
    (qf_conservative ⟨le_QF _ _, le_QF _ _, le_QF _ _, le_QF _ _, le_QF _ _⟩ hw)
    (qf_conservative ⟨lt_QF _ _, le_QF _ _⟩ forward) (qf_conservative ⟨lt_QF _ _, le_QF _ _⟩ backward)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
