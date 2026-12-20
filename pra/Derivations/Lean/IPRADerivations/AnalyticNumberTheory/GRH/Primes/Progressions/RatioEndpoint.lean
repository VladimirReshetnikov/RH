import IPRADerivations.AnalyticNumberTheory.Riemann.BinaryLogarithmBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.TrivialRange

/-!
# GRH in iPRA, step 7: the endpoint without binary floors

The signed bounds of `GRH/Certificates/Reports/SignedEndpoint` compare the floor binary logarithms `b(A_m(2n))` and
`2 b(A_m(n))`. An analytic estimate naturally bounds the ratio `A_m(2n) / A_m(n)²` itself. This
module carries the two floors through (obligation E1, "the floor errors through the bit-log"):
the integer inequalities

    ratioForward:   2·A_m(2n)   ≤ A_m(n)² · 2^{hA}
    ratioBackward:  A_m(n)²     ≤ A_m(2n) · 2^{hA}

between the compiled prime products give the two signed bounds (`bits_forward`,
`bits_backward`, `forward_of_ratio`, `backward_of_ratio`). With the trivial range this gives
`grh_of_ratio_bounds`: the closed judgment from the degree bound and the two ratio bounds for
`m ≤ n`. In `ratioForward` the factor `2` absorbs the upper floor `A < 2^{b(A)+1}` of the larger
product; `ratioBackward` needs no factor, as in the addendum's `RawEndpoint`. A zero product needs no
estimate: the case analysis handles it.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage RiemannIPRA
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)

/-! ## The literal products under the two binders -/

/-- `A_m(X)` with `m = d₀ + 1` and `(H, u, v) = (0, 0, 1)`. -/
abbrev prodAt (X : PTm 2) : PTm 2 :=
  app primeProduct (five (degreeTm (Syn.var 1)) zero zero (succ zero) X)
/-- `A_m(n)`. -/
abbrev prodLo : PTm 2 := prodAt (cutoffTm (Syn.var 0))
/-- `A_m(2n)`. -/
abbrev prodHi : PTm 2 := prodAt (num 2 * cutoffTm (Syn.var 0))

/-- `2·A_m(2n) ≤ A_m(n)²·2^{hA}`. -/
abbrev ratioForward : Fm PTm 2 := le (num 2 * prodHi) ((prodLo * prodLo) * pw (num 2) priceAt)
/-- `A_m(n)² ≤ A_m(2n)·2^{hA}`. -/
abbrev ratioBackward : Fm PTm 2 := le (prodLo * prodLo) (prodHi * pw (num 2) priceAt)

theorem forward_of_ratio {Δ : List (Fm PTm 2)} (h : Δ ⊢[PRAAx] ratioForward) :
    Δ ⊢[PRAAx] forwardBound :=
  le_congr (readLogProduct _ _).eqSymm
    (congrAdd (congrAdd (readLogProduct _ _) (readLogProduct _ _)) (.eqRefl _)).eqSymm
    (bits_forward h)

theorem backward_of_ratio {Δ : List (Fm PTm 2)} (h : Δ ⊢[PRAAx] ratioBackward) :
    Δ ⊢[PRAAx] backwardBound :=
  le_congr (congrAdd (readLogProduct _ _) (readLogProduct _ _)).eqSymm
    (congrAdd (readLogProduct _ _) (.eqRefl _)).eqSymm
    (bits_backward h)

/-- The closed judgment from the two ratio bounds at every `(d₀, t)`. -/
theorem grh_of_ratio_bounds (forward : ([] : List (Fm PTm 2)) ⊢[PRAAx] ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[PRAAx] ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_signed_bounds (forward_of_ratio forward) (backward_of_ratio backward)

/-- The closed judgment from the degree bound and the two ratio bounds for `m ≤ n` only. -/
theorem grh_of_degree_and_ratio_bounds (hdeg : ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound)
    (forward : ([] : List (Fm PTm 2)) ⊢[PRAAx] smallRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[PRAAx] smallRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_degree_bound hdeg (.impI (forward_of_ratio (.impE forward.wk Prf.hyp0)))
    (.impI (backward_of_ratio (.impE backward.wk Prf.hyp0)))

/-- The same from classical-PRA derivations of the three quantifier-free premises. -/
theorem grh_of_classical_degree_and_ratio_bounds
    (hdeg : ([] : List (Fm PTm 3)) ⊢[CPRAAx] degreeBound)
    (forward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] smallRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] smallRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_degree_and_ratio_bounds (qf_conservative ⟨le_QF _ _, le_QF _ _⟩ hdeg)
    (qf_conservative ⟨le_QF _ _, le_QF _ _⟩ forward) (qf_conservative ⟨le_QF _ _, le_QF _ _⟩ backward)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
