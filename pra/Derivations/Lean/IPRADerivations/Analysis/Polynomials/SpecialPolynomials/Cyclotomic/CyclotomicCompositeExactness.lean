import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicCompositeStage

/-!
# Exactness of every cyclotomic division

Notation as in `CyclotomicExactDivides`: `exactAt k` says that the monic division of
`X^(k+1) − 1` by `P_(k+1) = ∏_{d ∣ k+1, d < k+1} Φ_d` (the computed lists) leaves remainder zero,
and `cyclotomicExact N` says `exactAt k` for every `k < N`. `coprimeStages` is the coprimality step
of `CyclotomicCompositeStage`.

Proved, for arbitrary terms:
* `cyclotomic_exact`: from `coprimeStages`, `cyclotomicExact N` for every `N`;
* `exact_at`: from `coprimeStages`, `exactAt k` for every `k`.

Moved outside `GRH/` with zero `GRH/` direct or transitive imports (the GRH-specific
`selected_level_at_cyclotomic` remains in `GRH/Completion/CyclotomicCompositeLevel.lean`).
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicCompositeLevel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMonicReduction (reducedRemainder)
open CyclotomicExactDivides (exactAt cyclotomicExact divisorMonic divisorDegree exact_at_of)
open CyclotomicCompositeStage (coprimeStages exact_step)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial

section Exactness

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `cyclotomicExact N` as a bounded formula. -/
def exactSyntax (N : PTm n) : BFm n :=
  .all N (.eq (reducedRemainder (divisorMonic (var 0)) (binomial (succ (var 0))) (divisorDegree (var 0))
    (succ (var 0))) (GaussianRationalPolynomialBuffers.zeros (divisorDegree (var 0))))

theorem exact_formula (N : PTm n) : formula (exactSyntax N) = cyclotomicExact N := rfl

theorem exact_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) (ha : Γ ⊢[PRAAx] exactAt a) :
    Γ ⊢[PRAAx] exactAt b := by
  ipra_eqSubst (exactAt (var 0)) using h, ha

theorem exact_base : Γ ⊢[PRAAx] cyclotomicExact (zero : PTm n) := by
  unfold cyclotomicExact
  ipra_enter [hd]
  exact lt_zero_absurd _ hd

theorem exact_succ (N : PTm n) (hCop : Γ ⊢[PRAAx] coprimeStages) (ih : Γ ⊢[PRAAx] cyclotomicExact N) :
    Γ ⊢[PRAAx] cyclotomicExact (succ N) := by
  have top := exact_step N ih hCop
  unfold cyclotomicExact
  ipra_enter [hd] with [ih, top]
  ipra_cases lt_or_le (var 0) (Syn.shift N) as [hlt, hge] with [ih, top, hd]
  · exact exact_at_of _ _ ih hlt
  · exact exact_congr (le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans hd) hge).eqSymm top

/-- **Every division up to `N` is exact**, from the coprimality step. -/
theorem cyclotomic_exact (N : PTm n) (hCop : Γ ⊢[PRAAx] coprimeStages) :
    Γ ⊢[PRAAx] cyclotomicExact N := by
  ipra_binduct N
  · exact exact_base
  · ipra_step [ih] with [hCop]
    exact exact_succ _ hCop ih

/-- **Exactness at every `m = k+1`**: `∏_{d ∣ m, d < m} Φ_d` divides `X^m − 1`. -/
theorem exact_at (k : PTm n) (hCop : Γ ⊢[PRAAx] coprimeStages) : Γ ⊢[PRAAx] exactAt k :=
  exact_at_of (succ k) k (cyclotomic_exact (succ k) hCop) (le_refl _)

end Exactness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicCompositeLevel
