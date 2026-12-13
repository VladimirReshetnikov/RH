import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiChartDerivative

/-! A chart-wide certificate for the native holomorphic Jacobi series.
Both point names and the local divided-difference modulus are supplied
at every rational interior anchor in the selected band. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHolomorphicChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode subst_decode)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianEuclideanDistanceName (pointCN)
open TerminalVacuumJacobiChartDerivative (chartDerivativeAt chart_differentiable_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def holomorphicOn (N d H B : PTm n) : Fm PTm n :=
  let sh := Syn.shift
  let N' := sh N
  let d' := sh d
  let H' := sh H
  let B' := sh B
  let a := decode (fstT (var 0))
  let b := decode (sndT (var 0))
  .all ((lt (zabs b) H' ⋏ le (zabs b) (N'*B')) ⟶
    pointCN TerminalVacuumJacobiGaugeValueName.nameF (TerminalVacuumJacobiGaugeValueName.data N' d' H' a b) ⋏
    pointCN TerminalVacuumJacobiDerivativeName.nameF (TerminalVacuumJacobiDerivativeName.data N' d' H' B' a b) ⋏
    chartDerivativeAt N' d' H' B' a b)

/-- The derivative certificate is internal at every anchor of the
open damped chart, for the actual normalized value and derivative
programs. -/
theorem holomorphic (N d H B : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] holomorphicOn N d H B := by
  unfold holomorphicOn
  ipra_enter [domain] with [hN,hd] using [subst_decode]
  ipra_scope x sh Δ
  exact chart_differentiable_at (sh N) (sh d) (sh H) (sh B) (decode (fstT x)) (decode (sndT x))
    hN hd domain.andE₁ domain.andE₂

#print axioms holomorphic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHolomorphicChart
