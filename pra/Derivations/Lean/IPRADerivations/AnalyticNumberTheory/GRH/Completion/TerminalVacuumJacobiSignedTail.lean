import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCentreShiftBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSignedInterval

/-! The fixed-address window changes by the same two-tail allowance
at an upward or downward cut, with exact agreement inside an interval. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient subst_quotient)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_den)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr)
open MetricTactics (bounded_difference_same distance_refl)
open TerminalVacuumJacobiAddressedWindow (window data subst_data body_at)
open TerminalVacuumJacobiCentreShift (difference_down)
open TerminalVacuumJacobiCentreShiftBound (cap tail_bound)
open TerminalVacuumJacobiCentredModes (same_mode sample_congr)
open TerminalVacuumJacobiGaugeDecay (sample_decay)
open TerminalVacuumJacobiGaugeWindow (holomorphicWindow subst_holomorphicData holomorphic_body_at)
open TerminalVacuumJacobiSignedInterval (centreCases)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem same_window (p q N c e H K : PTm n) (a b O : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (centre : Γ ⊢[PRAAx] ZT.eq (quotient O N) (quotient b N)) :
    Γ ⊢[PRAAx] window p q N c e H K a b O ≐ holomorphicWindow p q N c e H K a b := by
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_hj] with [hN,centre] using [subst_data,subst_holomorphicData,ZT.subst_eq,subst_quotient]
  ipra_scope j sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  let a' := w a
  let b' := w b
  let O' := w O
  have read (back : Bool) := sample_congr (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) a' b' _ _
    hN (same_mode (Γ := Δ) back (sh N) j O' b' centre)
  exact (body_at (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) j a' b' O').eqTrans
    ((qadd_congr (read false) (read true)).eqTrans
      (holomorphic_body_at (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) j a' b').eqSymm)

theorem tail_down (p q N c e H M : PTm n) (a b O : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le e c)
    (high : Γ ⊢[PRAAx] le (num 8) M) (clock : Γ ⊢[PRAAx] le (num 6*succ M) q)
    (down : Γ ⊢[PRAAx] ZT.eq (quotient O N) (quotient b N+ZT.ofNat one)) :
    Γ ⊢[PRAAx] distanceBounded (holomorphicWindow p q N c e H (succ M) a b)
      (window p q N c e H (succ M) a b O) cap (unit (num 6*M)) := by
  let D := num 6*M
  have ordered : Γ ⊢[PRAAx] le D (num 6*succ M) :=
    mul_le_mul_left (num 6) (le_succ_self M)
  have low := sample_decay false p q N c e H M a b hN he hc high (le_trans ordered clock)
  have highSample := sample_decay true p q N c e H (succ M) a b hN he hc (le_trans high (le_succ_self M)) clock
  have hD : Γ ⊢[PRAAx] le one (unit D) := unit_positive D
  have less := bounded_radius_mono_den hD (unit_monotone ordered) highSample
  exact bound_congr (difference_down p q N c e H M a b O hN down).eqSymm (by unfold cap; ipra_ring)
    (.eqRefl _) (bounded_difference_same hD low less)

theorem tail_for_centres (p q N c e H M : PTm n) (a b O : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le e c)
    (high : Γ ⊢[PRAAx] le (num 8) M) (clock : Γ ⊢[PRAAx] le (num 6*succ M) q)
    (centre : Γ ⊢[PRAAx] centreCases N O b) :
    Γ ⊢[PRAAx] distanceBounded (holomorphicWindow p q N c e H (succ M) a b)
      (window p q N c e H (succ M) a b O) cap (unit (num 6*M)) := by
  refine .orE centre ?_ ?_
  · exact distance_congr (.eqRefl _) (same_window p q N c e H (succ M) a b O hN.wk Prf.hyp0).eqSymm
      (.eqRefl _) (.eqRefl _) (distance_refl (unit_positive _))
  · exact .orE Prf.hyp0
      (tail_bound p q N c e H M a b O hN.wk.wk he.wk.wk hc.wk.wk high.wk.wk clock.wk.wk Prf.hyp0)
      (tail_down p q N c e H M a b O hN.wk.wk he.wk.wk hc.wk.wk high.wk.wk clock.wk.wk Prf.hyp0)

#print axioms tail_down
#print axioms tail_for_centres

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedTail
