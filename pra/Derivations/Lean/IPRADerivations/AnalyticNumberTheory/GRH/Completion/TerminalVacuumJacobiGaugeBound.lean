import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeCofinal

/-! A uniform bound for the actual damped Jacobi series at all paid cutoffs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono norm_from_distance_same)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open MetricTactics (bounded_sum_same)
open TerminalVacuumJacobiGaugeWindow
  (holomorphicBody holomorphicData holomorphicWindow holomorphic_body_at subst_holomorphicData)
open TerminalVacuumJacobiGaugeSnapshot (sample_bound)
open TerminalVacuumJacobiGaugeDecay (rowCap subst_rowCap)
open TerminalVacuumJacobiGaugeTail (cutoff_tail)
open TerminalVacuumJacobiIndex (mode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => pw (num 3) (num 8)

def cap : PTm n := num 8*rowCap+num 8*(num 4*C)

private def prefixRowCap : PTm n := num 4*C
ipra_subst prefixRowCap [pw]

private theorem prefix_bound (p q N c e H J : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] bounded (holomorphicWindow p q N c e H J a b) (J*prefixRowCap) one := by
  ipra_qsum_bound prefixRowCap one [_hj] with [hN,he] using
    [holomorphicWindow,subst_holomorphicData,subst_prefixRowCap]
  ipra_scope j sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  have atSign (back : Bool) := sample_bound (sh p) (sh q) (sh N) (sh c) (sh e) (sh H)
    (w a) (w b) (mode back (sh N) (w b) j) hN he
  have both := bounded_sum_same (le_refl one) (atSign false) (atSign true)
  have read := holomorphic_body_at (Γ := Δ) (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) j (w a) (w b)
  exact bound_congr read.eqSymm (by unfold prefixRowCap; ipra_ring) (.eqRefl _) both

/-- The actual damped value has a norm bound independent of the chart
and the paid observation clocks. -/
theorem uniform_bound (p q N c e H K : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le e c)
    (hK : Γ ⊢[PRAAx] le (num 8) K) (hour : Γ ⊢[PRAAx] le (num 6*K) q) :
    Γ ⊢[PRAAx] bounded (holomorphicWindow p q N c e H K a b) cap one := by
  let J : PTm n := num 8
  let L := monus K J
  let A : PTm n := num 8*rowCap
  let D := num 7*pw (num 8) J
  have er : Γ ⊢[PRAAx] K ≐ J+L := eq_add_of_le hK
  have late := le_congr (congrMul (.eqRefl (num 6)) er) (.eqRefl _) hour
  have tail := cutoff_tail p q N c e H J L a b hN he hc (le_refl _) late
  have read := sum_index_congr holomorphicBody er.eqSymm (.eqRefl (holomorphicData p q N c e H a b))
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ (by ipra_le!)
    (GaussianFactorBudget.power_positive _ _ (by ipra_le!))
  have fit : Γ ⊢[PRAAx] le (A*one) (A*D) := mul_le_mul_left _ hD
  have dist := distance_radius_mono _ _ _ _ _ _ hD (le_refl one) fit
    (distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) tail)
  exact norm_from_distance_same (le_refl one) dist (prefix_bound p q N c e H J a b hN he)

#print axioms uniform_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeBound
