import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCentreShift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeDecay

/-! Both endpoint terms in the centering correction are genuine
high-frequency samples at the later coordinate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCentreShiftBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_den)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open MetricTactics (bounded_difference_same)
open TerminalVacuumJacobiAddressedWindow (window)
open TerminalVacuumJacobiCentreShift (difference)
open TerminalVacuumJacobiGaugeDecay (sample_decay)
open TerminalVacuumJacobiGaugeWindow (holomorphicWindow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cap : PTm n := two*(num 3*pw (num 3) (num 8))

theorem tail_bound (p q N c e H M : PTm n) (a b O : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le e c)
    (high : Γ ⊢[PRAAx] le (num 8) M) (clock : Γ ⊢[PRAAx] le (num 6*succ M) q)
    (next : Γ ⊢[PRAAx] ZT.eq (quotient b N) (quotient O N+ZT.ofNat one)) :
    Γ ⊢[PRAAx] distanceBounded (holomorphicWindow p q N c e H (succ M) a b)
      (window p q N c e H (succ M) a b O) cap (unit (num 6*M)) := by
  let D := num 6*M
  have ordered : Γ ⊢[PRAAx] le D (num 6*succ M) :=
    mul_le_mul_left (num 6) (le_succ_self M)
  have low := sample_decay true p q N c e H M a b hN he hc high (le_trans ordered clock)
  have highSample := sample_decay false p q N c e H (succ M) a b hN he hc (le_trans high (le_succ_self M)) clock
  have hD : Γ ⊢[PRAAx] le one (unit D) := unit_positive D
  have less := bounded_radius_mono_den hD (unit_monotone ordered) highSample
  exact bound_congr (difference p q N c e H M a b O hN next).eqSymm (by unfold cap; ipra_ring)
    (.eqRefl _) (bounded_difference_same hD low less)

theorem paid_tail (p q N c e H M u v : PTm n) (a b O : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le e c)
    (high : Γ ⊢[PRAAx] le (num 8) M) (clock : Γ ⊢[PRAAx] le (num 6*succ M) q)
    (next : Γ ⊢[PRAAx] ZT.eq (quotient b N) (quotient O N+ZT.ofNat one))
    (step : Γ ⊢[PRAAx] le one (u+v)) (paid : Γ ⊢[PRAAx] le (N*N) (unit (num 6*M))) :
    Γ ⊢[PRAAx] distanceBounded (holomorphicWindow p q N c e H (succ M) a b)
      (window p q N c e H (succ M) a b O)
      ((num 7*cap)*((u+v)*(u+v))) (num 7*(N*N)) := by
  have hD := Common.one_le_mul _ _ (by ipra_le! : Γ ⊢[PRAAx] le one (num 7))
    (Common.one_le_mul _ _ hN hN)
  apply distance_radius_mono _ _ _ _ _ _ (unit_positive _) hD ?_
    (tail_bound p q N c e H M a b O hN he hc high clock next)
  have sq := Common.one_le_mul _ _ step step
  have eq := Common.mul_le_mul paid sq
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 7*cap) eq)

#print axioms tail_bound
#print axioms paid_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCentreShiftBound
