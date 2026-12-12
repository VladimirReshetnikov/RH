import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSignedRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCentreShiftRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGeometricWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiComplexWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCentreShiftBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiQuotientInterval

/-! The signed complex Taylor error sums over the original fixed
addresses while the new point lies at any of the three centers. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient subst_quotient)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open ComplexLogarithmRemainder (code subst_code)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalHorner (qmul ofGaussian subst_ofGaussian)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono_same)
open GaussianRationalReciprocal (bound_congr)
open QSumTactics (qsum_distance_add_same)
open TerminalVacuumJacobiAddressedWindow (window)
open TerminalVacuumJacobiCentreShiftBound (paid_tail)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiSignedRate (row_rate)
open TerminalVacuumJacobiCentreShiftRows (residualBody residualData subst_residualData residual_fold residual_at)
open TerminalVacuumJacobiDerivativeRows (derivativeWindow)
open TerminalVacuumJacobiGaugeWindow (holomorphicWindow)
open TerminalVacuumJacobiGeometricWindow (cappedDecay sum_capped)
open TerminalVacuumJacobiHorizontalRate (maxFrequency)
open TerminalVacuumJacobiSnapshotWindow (subst_root subst_numerator subst_denominator)
open TerminalVacuumJacobiSignedGeometry (displacement displacementNumerator size realCoordinate)
open TerminalVacuumJacobiSignedInterval (centreCases)
open TerminalVacuumJacobiVerticalIncrement (extent)
open TerminalVacuumJacobiVerticalRate (clockCost)
open TerminalVacuumJacobiVerticalWindow
  (pairError subst_pairError subst_extent subst_clockCost subst_maxFrequency)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst realCoordinate [ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]
ipra_subst size
ipra_subst displacementNumerator [ZT.subst_mul,ZT.subst_ofNat]
ipra_subst displacement

private theorem eighth_power (j : PTm n) : Γ ⊢[PRAAx] pw (num 8) j ≐ unit (num 3*j) :=
  (congrAp2 powF (.eqRefl j) (pw_numeral 2 3).eqSymm).eqTrans (pw_pow two (num 3) j)

/-- The actual complex Taylor remainder has an explicit cutoff-independent
radius quadratic in the sum of the physical coordinate steps. -/
theorem fixed_window_rate (p q N d h H B K t : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size u v))
    (early : Γ ⊢[PRAAx] le (zabs b) H) (late : Γ ⊢[PRAAx] le (zabs (b+v)) H)
    (band : Γ ⊢[PRAAx] le (zabs b) (N*B))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h)
    (clock : Γ ⊢[PRAAx] le t q) (qTail : Γ ⊢[PRAAx] le (num 6*K) q)
    (paid : Γ ⊢[PRAAx] le (clockCost N K) (unit t))
    (small : Γ ⊢[PRAAx] le (extent d*maxFrequency B K*(size u v)) N)
    (centre : Γ ⊢[PRAAx] centreCases N b (b+v)) :
    let c := numerator d h
    let e := denominator h
    let X := holomorphicWindow p q N c e H K a b
    let Y := window p q N c e H K (a+u) (b+v) b
    Γ ⊢[PRAAx] distanceBounded (qsub Y X)
      (qmul (displacement d h N u v) (derivativeWindow p q N c e H h K a b))
      (num 8*((num 64*pairError d B)*((size u v)*(size u v)))) (num 7*(N*N)) := by
  intro c e X Y
  let Z := displacement d h N u v
  let y := residualData p q N c e H h Z a b (a+u) (b+v)
  let A := (num 64*pairError d B)*((size u v)*(size u v))
  let D := N*N
  have h64 : Γ ⊢[PRAAx] le one (num 64) := by ipra_le!
  have hPair : Γ ⊢[PRAAx] le one (pairError d B) :=
    Common.one_le_mul _ _ Common.one_le_two (Common.one_le_succ _)
  have hA : Γ ⊢[PRAAx] le one A :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ h64 hPair)
      (Common.one_le_mul _ _ step step)
  have hD := Common.one_le_mul _ _ hN hN
  have rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶
      cappedDecay residualBody (var 0) (Syn.shift y) (Syn.shift A) (Syn.shift D)) := by
    ipra_enter [hj] with [hN,hd,step,early,late,band,hp,hh,clock,qTail,paid,small,centre] using
      [y,Z,c,e,A,D,subst_pairError,subst_residualData,subst_zabs,subst_phasePrecisionFloor,
        subst_unit,subst_clockCost,subst_maxFrequency,subst_extent,subst_displacement,subst_root,subst_numerator,
        subst_denominator,centreCases,subst_size,ZT.subst_eq,ZT.subst_add,ZT.subst_ofNat,subst_quotient]
    ipra_scope j sh Δ
    let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
    let a' := w a
    let b' := w b
    let u' := w u
    let v' := w v
    let c' := numerator (sh d) (sh h)
    let e' := denominator (sh h)
    let Z' := displacement (sh d) (sh h) (sh N) u' v'
    have modeBound (back : Bool) := row_rate back (sh p) (sh q) (sh N) (sh d) (sh h) (sh H) (sh t)
      (sh B) (sh K) j a' b' u' v' hN hd step early late band hj hp hh clock qTail paid small centre
    have hT := Common.one_le_mul _ _ (Common.one_le_mul _ _ hN hN) (unit_positive (Γ := Δ) (num 3*j))
    have row := qsum_distance_add_same hT (modeBound false) (modeBound true)
    have eq := residual_at (Γ := Δ) (sh p) (sh q) (sh N) c' e' (sh H) (sh h) Z' j a' b'
      (a'+u') (b'+v')
    exact bound_congr eq.eqSymm (by unfold pairError u' v' w sh Syn.shift; ipra_ring)
      (congrMul (.eqRefl _) (eighth_power j).eqSymm) row
  have folded := sum_capped residualBody K y A D hA hD rows
  exact bound_congr (residual_fold p q N c e H h Z K a b (a+u) (b+v)).eqSymm
    (.eqRefl _) (.eqRefl _) folded

#print axioms fixed_window_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedWindow
