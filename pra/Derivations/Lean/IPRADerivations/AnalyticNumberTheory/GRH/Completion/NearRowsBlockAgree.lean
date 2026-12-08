import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsBlockSubstStages

/-!
# Agreement of two scalar programs at two inputs

Every field of the configuration tower
`PrimeRemainderPairedSourceConfiguration.originalSource` is a program `p : PTm 1` of one input,
built from the programs of its `Inputs` by term-level functions (`pairFineDenominator`,
`sharedCoarseFloor`, `laterLogClock`, …). Its value at an input `y` is `scalarAt p y`.

`Agree Γ y y' p p'` is the derivation `Γ ⊢ p(y) ≐ p'(y')`: two programs, read at two inputs, have
provably equal values. This module derives the congruence of `Agree` under each term-level function
that occurs in the tower: if the arguments agree, the results agree. Each instance is the term
congruence `Prf.eqCongr` of the calculus applied to the function at variables, and uses the
substitution lemma of that function (`NearRowsBlockSubstFine`, `NearRowsBlockSubstStages`, and the
lemmas already in the source).

Nothing is assumed: all statements are congruences for arbitrary programs, inputs and contexts.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsBlockAgree

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GammaEulerConstantName (mesh subst_mesh)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open NearRowsBlockSubstFine
open NearRowsBlockSubstStages
open PrimeRemainderCenterObservation (center)
open PrimeRemainderChartCutoffGrowth (chartStage)
open PrimeRemainderChartProgramReadback
  (subst_chartStage subst_chosenCenterClock subst_uniformCenterCap)
open PrimeRemainderPairFineClock (cutoffDemand pairFineDenominator)
open PrimeRemainderPairScale (pairFineExtra)
open PrimeRemainderRationalEntrySchedule (entryPrecision)
open PrimeRemainderSharedEulerClocks (laterHarmonicHorizon laterLogClock)
open PrimeRemainderSharedScanSchedule (chartPrimePrecision sharedCoarseFloor sharedRatio)
open PrimeRemainderSharedSourceStages (subst_shared_floor)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderUniformCenterCap (cap)
open PrimeRemainderWindowFloorPayment (meshBudget)
open PrimeRemainderWindowFloorReadiness (floorLogStage floor_log_stage_at)
open SignedGammaMomentBudget (order)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {y y' : PTm n}

/-- The programs `p`, `p'` have provably equal values at the inputs `y`, `y'`. -/
abbrev Agree (Γ : List (Fm PTm n)) (y y' : PTm n) (p p' : PTm 1) : Prop :=
  Γ ⊢[PRAAx] scalarAt p y ≐ scalarAt p' y'

/-! ### Arithmetic -/

theorem agree_add {p p' r r' : PTm 1} (hp : Agree Γ y y' p p') (hr : Agree Γ y y' r r') :
    Agree Γ y y' (p+r) (p'+r') := by
  show Γ ⊢[PRAAx] scalarAt (p+r) y ≐ scalarAt (p'+r') y'
  ipra_congr (var 0+var 1 : PTm 2) with [hp, hr] using [scalarAt]

theorem agree_mul {p p' r r' : PTm 1} (hp : Agree Γ y y' p p') (hr : Agree Γ y y' r r') :
    Agree Γ y y' (p*r) (p'*r') := by
  show Γ ⊢[PRAAx] scalarAt (p*r) y ≐ scalarAt (p'*r') y'
  ipra_congr (var 0*var 1 : PTm 2) with [hp, hr] using [scalarAt]

theorem agree_succ {p p' : PTm 1} (hp : Agree Γ y y' p p') :
    Agree Γ y y' (succ p) (succ p') := by
  show Γ ⊢[PRAAx] scalarAt (succ p) y ≐ scalarAt (succ p') y'
  ipra_congr (succ (var 0) : PTm 1) with [hp] using [scalarAt]

theorem agree_pred {p p' : PTm 1} (hp : Agree Γ y y' p p') :
    Agree Γ y y' (pred p) (pred p') := by
  show Γ ⊢[PRAAx] scalarAt (pred p) y ≐ scalarAt (pred p') y'
  ipra_congr (pred (var 0) : PTm 1) with [hp] using [scalarAt]

theorem agree_double {p p' : PTm 1} (hp : Agree Γ y y' p p') :
    Agree Γ y y' (two*p) (two*p') := by
  show Γ ⊢[PRAAx] scalarAt (two*p) y ≐ scalarAt (two*p') y'
  ipra_congr (two*var 0 : PTm 1) with [hp] using [scalarAt]

theorem agree_pw {p p' r r' : PTm 1} (hp : Agree Γ y y' p p') (hr : Agree Γ y y' r r') :
    Agree Γ y y' (pw p r) (pw p' r') := by
  show Γ ⊢[PRAAx] scalarAt (pw p r) y ≐ scalarAt (pw p' r') y'
  ipra_congr (pw (var 0) (var 1) : PTm 2) with [hp, hr] using [scalarAt]

theorem agree_cube {p p' : PTm 1} (hp : Agree Γ y y' p p') :
    Agree Γ y y' (pw p (num 3)) (pw p' (num 3)) := by
  show Γ ⊢[PRAAx] scalarAt (pw p (num 3)) y ≐ scalarAt (pw p' (num 3)) y'
  ipra_congr (pw (var 0) (num 3) : PTm 1) with [hp] using [scalarAt, PTm.subst_num]

theorem agree_quo {p p' r r' : PTm 1} (hp : Agree Γ y y' p p') (hr : Agree Γ y y' r r') :
    Agree Γ y y' (quo p r) (quo p' r') := by
  show Γ ⊢[PRAAx] scalarAt (quo p r) y ≐ scalarAt (quo p' r') y'
  ipra_congr (quo (var 0) (var 1) : PTm 2) with [hp, hr] using [scalarAt]

theorem agree_fact {p p' : PTm 1} (hp : Agree Γ y y' p p') :
    Agree Γ y y' (fact p) (fact p') := by
  show Γ ⊢[PRAAx] scalarAt (fact p) y ≐ scalarAt (fact p') y'
  ipra_congr (fact (var 0) : PTm 1) with [hp] using [scalarAt]

/-! ### The functions of the fine stage -/

theorem agree_order {b b' : PTm 1} (hb : Agree Γ y y' b b') :
    Agree Γ y y' (order (succ b)) (order (succ b')) := by
  show Γ ⊢[PRAAx] scalarAt (order (succ b)) y ≐ scalarAt (order (succ b')) y'
  ipra_congr (order (succ (var 0)) : PTm 1) with [hb] using [scalarAt, subst_order]

theorem agree_cap {q q' d d' J J' : PTm 1} (hq : Agree Γ y y' q q') (hd : Agree Γ y y' d d')
    (hJ : Agree Γ y y' J J') : Agree Γ y y' (cap q d J) (cap q' d' J') := by
  show Γ ⊢[PRAAx] scalarAt (cap q d J) y ≐ scalarAt (cap q' d' J') y'
  ipra_congr (cap (var 0) (var 1) (var 2) : PTm 3) with [hq, hd, hJ]
    using [scalarAt, subst_uniformCenterCap]

theorem agree_pairFineExtra {q q' r r' d d' J J' a a' K K' : PTm 1}
    (hq : Agree Γ y y' q q') (hr : Agree Γ y y' r r') (hd : Agree Γ y y' d d')
    (hJ : Agree Γ y y' J J') (ha : Agree Γ y y' a a') (hK : Agree Γ y y' K K') :
    Agree Γ y y' (pairFineExtra q r d J a K) (pairFineExtra q' r' d' J' a' K') := by
  show Γ ⊢[PRAAx] scalarAt (pairFineExtra q r d J a K) y ≐ scalarAt (pairFineExtra q' r' d' J' a' K') y'
  ipra_congr (pairFineExtra (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hq, hr, hd, hJ, ha, hK] using [scalarAt, subst_pairFineExtra]

theorem agree_pairFineDenominator {q q' r r' d d' J J' a a' K K' e e' x x' : PTm 1}
    (hq : Agree Γ y y' q q') (hr : Agree Γ y y' r r') (hd : Agree Γ y y' d d')
    (hJ : Agree Γ y y' J J') (ha : Agree Γ y y' a a') (hK : Agree Γ y y' K K')
    (he : Agree Γ y y' e e') (hx : Agree Γ y y' x x') :
    Agree Γ y y' (pairFineDenominator q r d J a K e x) (pairFineDenominator q' r' d' J' a' K' e' x') := by
  show Γ ⊢[PRAAx] scalarAt (pairFineDenominator q r d J a K e x) y ≐
    scalarAt (pairFineDenominator q' r' d' J' a' K' e' x') y'
  ipra_congr (pairFineDenominator (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) :
      PTm 8) with [hq, hr, hd, hJ, ha, hK, he, hx] using [scalarAt, subst_pairFineDenominator]

theorem agree_cutoffDemand {q q' r r' a a' Q Q' K K' e e' : PTm 1}
    (hq : Agree Γ y y' q q') (hr : Agree Γ y y' r r') (ha : Agree Γ y y' a a')
    (hQ : Agree Γ y y' Q Q') (hK : Agree Γ y y' K K') (he : Agree Γ y y' e e') :
    Agree Γ y y' (cutoffDemand q r a Q K e) (cutoffDemand q' r' a' Q' K' e') := by
  show Γ ⊢[PRAAx] scalarAt (cutoffDemand q r a Q K e) y ≐ scalarAt (cutoffDemand q' r' a' Q' K' e') y'
  ipra_congr (cutoffDemand (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hq, hr, ha, hQ, hK, he] using [scalarAt, subst_cutoffDemand]

theorem agree_chartStage {q q' a a' Q Q' K K' : PTm 1}
    (hq : Agree Γ y y' q q') (ha : Agree Γ y y' a a') (hQ : Agree Γ y y' Q Q')
    (hK : Agree Γ y y' K K') :
    Agree Γ y y' (chartStage q a Q K) (chartStage q' a' Q' K') := by
  show Γ ⊢[PRAAx] scalarAt (chartStage q a Q K) y ≐ scalarAt (chartStage q' a' Q' K') y'
  ipra_congr (chartStage (var 0) (var 1) (var 2) (var 3) : PTm 4) with [hq, ha, hQ, hK]
    using [scalarAt, subst_chartStage]

theorem agree_centerClock {q q' J J' a a' Q Q' K K' : PTm 1}
    (hq : Agree Γ y y' q q') (hJ : Agree Γ y y' J J') (ha : Agree Γ y y' a a')
    (hQ : Agree Γ y y' Q Q') (hK : Agree Γ y y' K K') :
    Agree Γ y y' (PrimeRemainderChosenMeshChart.centerClock q J a Q K)
      (PrimeRemainderChosenMeshChart.centerClock q' J' a' Q' K') := by
  show Γ ⊢[PRAAx] scalarAt (PrimeRemainderChosenMeshChart.centerClock q J a Q K) y ≐
    scalarAt (PrimeRemainderChosenMeshChart.centerClock q' J' a' Q' K') y'
  ipra_congr (PrimeRemainderChosenMeshChart.centerClock (var 0) (var 1) (var 2) (var 3) (var 4) :
      PTm 5) with [hq, hJ, ha, hQ, hK] using [scalarAt, subst_chosenCenterClock]

/-! ### The functions of the scan and of the later stages -/

theorem agree_sharedCoarseFloor {A A' Q Q' K K' W W' D D' : PTm 1}
    (hA : Agree Γ y y' A A') (hQ : Agree Γ y y' Q Q') (hK : Agree Γ y y' K K')
    (hW : Agree Γ y y' W W') (hD : Agree Γ y y' D D') :
    Agree Γ y y' (sharedCoarseFloor A Q K W D) (sharedCoarseFloor A' Q' K' W' D') := by
  show Γ ⊢[PRAAx] scalarAt (sharedCoarseFloor A Q K W D) y ≐ scalarAt (sharedCoarseFloor A' Q' K' W' D') y'
  ipra_congr (sharedCoarseFloor (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hA, hQ, hK, hW, hD] using [scalarAt, subst_shared_floor]

theorem agree_sharedRatio {A A' W W' D D' E E' : PTm 1}
    (hA : Agree Γ y y' A A') (hW : Agree Γ y y' W W') (hD : Agree Γ y y' D D')
    (hE : Agree Γ y y' E E') :
    Agree Γ y y' (sharedRatio A W D E) (sharedRatio A' W' D' E') := by
  show Γ ⊢[PRAAx] scalarAt (sharedRatio A W D E) y ≐ scalarAt (sharedRatio A' W' D' E') y'
  ipra_congr (sharedRatio (var 0) (var 1) (var 2) (var 3) : PTm 4) with [hA, hW, hD, hE]
    using [scalarAt, subst_sharedRatio]

theorem agree_chartPrimePrecision {A A' D D' : PTm 1}
    (hA : Agree Γ y y' A A') (hD : Agree Γ y y' D D') :
    Agree Γ y y' (chartPrimePrecision A D) (chartPrimePrecision A' D') := by
  show Γ ⊢[PRAAx] scalarAt (chartPrimePrecision A D) y ≐ scalarAt (chartPrimePrecision A' D') y'
  ipra_congr (chartPrimePrecision (var 0) (var 1) : PTm 2) with [hA, hD]
    using [scalarAt, subst_chartPrimePrecision]

theorem agree_gridCutoffExponent {A A' R R' : PTm 1}
    (hA : Agree Γ y y' A A') (hR : Agree Γ y y' R R') :
    Agree Γ y y' (PrimeRemainderZerothGridSchedule.cutoffExponent A R)
      (PrimeRemainderZerothGridSchedule.cutoffExponent A' R') := by
  show Γ ⊢[PRAAx] scalarAt (PrimeRemainderZerothGridSchedule.cutoffExponent A R) y ≐
    scalarAt (PrimeRemainderZerothGridSchedule.cutoffExponent A' R') y'
  ipra_congr (PrimeRemainderZerothGridSchedule.cutoffExponent (var 0) (var 1) : PTm 2)
    with [hA, hR] using [scalarAt, subst_gridCutoffExponent]

theorem agree_unit {p p' : PTm 1} (hp : Agree Γ y y' p p') :
    Agree Γ y y' (unit p) (unit p') := by
  show Γ ⊢[PRAAx] scalarAt (unit p) y ≐ scalarAt (unit p') y'
  ipra_congr (unit (var 0) : PTm 1) with [hp] using [scalarAt, subst_unit]

theorem agree_entryPrecision {r r' C C' : PTm 1}
    (hr : Agree Γ y y' r r') (hC : Agree Γ y y' C C') :
    Agree Γ y y' (entryPrecision r C) (entryPrecision r' C') := by
  show Γ ⊢[PRAAx] scalarAt (entryPrecision r C) y ≐ scalarAt (entryPrecision r' C') y'
  ipra_congr (entryPrecision (var 0) (var 1) : PTm 2) with [hr, hC]
    using [scalarAt, subst_entryPrecision]

theorem agree_laterLogClock {q q' d d' a a' Q Q' X X' u u' e e' p p' : PTm 1}
    (hq : Agree Γ y y' q q') (hd : Agree Γ y y' d d') (ha : Agree Γ y y' a a')
    (hQ : Agree Γ y y' Q Q') (hX : Agree Γ y y' X X') (hu : Agree Γ y y' u u')
    (he : Agree Γ y y' e e') (hp : Agree Γ y y' p p') :
    Agree Γ y y' (laterLogClock q d a Q X u e p) (laterLogClock q' d' a' Q' X' u' e' p') := by
  show Γ ⊢[PRAAx] scalarAt (laterLogClock q d a Q X u e p) y ≐
    scalarAt (laterLogClock q' d' a' Q' X' u' e' p') y'
  ipra_congr (laterLogClock (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) :
      PTm 8) with [hq, hd, ha, hQ, hX, hu, he, hp] using [scalarAt, subst_laterLogClock]

theorem agree_mesh {p p' : PTm 1} (hp : Agree Γ y y' p p') :
    Agree Γ y y' (mesh p) (mesh p') := by
  show Γ ⊢[PRAAx] scalarAt (mesh p) y ≐ scalarAt (mesh p') y'
  ipra_congr (mesh (var 0) : PTm 1) with [hp] using [scalarAt, subst_mesh]

theorem agree_laterHarmonicHorizon {p p' S S' C C' D D' L L' : PTm 1}
    (hp : Agree Γ y y' p p') (hS : Agree Γ y y' S S') (hC : Agree Γ y y' C C')
    (hD : Agree Γ y y' D D') (hL : Agree Γ y y' L L') :
    Agree Γ y y' (laterHarmonicHorizon p S C D L) (laterHarmonicHorizon p' S' C' D' L') := by
  show Γ ⊢[PRAAx] scalarAt (laterHarmonicHorizon p S C D L) y ≐
    scalarAt (laterHarmonicHorizon p' S' C' D' L') y'
  ipra_congr (laterHarmonicHorizon (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hp, hS, hC, hD, hL] using [scalarAt, subst_laterHarmonicHorizon]

/-- The floor stage of the logarithm clock reads the scale and the denominator of its grid at the
input, and the exponent. -/
theorem agree_floorLogStage {g g' : Grid} {b b' : PTm 1}
    (ha : Agree Γ y y' g.scale g'.scale) (hS : Agree Γ y y' g.denominator g'.denominator)
    (hb : Agree Γ y y' b b') :
    Agree Γ y y' (floorLogStage g (var 0) b) (floorLogStage g' (var 0) b') := by
  show Γ ⊢[PRAAx] scalarAt (floorLogStage g (var 0) b) y ≐ scalarAt (floorLogStage g' (var 0) b') y'
  rw [floor_log_stage_at, floor_log_stage_at]
  ipra_congr (binaryLength (pw (var 0) (var 1)*(num 6+two*(pw (var 0) (num 4)*var 2))) : PTm 3)
    with [ha, hb, hS] using [floorLogStage, meshBudget, subst_binaryLength, PTm.subst_num]

/-! ### The functions of the centre -/

theorem agree_table {q q' d d' : PTm 1} (hq : Agree Γ y y' q q') (hd : Agree Γ y y' d d') :
    Agree Γ y y' (table q d) (table q' d') := by
  show Γ ⊢[PRAAx] scalarAt (table q d) y ≐ scalarAt (table q' d') y'
  ipra_congr (table (var 0) (var 1) : PTm 2) with [hq, hd]
    using [scalarAt, PrimeRemainderRealMeanRows.subst_table]

theorem agree_center {s s' q q' d d' J J' T T' : PTm 1}
    (hs : Agree Γ y y' s s') (hq : Agree Γ y y' q q') (hd : Agree Γ y y' d d')
    (hJ : Agree Γ y y' J J') (hT : Agree Γ y y' T T') :
    Agree Γ y y' (center s q d J T) (center s' q' d' J' T') := by
  show Γ ⊢[PRAAx] scalarAt (center s q d J T) y ≐ scalarAt (center s' q' d' J' T') y'
  ipra_congr (center (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with [hs, hq, hd, hJ, hT]
    using [scalarAt, subst_center]

theorem agree_centerPosValue {z z' F F' : PTm 1}
    (hz : Agree Γ y y' z z') (hF : Agree Γ y y' F F') :
    Agree Γ y y' (centerPosValue z F) (centerPosValue z' F') := by
  show Γ ⊢[PRAAx] scalarAt (centerPosValue z F) y ≐ scalarAt (centerPosValue z' F') y'
  ipra_congr (centerPosValue (var 0) (var 1) : PTm 2) with [hz, hF]
    using [scalarAt, subst_centerPosValue]

theorem agree_centerNegValue {z z' F F' : PTm 1}
    (hz : Agree Γ y y' z z') (hF : Agree Γ y y' F F') :
    Agree Γ y y' (centerNegValue z F) (centerNegValue z' F') := by
  show Γ ⊢[PRAAx] scalarAt (centerNegValue z F) y ≐ scalarAt (centerNegValue z' F') y'
  ipra_congr (centerNegValue (var 0) (var 1) : PTm 2) with [hz, hF]
    using [scalarAt, subst_centerNegValue]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsBlockAgree
