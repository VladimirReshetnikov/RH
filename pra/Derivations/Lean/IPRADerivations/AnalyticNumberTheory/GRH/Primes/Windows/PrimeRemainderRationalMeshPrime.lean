import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianRationalGeometricGap
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalMeshEntryRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalPrimeBridge

/-! At every original literal mesh node, the separately paid root,
terminal, and coarse rates feed the variable finite Euler observation. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalMeshPrime

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalGeometricGap (coarseGap)
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (harmonicSlope)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderObservedEntryFold (Observation)
open PrimeRemainderRationalEntrySchedule
  (coarseFloor coarse_floor_payments entryPrecision rootPrecision root_precision_payment)
open PrimeRemainderRationalFold (normalizedSeries)
open PrimeRemainderRationalMeshEntryRows (entry_rows_at_mesh)
open PrimeRemainderRationalNegativeRate (literal_negative_rate_against_physical)
open PrimeRemainderRationalPrimeBridge (prime_fold_against_finite)
open PrimeRemainderRationalRateGap (node_gap_against_physical)
open PrimeRemainderVariableFiniteEuler (observedMean)
open PrimeRemainderVariableFiniteEulerName (realRootClock)
open PrimeRemainderZerothGridSchedule (cutoffExponent horizonRatio)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open SignedGammaRationalMeshBase (nodeDenominator nodeNumerator node_gap_budget node_ratio)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Set the fine mesh and observation precision first, then use a
single later coarse denominator and the literal active cutoff. -/
theorem literal_mesh_prime_against_finite (o : Observation) (U V : PTm 1) (data : SmoothingData)
    (x Q j T M L K₀ p floor r target : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt o.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt o.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt o.length x))
    (hQ : Γ ⊢[PRAAx] le one Q) (hj : Γ ⊢[PRAAx] le j T)
    (hM : Γ ⊢[PRAAx] le one M)
    (hL : Γ ⊢[PRAAx] le (M*succ (scalarAt o.grid.denominator x)) L)
    (hK₀ : Γ ⊢[PRAAx] le one K₀)
    (hX : Γ ⊢[PRAAx] le (scalarAt (lastCutoff o.grid (pred o.length)) x) (scalarAt data.cutoff x))
    (hCut : Γ ⊢[PRAAx] le one (scalarAt data.cutoff x))
    (hMesh : Γ ⊢[PRAAx] le one (scalarAt data.mesh x))
    (mesh : Γ ⊢[PRAAx] scalarAt data.mesh x ≐ GammaEulerConstantName.mesh p) :
    let a := scalarAt o.grid.scale x
    let S := scalarAt o.grid.denominator x
    let A := pw a (num 3)
    let X := scalarAt (lastCutoff o.grid (pred o.length)) x
    let b := A*Q
    let m := Q+A*j
    let R := horizonRatio A (succ r) target
    let C := unit (cutoffExponent A R)
    let e := entryPrecision (succ r) C
    let c := p+num 552
    let K := realRootClock X floor p b m
    let q := scalarAt data.modulus x
    let d := scalarAt data.twist x
    let J := fact (scalarAt data.cutoff x)*fact (scalarAt data.horizon x)
    let Z := harmonicSlope a S M L
    let u := nodeNumerator S Z (fact L) Q K₀ j
    let v := nodeDenominator S Z (fact L) Q K₀ j
    (Γ ⊢[PRAAx] scalarAt U x ≐ u) →
    (Γ ⊢[PRAAx] scalarAt V x ≐ v) →
    (Γ ⊢[PRAAx] le (S*R) (scalarAt o.length x)) →
    (Γ ⊢[PRAAx] le (scalarAt o.length x) (S*succ R)) →
    (Γ ⊢[PRAAx] le (scalarAt data.cutoff x) C) →
    (Γ ⊢[PRAAx] le (scalarAt data.mesh x*C) (scalarAt data.horizon x)) →
    (Γ ⊢[PRAAx] le (scalarAt data.mesh x*pw two (two*(two*C))) (scalarAt data.horizon x)) →
    (Γ ⊢[PRAAx] le (coarseFloor A Q T (succ R) e) S) →
    (Γ ⊢[PRAAx] le (rootPrecision b C e) floor) →
    (Γ ⊢[PRAAx] le one q) →
    (Γ ⊢[PRAAx] Primes.prime d) → (Γ ⊢[PRAAx] par d ≐ one) → (Γ ⊢[PRAAx] gcd q d ≐ one) →
    (Γ ⊢[PRAAx] le (twistPhaseClock d e) c) →
    (Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q e)) c) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint one J) (normalizedSeries o.grid o.length U V data x))
      (qmul (radiusPoint b (b+m)) (observedMean q d c p K b m X)) one (unit r)) := by
  intro a S A X b m R C e c K q d J Z u v eU eV tail endH cap hLC hCheb coarse root hq hd ho hc hp ht
  let U' := scalarAt U x
  let V' := scalarAt V x
  let w := radiusPoint U' V'
  have hF := factorial_positive (Γ := Γ) L
  have ratio := node_ratio S Z (fact L) Q K₀ j hS hF hQ
  have strict : Γ ⊢[PRAAx] lt U' V' := lt_congr eU.eqSymm eV.eqSymm ratio.andE₂.andE₁
  have hV : Γ ⊢[PRAAx] le one V' := le_congr (.eqRefl one) eV.eqSymm
    (le_trans ratio.andE₁ (le_of_lt ratio.andE₂.andE₁))
  have gap := node_gap_budget S Z (fact L) Q K₀ j hF hQ
  have commonGap : Γ ⊢[PRAAx] le V' (succ S*monus V' U') :=
    le_congr eV.eqSymm (congrMul (.eqRefl _) (congrMonus eV.eqSymm eU.eqSymm)) gap
  have pay := coarse_floor_payments A Q j T (succ R) e S hj hQ coarse
  have coarseNear := node_gap_against_physical a S Q M L K₀ j hS hQ hM hL hK₀ pay.andE₁
  have ratioEq : Γ ⊢[PRAAx] w ≐ qmul (radiusPoint S (succ S))
    (GaussianRationalReciprocal.power (SignedGammaExponentialRateStep.multiplier Z (fact L) Q K₀) j) :=
    (radius_congr eU eV).eqTrans ratio.andE₂.andE₂.eqSymm
  have read : Γ ⊢[PRAAx] coarseGap S w ≐ coarseGap S
      (qmul (radiusPoint S (succ S))
        (GaussianRationalReciprocal.power (SignedGammaExponentialRateStep.multiplier Z (fact L) Q K₀) j)) :=
    qmul_congr (.eqRefl _) (qsub_congr (.eqRefl _) ratioEq)
  have near := distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) coarseNear
  have negative := literal_negative_rate_against_physical a S Q M L K₀ j
    hS hQ hM hL hK₀ pay.andE₁
  have negEq : Γ ⊢[PRAAx] radiusPoint (monus V' U'*pw (succ S) A)
    (monus (V'*pw (succ S) A) (U'*pw S A)) ≐
    radiusPoint (monus v u*pw (succ S) A) (monus (v*pw (succ S) A) (u*pw S A)) :=
    radius_congr (congrMul (congrMonus eV eU) (.eqRefl _))
      (congrMonus (congrMul eV (.eqRefl _)) (congrMul eU (.eqRefl _)))
  have neg := distance_radius_mono _ _ _ _ one (unit e) hS (unit_positive e)
    (le_congr (mul_comm _ _) (one_mul S).eqSymm pay.andE₂.andE₂.andE₁)
    (distance_congr negEq.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) negative)
  have rootPay := root_precision_payment b C e X floor p m root
  have rows := entry_rows_at_mesh o U V data x Q j (succ R) K c p e C ha hS hN hQ hV strict
    endH hX cap hMesh mesh hLC hCheb near pay.andE₂.andE₁ rootPay pay.andE₂.andE₂.andE₂.andE₁
    neg hq hd ho hc hp ht
  have hLCut := le_trans (mul_le_mul_left (scalarAt data.mesh x) cap) hLC
  have hChebCut := le_trans (mul_le_mul_left (scalarAt data.mesh x)
    (pw_le_pw_exp Common.one_le_two (mul_le_mul_left two (mul_le_mul_left two cap)))) hCheb
  exact prime_fold_against_finite o U V data x q d c p K b m r target hS hN hV strict commonGap
    hX hCut hMesh hLCut hChebCut tail cap rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalMeshPrime
