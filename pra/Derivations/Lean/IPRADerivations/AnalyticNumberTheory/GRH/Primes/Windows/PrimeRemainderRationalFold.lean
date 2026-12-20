import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaSignedSampleJet
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianNaturalPowerSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalTerminal
import IPRADerivations.Core.BinderTactics

/-! Fold the original reweighted prime columns over the literal
integer prefix and its common normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalFold

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNaturalPowerSeries (powerSeries)
open GaussianCommonDenominatorSum (radiusBody radiusData radius_body_at radius_sum subst_radiusData)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum sum_multiply)
open GaussianRationalHorner (positive_product qmul subst_qmul)
open GaussianRationalMetric (distanceBounded qsub subst_qsub)
open GaussianRationalReciprocal (subst_power)
open GaussianRationalRiemannRefinement (sum_distance termsDistance)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderGeometricHinge (Hinge column_sum crossing hingeBody hingeMatrix momentNumerator packedGrid packed_denominator_at packed_scale_at
    primeHinge primeRemainderHinge)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderRationalColumnSuffix
  (columnCoefficient subst_columnCoefficient subst_columnDenominatorBase subst_columnNumeratorBase)
open PrimeRemainderRationalHinge (originalHinge power_series_hinge reweight unweightedRows)
open PrimeRemainderRationalTerminal (columnEntry original_prime_clipped_terminal_error)
open SignedGammaGeometricAmplitudeBound (sourceBound subst_sourceBound)
open SignedGammaSignedSampleJet (source_bound_from_sum)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The positive growth base is common to the entire integer prefix. -/
def largeBaseAt (grid : Grid) (x : PTm n) : PTm n :=
  pw (succ (scalarAt grid.denominator x)) (pw (scalarAt grid.scale x) (num 3))

ipra_subst largeBaseAt [subst_scalarAt,pw,subst_ap2,PTm.subst_num]

private theorem large_base_at (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (x : PTm n) :
    scalarAt (originalHinge grid horizon data).largeBase x = largeBaseAt grid (sndT x) := by
  have read : scalarAt (originalHinge grid horizon data).largeBase x =
      pw (succ (scalarAt (packedGrid grid).denominator x)) (pw (scalarAt (packedGrid grid).scale x) (num 3)) := by
    simp only [originalHinge,primeRemainderHinge,primeHinge,packedGrid,scalarAt,pw,PTm.subst_succ,PTm.subst_num,subst_ap2]
  rw [read,packed_denominator_at,packed_scale_at]
  rfl

private theorem large_base_at_pair (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (i x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (originalHinge grid horizon data).largeBase (pairT i x) ≐ largeBaseAt grid x := by
  rw [large_base_at]
  ipra_congr (largeBaseAt grid (var 0) : PTm 1) with [snd_pair i x]

private theorem large_base_positive (grid : Grid) (x : PTm n) : Γ ⊢[PRAAx] le one (largeBaseAt grid x) :=
  pw_one_le (Common.one_le_succ _) _

/-- The numeric fold reads each original reweighted hinge column using
one shared denominator and mass multiplier. -/
def foldBody (h : Hinge) : PTm 2 := multiplyBody (radiusBody (pB (hingeMatrix h)))

def foldData (mass D N x : PTm n) : PTm n := pairT mass (radiusData one D (pairT N x))

ipra_subst foldData [subst_radiusData]

/-- Evaluate one of the actual column terms used by the fold. -/
theorem fold_row_at (h : Hinge) (mass D N i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (foldBody h) i (foldData mass D N x) ≐
      qmul mass (radiusPoint (ap2 (sumF (hingeBody h)) N (pairT i x)) D) := by
  let f := pB (hingeMatrix h)
  let y := pairT N x
  have read := (radius_body_at (Γ := Γ) f one D y i).eqTrans
    (radius_congr ((one_mul _).eqTrans (column_sum h i N x)) (.eqRefl D))
  exact (multiply_body_at (radiusBody f) mass i (radiusData one D y)).eqTrans
    (qmul_congr (.eqRefl mass) read)

/-- The original finite prime series, at the input rational base and
with its original factorial scale, times the common geometric mass. -/
def normalizedSeries (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) (x : PTm n) : PTm n :=
  let h := originalHinge grid horizon data
  let f := unweightedRows h (succ data.cutoff)
  let N := scalarAt horizon x
  let u := scalarAt U x
  let v := scalarAt V x
  qmul (radiusPoint (monus v u) v) (qmul (radiusPoint one (pw (largeBaseAt grid x) N))
    (powerSeries f N x (radiusPoint u v)))

/-- Exchange the exact finite grid sum and the original integer prefix
before reading the common rational normalization. -/
theorem original_prime_series_as_fold (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) (x : PTm n)
    (hV : Γ ⊢[PRAAx] le one (scalarAt V x)) :
    let N := scalarAt horizon x
    let K := scalarAt (succ data.cutoff) x
    let u := scalarAt U x
    let v := scalarAt V x
    let g := reweight (originalHinge grid horizon data) horizon U V
    let D := pw (v*largeBaseAt grid x) N
    Γ ⊢[PRAAx] normalizedSeries grid horizon U V data x ≐
      sum (foldBody g) K (foldData (radiusPoint (monus v u) v) D N x) := by
  intro N K u v g D
  let A := largeBaseAt grid x
  let mass := radiusPoint (monus v u) v
  let f := pB (hingeMatrix g)
  let y := pairT N x
  let M := momentNumerator g N K x
  have hA : Γ ⊢[PRAAx] le one A := large_base_positive grid x
  have hD : Γ ⊢[PRAAx] le one D := pw_one_le (positive_product _ _ hV hA) N
  have raw := power_series_hinge (originalHinge grid horizon data) horizon (succ data.cutoff) U V x hV
  have scaled : Γ ⊢[PRAAx] normalizedSeries grid horizon U V data x ≐ qmul mass (radiusPoint M D) :=
    qmul_congr (.eqRefl mass) ((qmul_congr (.eqRefl _) raw).eqTrans
      ((radius_multiply one (pw A N) M (pw v N) (pw_one_le hA N) (pw_one_le hV N)).eqTrans
        (radius_congr (one_mul M) ((mul_comm _ _).eqTrans (pw_mul_bases v A N).eqSymm))))
  have exchange : Γ ⊢[PRAAx] M ≐ ap2 (sumF f) K y := fubini (hingeMatrix g) N K x
  have read := (radius_sum f one D y K hD).eqTrans (radius_congr (one_mul _) (.eqRefl D))
  exact scaled.eqTrans ((qmul_congr (.eqRefl mass) ((radius_congr exchange (.eqRefl D)).eqTrans read.eqSymm)).eqTrans
    (sum_multiply (radiusBody f) mass K (radiusData one D y)).eqSymm)

private theorem subst_crossing {m : ℕ} (σ : Fin n → PTm m) (h : Hinge) (x : PTm n) :
    Syn.subst σ (crossing h x) = crossing h (Syn.subst σ x) := by
  simp only [crossing,Search.mu,subst_ap2,subst_scalarAt]

private theorem subst_columnEntry {m : ℕ} (σ : Fin n → PTm m) (positive : Bool) (grid : Grid)
    (horizon U V : PTm 1) (data : SmoothingData) (x : PTm n) :
    Syn.subst σ (columnEntry positive grid horizon U V data x) =
      columnEntry positive grid horizon U V data (Syn.subst σ x) := by
  simp only [columnEntry,subst_qmul,subst_radiusPoint,subst_power,subst_crossing,subst_columnCoefficient,
    subst_columnNumeratorBase,subst_columnDenominatorBase,PTm.subst_succ,PTm.subst_zero]

/-- Read both original entry terms at the same position in the integer
prefix, retaining the actual normalized negative rate. -/
def entryValue (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) (x : PTm n) : PTm n :=
  let h := originalHinge grid horizon data
  let u := scalarAt U (sndT x)
  let v := scalarAt V (sndT x)
  let A := scalarAt h.largeBase x
  let B := scalarAt h.smallBase x
  let C := radiusPoint (monus v u*A) (monus (v*A) (u*B))
  qsub (columnEntry true grid horizon U V data x) (qmul C (columnEntry false grid horizon U V data x))

ipra_subst entryValue [subst_scalarAt,subst_columnEntry,subst_radiusPoint,subst_qmul,subst_qsub]

def entryBody (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) : PTm 2 :=
  entryValue grid horizon U V data (pairT (var 0) (var 1))

private theorem entry_body_at (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) (i x : PTm n) :
    inst2 (entryBody grid horizon U V data) i x = entryValue grid horizon U V data (pairT i x) := by
  simp only [inst2,entryBody,subst_entryValue,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

def terminalCost (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (x : PTm n) : PTm n :=
  columnCoefficient true grid horizon data x+columnCoefficient false grid horizon data x

ipra_subst terminalCost [subst_columnCoefficient]

def terminalCostBody (grid : Grid) (horizon : PTm 1) (data : SmoothingData) : PTm 2 :=
  terminalCost grid horizon data (pairT (var 0) (var 1))

private theorem terminal_cost_body_at (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (i x : PTm n) :
    inst2 (terminalCostBody grid horizon data) i x = terminalCost grid horizon data (pairT i x) := by
  simp only [inst2,terminalCostBody,subst_terminalCost,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

/-- Reuse the dyadic terminal bound on the literal row of the full
prefix fold. All scalar projections are from the same outer input. -/
theorem fold_row_terminal_error (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) (x B r i : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one (scalarAt V x))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U x) (scalarAt V x))
    (gap : Γ ⊢[PRAAx] le (scalarAt V x) (succ B*monus (scalarAt V x) (scalarAt U x)))
    (hN : Γ ⊢[PRAAx] le (B*r) (scalarAt horizon x)) :
    let g := reweight (originalHinge grid horizon data) horizon U V
    let N := scalarAt horizon x
    let u := scalarAt U x
    let v := scalarAt V x
    let D := pw (v*largeBaseAt grid x) N
    let m := radiusPoint (monus v u) v
    Γ ⊢[PRAAx] distanceBounded (inst2 (foldBody g) i (foldData m D N x))
      (inst2 (entryBody grid horizon U V data) i x) (inst2 (terminalCostBody grid horizon data) i x) (unit r) := by
  intro g N u v D m
  let z := pairT i x
  let h := originalHinge grid horizon data
  let N' := scalarAt horizon (sndT z)
  let u' := scalarAt U (sndT z)
  let v' := scalarAt V (sndT z)
  let A' := scalarAt h.largeBase z
  have read (f : PTm 1) : Γ ⊢[PRAAx] scalarAt f (sndT z) ≐ scalarAt f x :=
    Prf.eqCongr f (fun _ => snd_pair i x)
  have Nv : Γ ⊢[PRAAx] N' ≐ N := read horizon
  have uv : Γ ⊢[PRAAx] u' ≐ u := read U
  have vv : Γ ⊢[PRAAx] v' ≐ v := read V
  have Av : Γ ⊢[PRAAx] A' ≐ largeBaseAt grid x := large_base_at_pair grid horizon data i x
  have Dv : Γ ⊢[PRAAx] pw (v'*A') N' ≐ D := congrAp2 powF Nv (congrMul vv Av)
  have mv : Γ ⊢[PRAAx] radiusPoint (monus v' u') v' ≐ m := radius_congr (congrMonus vv uv) vv
  have gap' : Γ ⊢[PRAAx] le v' (succ B*monus v' u') :=
    le_congr vv.eqSymm (congrMul (.eqRefl _) (congrMonus vv.eqSymm uv.eqSymm)) gap
  have row := original_prime_clipped_terminal_error grid horizon U V data z B r hB
    (le_congr (.eqRefl _) vv.eqSymm hV) (lt_congr uv.eqSymm vv.eqSymm huv) gap'
    (le_congr (.eqRefl _) Nv.eqSymm hN)
  have value := qmul_congr mv (radius_congr (congrAp2 (sumF (hingeBody g)) Nv (.eqRefl z)) Dv)
  rw [entry_body_at,terminal_cost_body_at]
  exact distance_congr (value.eqTrans (fold_row_at g m D N i x).eqSymm) (.eqRefl _) (.eqRefl _) (.eqRefl _) row

/-- Drop both terminal powers on the complete original integer prefix.
The coefficient budget is computable from that same finite prefix. -/
theorem original_prime_series_terminal_error (grid : Grid) (horizon U V : PTm 1)
    (data : SmoothingData) (x B r : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one (scalarAt V x))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U x) (scalarAt V x))
    (gap : Γ ⊢[PRAAx] le (scalarAt V x) (succ B*monus (scalarAt V x) (scalarAt U x)))
    (hN : Γ ⊢[PRAAx] le (B*r) (scalarAt horizon x)) :
    let K := scalarAt (succ data.cutoff) x
    let A := ap2 (sumF (terminalCostBody grid horizon data)) K x
    Γ ⊢[PRAAx] distanceBounded (normalizedSeries grid horizon U V data x)
      (sum (entryBody grid horizon U V data) K x) (K*A) (unit r) := by
  intro K A
  let N := scalarAt horizon x
  let u := scalarAt U x
  let v := scalarAt V x
  let g := reweight (originalHinge grid horizon data) horizon U V
  let D := pw (v*largeBaseAt grid x) N
  let m := radiusPoint (monus v u) v
  let y := foldData m D N x
  let f := foldBody g
  let e := entryBody grid horizon U V data
  let c := terminalCostBody grid horizon data
  let H := unit r
  have caps := source_bound_from_sum (Γ := Γ) c K x
  have rows : Γ ⊢[PRAAx] termsDistance f e K y x A H := by
    unfold termsDistance
    ipra_enter [hi] using [y,m,D,N,u,v,H,subst_scalarAt,subst_foldData,subst_radiusPoint,subst_largeBaseAt,
      GaussianCoefficientNameBounds.subst_unit,pw,subst_ap2,PTm.subst_monus]
    let i : PTm (n+1) := var 0
    let z := Syn.shift x
    let K' := Syn.shift K
    let B' := Syn.shift B
    let r' := Syn.shift r
    let A' := Syn.shift A
    let Δ := lt i K' :: Γ.map Fm.shift
    have hB' : Δ ⊢[PRAAx] le one B' := (Order.shift_one_le hB).wk
    have hV' : Δ ⊢[PRAAx] le one (scalarAt V z) := by
      simpa only [Δ,i,K',z,Syn.shift,subst_scalarAt] using (Order.shift_one_le hV).wk (ψ := lt i K')
    have huv' : Δ ⊢[PRAAx] lt (scalarAt U z) (scalarAt V z) := by
      simpa only [Δ,i,K',z,Syn.shift,subst_scalarAt] using (Order.shift_lt huv).wk (ψ := lt i K')
    have gap' : Δ ⊢[PRAAx] le (scalarAt V z) (succ B'*monus (scalarAt V z) (scalarAt U z)) := by
      simpa only [Δ,i,K',z,B',Syn.shift,subst_scalarAt,PTm.subst_mul,PTm.subst_succ,PTm.subst_monus] using
        (Order.shift_le gap).wk (ψ := lt i K')
    have hN' : Δ ⊢[PRAAx] le (B'*r') (scalarAt horizon z) := by
      simpa only [Δ,i,K',z,B',r',Syn.shift,subst_scalarAt,PTm.subst_mul] using
        (Order.shift_le hN).wk (ψ := lt i K')
    have cap' : Δ ⊢[PRAAx] sourceBound c K' z A' := by
      simpa only [Δ,i,K',z,A,A',c,Syn.shift,Fm.shift,subst_sourceBound] using caps.shift.wk (ψ := lt i K')
    have index : Δ ⊢[PRAAx] lt i K' := hi
    have allow : Δ ⊢[PRAAx] le (inst2 c i z) A' := by
      ipra_elim cap' at i with [index] using [sourceBound]
    exact distance_radius_mono_same (unit_positive r') allow
      (fold_row_terminal_error grid horizon U V data z B' r' i hB' hV' huv' gap' hN')
  exact distance_congr (original_prime_series_as_fold grid horizon U V data x hV).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (sum_distance f e K y x A H (unit_positive r) rows)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalFold
