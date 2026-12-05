import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalFold
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderObservedEntryFold
import IPRADerivations.Core.BinderTactics

/-! Remove the inactive arithmetic tail from the exact original
rationally reweighted prime series. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalFoldSupport

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_represents)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr)
open GaussianRationalHorner (canonical_unique ofGaussian_canonical positive_product qmul qzero subst_qzero zero_represents)
open GaussianRationalMatrixFiniteSums (sum_split sum_zero_of_terms zeroTerms)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right qzero_canonical)
open GaussianReciprocalHorner (qadd_zero_right)
open PrimeRemainderGeometricHinge (crossing hingeBody lastCutoff negativeBody packed_horizon_at positiveBody sum_hinge_split)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderObservedEntryFold (Observation sampled_mask_iff)
open PrimeRemainderRationalColumnSuffix (small_base_le)
open PrimeRemainderRationalFold (foldBody foldData fold_row_at normalizedSeries original_prime_series_as_fold subst_foldData)
open PrimeRemainderRationalHinge (originalHinge reweight)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt (σ : Fin n → PTm m) (s : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt s x) = scalarAt s (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem subst_crossing (σ : Fin n → PTm m) (h : PrimeRemainderGeometricHinge.Hinge) (x : PTm n) :
    Syn.subst σ (crossing h x) = crossing h (Syn.subst σ x) := by
  simp only [crossing,LeanProofs.IPRA.Search.mu,subst_ap2,subst_scalarAt]

private def noEntry (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (x i : PTm n) : Fm PTm n :=
  le (scalarAt horizon x) (crossing (originalHinge grid horizon data) (pairT i x))

ipra_subst noEntry [subst_scalarAt,subst_crossing]

def inactiveAfter (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (x X : PTm n) : Fm PTm n :=
  .all (lt (Syn.shift X) (var 0) ⟶ noEntry grid horizon data (Syn.shift x) (var 0))

ipra_subst inactiveAfter [Syn.subst_shift,Syn.shift_subst]

/-- The actual last included geometric cutoff is precisely the support
limit needed for the original rational row, since the reweighting preserves clipping. -/
theorem inactive_after_original_cutoff (o : Observation) (data : SmoothingData) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt o.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt o.length x)) :
    Γ ⊢[PRAAx] inactiveAfter o.grid o.length data x (scalarAt (lastCutoff o.grid (pred o.length)) x) := by
  ipra_enter [hi] using [inactiveAfter]
  let i : PTm (n+1) := var 0
  let X := Syn.shift x
  let y := pairT i X
  let K := scalarAt (lastCutoff o.grid (pred o.length)) X
  let h := originalHinge o.grid o.length data
  let N := scalarAt h.horizon y
  let j := crossing h y
  let Δ := lt K i :: Γ.map Fm.shift
  have hS' : Δ ⊢[PRAAx] le one (scalarAt o.grid.denominator X) := by
    simpa only [Δ,i,K,X,Syn.shift,subst_scalarAt] using (Order.shift_one_le hS).wk
  have hN' : Δ ⊢[PRAAx] le one (scalarAt o.length X) := by
    simpa only [Δ,i,K,X,Syn.shift,subst_scalarAt] using (Order.shift_one_le hN).wk
  have hi' : Δ ⊢[PRAAx] lt K i := by
    simpa only [Δ,i,K,X,Syn.shift,subst_scalarAt] using hi
  have iff := sampled_mask_iff o i X hS' hN'
  have absent : Δ ⊢[PRAAx] le N j :=
    (lt_or_le j N).orE (lt_irrefl i _ (lt_of_le_of_lt (iff.wk.iffMp Prf.hyp0) hi'.wk)) Prf.hyp0
  have horizonRead : Δ ⊢[PRAAx] N ≐ scalarAt o.length X := by
    change Δ ⊢[PRAAx] scalarAt (PrimeRemainderGeometricHinge.packedPrimeHinge o.grid o.length).horizon y ≐ _
    rw [packed_horizon_at]
    exact Prf.eqCongr o.length (fun _ => snd_pair i X)
  have blocked : Δ ⊢[PRAAx] noEntry o.grid o.length data X i := le_congr horizonRead (.eqRefl j) absent
  simpa only [Δ,i,K,X,Syn.shift,subst_scalarAt] using blocked

/-- An unoccupied real row of the original rational fold vanishes
exactly, with its original arithmetic coefficient and denominator. -/
theorem missed_fold_row_zero (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) (x i : PTm n)
    (hV : Γ ⊢[PRAAx] le one (scalarAt V x)) (absent : Γ ⊢[PRAAx] noEntry grid horizon data x i) :
    let g := reweight (originalHinge grid horizon data) horizon U V
    let N := scalarAt horizon x
    let u := scalarAt U x
    let v := scalarAt V x
    let D := pw (v*PrimeRemainderRationalFold.largeBaseAt grid x) N
    let mass := radiusPoint (monus v u) v
    Γ ⊢[PRAAx] inst2 (foldBody g) i (foldData mass D N x) ≐ qzero := by
  intro g N u v D mass
  let h := originalHinge grid horizon data
  let y := pairT i x
  let j := crossing g y
  let H := scalarAt g.horizon y
  let t := pairT j y
  have hsub : Γ ⊢[PRAAx] H ≐ N := by
    change Γ ⊢[PRAAx] scalarAt (PrimeRemainderGeometricHinge.packedPrimeHinge grid horizon).horizon y ≐ _
    rw [packed_horizon_at]
    exact Prf.eqCongr horizon (fun _ => snd_pair i x)
  have hm : Γ ⊢[PRAAx] le H j := le_congr hsub.eqSymm (.eqRefl j) absent
  have hlen : Γ ⊢[PRAAx] monus H j ≐ zero := hm
  have split := sum_hinge_split (Γ := Γ) g y (small_base_le grid horizon data y)
  have plus (f : PTm 2) : Γ ⊢[PRAAx] ap2 (sumF (offB f)) (monus H j) t ≐ zero :=
    (congrAp2 (sumF (offB f)) hlen (.eqRefl t)).eqTrans (sum_zero _ _)
  have rowH : Γ ⊢[PRAAx] ap2 (sumF (hingeBody g)) H y ≐ zero :=
    ((add_zero _).eqSymm.eqTrans (congrAdd (.eqRefl _) (plus (negativeBody g)).eqSymm)).eqTrans
      (split.eqTrans (plus (positiveBody g)))
  have normalized : Γ ⊢[PRAAx] ap2 (sumF (hingeBody g)) N y ≐ zero :=
    (congrAp2 (sumF (hingeBody g)) hsub.eqSymm (.eqRefl y)).eqTrans rowH
  have hA : Γ ⊢[PRAAx] le one (PrimeRemainderRationalFold.largeBaseAt grid x) :=
    pw_one_le (Common.one_le_succ (scalarAt grid.denominator x)) _
  have hD : Γ ⊢[PRAAx] le one D := pw_one_le (positive_product _ _ hV hA) N
  have radiusZero : Γ ⊢[PRAAx] radiusPoint zero D ≐ qzero :=
    canonical_unique _ _ _ D (ofGaussian_canonical _ _ hD) qzero_canonical hD
      (radius_represents zero D hD) (zero_represents D)
  have read := fold_row_at (Γ := Γ) g mass D N i x
  exact read.eqTrans ((qmul_congr (.eqRefl mass) (radius_congr normalized (.eqRefl D))).eqTrans
    ((qmul_congr (.eqRefl mass) radiusZero).eqTrans (qmul_zero_right _)))

private def zeroAfter (f : PTm 2) (X y : PTm n) : Fm PTm n :=
  .all (lt (Syn.shift X) (var 0) ⟶ inst2 f (var 0) (Syn.shift y) ≐ qzero)

ipra_subst zeroAfter [Syn.subst_shift,Syn.shift_subst]

private theorem sum_trim (f : PTm 2) (N X y : PTm n) (hX : Γ ⊢[PRAAx] le X N)
    (hz : Γ ⊢[PRAAx] zeroAfter f X y) : Γ ⊢[PRAAx] sum f (succ N) y ≐ sum f (succ X) y := by
  let L := monus N X
  have shape : Γ ⊢[PRAAx] succ N ≐ succ X+L := (congrSucc (eq_add_of_le hX)).eqTrans (succ_add X L).eqSymm
  have zeros : Γ ⊢[PRAAx] zeroTerms (offB f) L (pairT (succ X) y) := by
    ipra_enter [hi] with [hz] using [zeroTerms]
    let i : PTm (n+1) := var 0
    let X' := Syn.shift X
    let z := Syn.shift y
    let t := succ X'+i
    let Δ := lt i (Syn.shift L) :: Γ.map Fm.shift
    have h : Δ ⊢[PRAAx] lt X' t := lt_of_lt_of_le (Order.lt_succ_of_le (le_refl X')) (le_add_right _ _)
    have opened := hz.allE t
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_inst2,subst_qzero,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift] at opened
    have imp : Δ ⊢[PRAAx] lt X' t ⟶ inst2 f t z ≐ qzero := by
      simpa only [Δ,i,X',z,Syn.shift] using opened
    have zero := imp.impE h
    have row := inst2_offB_pair (Γ := Δ) f i (succ X') z
    simpa only [Δ,i,X',z,t,Syn.shift,PTm.subst_succ,subst_pairT] using row.eqTrans zero
  exact (sum_index_congr f shape (.eqRefl y)).eqTrans
    ((GaussianRationalMatrixFiniteSums.sum_split f (succ X) L y).eqTrans
      ((qadd_congr (.eqRefl _) (sum_zero_of_terms _ _ _ zeros)).eqTrans
        (qadd_zero_right _ (sum_canonical f (succ X) y))))

/-- Remove the inactive tail of the actual normalized prime fold
without changing its cutoff or harmonic factorials. -/
theorem original_series_active_prefix (o : Observation) (U V : PTm 1) (data : SmoothingData) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt o.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt o.length x))
    (hV : Γ ⊢[PRAAx] le one (scalarAt V x))
    (hX : Γ ⊢[PRAAx] le (scalarAt (lastCutoff o.grid (pred o.length)) x) (scalarAt data.cutoff x)) :
    let grid := o.grid
    let horizon := o.length
    let X := scalarAt (lastCutoff grid (pred horizon)) x
    let g := reweight (originalHinge grid horizon data) horizon U V
    let N := scalarAt horizon x
    let u := scalarAt U x
    let v := scalarAt V x
    let D := pw (v*PrimeRemainderRationalFold.largeBaseAt grid x) N
    let mass := radiusPoint (monus v u) v
    Γ ⊢[PRAAx] normalizedSeries grid horizon U V data x ≐ sum (foldBody g) (succ X) (foldData mass D N x) := by
  intro grid horizon X g N u v D mass
  let y := foldData mass D N x
  have absent := inactive_after_original_cutoff o data x hS hN
  have tail : Γ ⊢[PRAAx] zeroAfter (foldBody g) X y := by
    ipra_enter [hi] with [absent,hV] using [zeroAfter,subst_scalarAt]
    let i : PTm (n+1) := var 0
    let Y := Syn.shift x
    let X' := scalarAt (lastCutoff grid (pred horizon)) Y
    let Δ := lt (Syn.shift X) i :: Γ.map Fm.shift
    have index : Δ ⊢[PRAAx] lt X' i := by
      simpa only [Δ,i,X',X,Y,Syn.shift,subst_scalarAt] using hi
    have opened := absent.allE i
    simp only [Fm.subst_imp,subst_lt,subst_noEntry,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at opened
    have imp : Δ ⊢[PRAAx] lt X' i ⟶ noEntry grid horizon data Y i := by
      simpa only [Δ,i,X',X,Y,grid,horizon,Syn.shift,subst_scalarAt] using opened
    have miss := imp.impE index
    simpa only [Δ,i,y,mass,D,u,v,N,Y,Syn.shift,subst_foldData,subst_scalarAt,PTm.subst_mul,PTm.subst_monus,
      subst_ap2,GaussianDominantPairAlgebra.subst_radiusPoint,PrimeRemainderRationalFold.subst_largeBaseAt]
      using missed_fold_row_zero grid horizon U V data Y i hV miss
  exact (original_prime_series_as_fold grid horizon U V data x hV).eqTrans
    (sum_trim (foldBody g) (scalarAt data.cutoff x) X y hX tail)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalFoldSupport
