import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderGeometricHinge
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricPowerSeries
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator

/-! The clipped prime hinge can use an arbitrary rational geometric
weight without changing its underlying arithmetic column or entry row. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalHinge

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderGeometricHinge
  (Hinge arithmeticCoefficient crossing hingeBody hingeMatrix momentNumerator moment_transform
    negativeTransform positiveTransform primeHinge primeRemainderHinge)
open PrimeRemainderHarmonicBound (SmoothingData)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedGammaGeometricPowerSeries (geometricNumerator geometricNumeratorBody geometricNumeratorData
  geometric_numerator_row powerSeries power_series_at_ratio subst_geometricNumeratorData)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianRationalHorner (ofGaussian_canonical)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qsub_congr)
open GaussianReciprocalHorner (qadd_commutative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (t : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt t x) = scalarAt t (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem scalar_congr (t : PTm 1) {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] scalarAt t x ≐ scalarAt t y :=
  Prf.eqCongr t (fun _ => h)

/-- The two rational weight terms read the original input x, not
the packed integer j. The existing hinge clipping remains literal. -/
def reweight (h : Hinge) (N U V : PTm 1) : Hinge :=
  let i := var 0
  let x := sndT (var 1)
  { h with weight := h.weight*(pw (scalarAt U x) i*pw (scalarAt V x) (monus (scalarAt N x) i)) }

theorem original_crossing (h : Hinge) (N U V : PTm 1) (x : PTm n) :
    crossing (reweight h N U V) x = crossing h x := rfl

/-- The original natural cut-off hinge row at the chosen integer horizon. -/
def unweightedRows (h : Hinge) (K : PTm 1) : PTm 2 :=
  inst2 (oB (hingeMatrix h)) (var 0) (pairT (scalarAt K (var 1)) (var 1))

private theorem unweighted_row_at (h : Hinge) (K : PTm 1) (i x : PTm n) :
    inst2 (unweightedRows h K) i x = inst2 (oB (hingeMatrix h)) i (pairT (scalarAt K x) x) := by
  change Syn.subst ![i,x] (unweightedRows h K) = _
  simp only [unweightedRows,subst_inst2,subst_pairT,subst_scalarAt,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem matrix_at (h : Hinge) (i j x : PTm n) :
    inst3 (hingeMatrix h) i j x = inst2 (hingeBody h) i (pairT j x) := by
  simp only [hingeMatrix,inst3,subst_inst2,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

private theorem reweighted_entry (h : Hinge) (N U V : PTm 1) (i j x : PTm n) :
    let W := pw (scalarAt U x) i*pw (scalarAt V x) (monus (scalarAt N x) i)
    Γ ⊢[PRAAx] inst3 (hingeMatrix (reweight h N U V)) i j x ≐ W*inst3 (hingeMatrix h) i j x := by
  intro W
  rw [matrix_at,matrix_at]
  let p := pairT j x
  let f : PTm 2 := pw (scalarAt h.largeBase (var 1)) (monus (scalarAt h.horizon (var 1)) (var 0))
  let g : PTm 2 := monus (pw (scalarAt h.largeBase (var 1)) (var 0))
    (scalarAt h.primePower (var 1)*pw (scalarAt h.smallBase (var 1)) (var 0))
  change Γ ⊢[PRAAx] inst2 ((reweight h N U V).weight*f*g) i p ≐ W*inst2 (h.weight*f*g) i p
  simp only [reweight,inst2,PTm.subst_mul,PTm.subst_monus,pw,subst_ap2,subst_scalarAt,
    subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let V' := pw (scalarAt U (sndT p)) i*pw (scalarAt V (sndT p)) (monus (scalarAt N (sndT p)) i)
  have same : Γ ⊢[PRAAx] V' ≐ W := by
    have atParam : Γ ⊢[PRAAx] sndT p ≐ x := snd_pair j x
    exact congrMul (congrAp2 powF (.eqRefl i) (scalar_congr U atParam))
      (congrAp2 powF (congrMonus (scalar_congr N atParam) (.eqRefl i)) (scalar_congr V atParam))
  exact (by ipra_ring : Γ ⊢[PRAAx]
      (inst2 h.weight i p*V')*inst2 f i p*inst2 g i p ≐
        V'*(inst2 h.weight i p*inst2 f i p*inst2 g i p)).eqTrans (congrMul same (.eqRefl _))

private theorem weighted_row_sum (h : Hinge) (N K U V : PTm 1) (i x : PTm n) :
    let W := pw (scalarAt U x) i*pw (scalarAt V x) (monus (scalarAt N x) i)
    Γ ⊢[PRAAx] inst2 (oB (hingeMatrix (reweight h N U V))) i (pairT (scalarAt K x) x) ≐
      W*inst2 (unweightedRows h K) i x := by
  intro W
  let F := hingeMatrix h
  let G := hingeMatrix (reweight h N U V)
  let D := scalarAt K x
  let y := pairT i x
  have scaled : Γ ⊢[PRAAx] ap2 (sumF (rowB G)) D y ≐ W*ap2 (sumF (rowB F)) D y := by
    refine sum_scale_bounded (rowB G) (rowB F) D W y y (.allI (.impI ?_))
    let j : PTm (n+1) := var 0
    let z := Syn.shift x
    let k := Syn.shift i
    let p := pairT k z
    let Δ := lt j (Syn.shift D) :: Γ.map Fm.shift
    have read (body : PTm 3) : Δ ⊢[PRAAx] inst2 (rowB body) j p ≐ inst3 body k j z := by
      rw [inst2_rowB]
      exact congrInst3 body (fst_pair _ _) (.eqRefl _) (snd_pair _ _)
    have atEntry := (read G).eqTrans ((reweighted_entry (Γ := Δ) h N U V k j z).eqTrans
      (congrMul (.eqRefl _) (read F).eqSymm))
    simpa only [W,F,G,Δ,j,k,z,p,y,Syn.shift,subst_pairT,PTm.subst_mul,PTm.subst_monus,pw,subst_ap2,
      subst_scalarAt] using atEntry
  rw [unweighted_row_at]
  exact (oB_at G i D x).eqTrans (scaled.eqTrans (congrMul (.eqRefl _) (oB_at F i D x).eqSymm))

/-- The reweighted integer hinge is precisely the cleared power series
of the same clipped rows. Neither the size of the integer prefix nor
the first occupied row is retimed by the new rational weight. -/
theorem power_series_hinge (h : Hinge) (N K U V : PTm 1) (x : PTm n)
    (hV : Γ ⊢[PRAAx] le one (scalarAt V x)) :
    let T := scalarAt N x
    let D := scalarAt K x
    let g := reweight h N U V
    Γ ⊢[PRAAx] powerSeries (unweightedRows h K) T x (radiusPoint (scalarAt U x) (scalarAt V x)) ≐
      radiusPoint (momentNumerator g T D x) (pw (scalarAt V x) T) := by
  intro T D g
  let f := unweightedRows h K
  let u := scalarAt U x
  let v := scalarAt V x
  let q := geometricNumeratorData T x u v
  let G := oB (hingeMatrix g)
  have clear : Γ ⊢[PRAAx] geometricNumerator f T x u v ≐ momentNumerator g T D x := by
    refine sum_congr_bounded (geometricNumeratorBody f) G q (pairT D x) T (.allI (.impI ?_))
    let i : PTm (n+1) := var 0
    let z := Syn.shift x
    let Δ := lt i (Syn.shift T) :: Γ.map Fm.shift
    have target := weighted_row_sum (Γ := Δ) h N K U V i z
    have source := geometric_numerator_row (Γ := Δ) f i (scalarAt N z) z (scalarAt U z) (scalarAt V z)
    have layout : Δ ⊢[PRAAx]
        inst2 f i z*pw (scalarAt U z) i*pw (scalarAt V z) (monus (scalarAt N z) i) ≐
          (pw (scalarAt U z) i*pw (scalarAt V z) (monus (scalarAt N z) i))*inst2 f i z := by ipra_ring
    simpa only [T,D,g,u,v,q,G,f,z,i,Δ,Syn.shift,subst_scalarAt,subst_geometricNumeratorData,subst_pairT]
      using source.eqTrans (layout.eqTrans target.eqSymm)
  exact (power_series_at_ratio f T x u v hV).eqTrans (radius_congr clear (.eqRefl _))

/-- Exchange the two finite sums at any rational node. The positive
and negative suffixes begin at the original clipped entry rows. -/
theorem power_series_hinge_suffix (h : Hinge) (N K U V : PTm 1) (x : PTm n)
    (hV : Γ ⊢[PRAAx] le one (scalarAt V x))
    (rows :
      let g := reweight h N U V
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (scalarAt K x)) ⟶
        le (scalarAt g.smallBase (pairT (var 0) (Syn.shift x)))
          (scalarAt g.largeBase (pairT (var 0) (Syn.shift x))) ⋏
        scalarAt g.horizon (pairT (var 0) (Syn.shift x)) ≐ Syn.shift (scalarAt N x))) :
    let T := scalarAt N x
    let D := scalarAt K x
    let g := reweight h N U V
    let Q := pw (scalarAt V x) T
    Γ ⊢[PRAAx] powerSeries (unweightedRows h K) T x (radiusPoint (scalarAt U x) (scalarAt V x)) ≐
      qsub (radiusPoint (ap2 (sumF (positiveTransform g)) D x) Q)
        (radiusPoint (ap2 (sumF (negativeTransform g)) D x) Q) := by
  intro T D g Q
  let A := momentNumerator g T D x
  let B := ap2 (sumF (negativeTransform g)) D x
  let C := ap2 (sumF (positiveTransform g)) D x
  have hQ : Γ ⊢[PRAAx] le one Q := pw_one_le hV T
  have split : Γ ⊢[PRAAx] A+B ≐ C := moment_transform g T D x rows
  have cancel : Γ ⊢[PRAAx] qsub (radiusPoint C Q) (radiusPoint B Q) ≐ radiusPoint A Q :=
    (qsub_congr (radius_congr split.eqSymm (.eqRefl Q)) (.eqRefl _)).eqTrans
      ((qsub_congr (radius_add_same A B Q hQ).eqSymm (.eqRefl _)).eqTrans
        ((qsub_congr (qadd_commutative (radiusPoint A Q) (radiusPoint B Q)) (.eqRefl _)).eqTrans
          (qadd_sub_cancel _ _ (ofGaussian_canonical _ _ hQ))))
  exact (power_series_hinge h N K U V x hV).eqTrans cancel.eqSymm

/-- The literal smoothed prime coefficient, before introducing the
geometric numerator at a particular rational node. -/
def originalHinge (grid : Grid) (horizon : PTm 1) (data : SmoothingData) : Hinge :=
  { primeRemainderHinge grid horizon data with
    weight := inst2 (arithmeticCoefficient data) (fstT (var 1)) (sndT (var 1)) }

/-- The actual smoothed prime row series at an arbitrary rational base
is the exact positive suffix minus the exact negative suffix. The grid
and the arithmetic scan come from the original smoothed prime program. -/
theorem original_prime_series_suffix (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) (x : PTm n)
    (hV : Γ ⊢[PRAAx] le one (scalarAt V x)) :
    let K := succ data.cutoff
    let T := scalarAt horizon x
    let D := scalarAt K x
    let h := originalHinge grid horizon data
    let g := reweight h horizon U V
    let Q := pw (scalarAt V x) T
    Γ ⊢[PRAAx] powerSeries (unweightedRows h K) T x (radiusPoint (scalarAt U x) (scalarAt V x)) ≐
      qsub (radiusPoint (ap2 (sumF (positiveTransform g)) D x) Q)
        (radiusPoint (ap2 (sumF (negativeTransform g)) D x) Q) := by
  intro K T D h g Q
  refine power_series_hinge_suffix h horizon K U V x hV (.allI (.impI ?_))
  let z := Syn.shift x
  let i : PTm (n+1) := var 0
  let w := pairT i z
  let Δ := lt i (Syn.shift D) :: Γ.map Fm.shift
  have gap : Δ ⊢[PRAAx] le (scalarAt g.smallBase w) (scalarAt g.largeBase w) := by
    simp only [g,reweight,h,originalHinge,primeRemainderHinge,primeHinge,scalarAt,subst_ap2,PTm.subst_succ]
    exact pw_le_pw _ (le_succ_self _)
  have horizonAt : scalarAt g.horizon w = scalarAt horizon (sndT w) := by
    change Syn.subst (fun _ => w) (Syn.subst (fun _ => sndT (var 0 : PTm 1)) horizon) =
      Syn.subst (fun _ => sndT w) horizon
    simp only [Syn.subst_subst,subst_sndT,Syn.subst_var]
  have size : Δ ⊢[PRAAx] scalarAt g.horizon w ≐ Syn.shift T := by
    rw [horizonAt, show Syn.shift T = scalarAt horizon z from subst_scalarAt _ _ _]
    exact scalar_congr horizon (snd_pair i z)
  exact .andI gap size

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalHinge
