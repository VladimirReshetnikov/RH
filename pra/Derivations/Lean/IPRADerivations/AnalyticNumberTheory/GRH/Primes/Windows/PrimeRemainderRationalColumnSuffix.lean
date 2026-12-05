import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalHinge
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalSuffixFactors
import IPRADerivations.Core.BinderTactics

/-! Exact boundary values of the original clipped prime columns at a
variable rational base, with the original arithmetic weights and crossing. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalColumnSuffix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCommonDenominatorSum
  (radiusBody radiusData radius_body_at radius_sum subst_radiusData)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply radius_power subst_radiusPoint)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianRationalFiniteGeometric (body body_at geometricSum)
open GaussianRationalFiniteSum (multiplyBody multiply_body_at sum_multiply termsEqual)
open GaussianRationalHorner (ofGaussian_canonical positive_product qmul subst_qmul)
open GaussianRationalMetric (qsub qsub_canonical)
open GaussianRationalPowerAlgebra (power_add qmul_commutative)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qmul_congr qsub_congr)
open GaussianReciprocalHorner (qadd_commutative qmul_associative qmul_one_right)
open PrimeRemainderGeometricHinge
  (arithmeticCoefficient crossing crossing_le hingeBody negativeBody positiveBody sum_hinge_split)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderRationalHinge (originalHinge reweight)
open PrimeRemainderRationalSuffixFactors (normalized_suffix positive_suffix_on_common_mass suffix_on_common_mass)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem normalized_power_row (C U V k N : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] radiusPoint (C*pw U k*pw V (monus N k)) (pw V N) ≐
      qmul (radiusPoint C one) (power (radiusPoint U V) k) := by
  let A := pw V k
  let B := pw V (monus N k)
  have shape : Γ ⊢[PRAAx] pw V N ≐ A*B :=
    (congrAp2 powF (eq_add_of_le hk) (.eqRefl V)).eqTrans (pw_add _ _ _)
  have read : Γ ⊢[PRAAx] qmul (radiusPoint C one) (power (radiusPoint U V) k) ≐
      radiusPoint (C*pw U k) A :=
    (qmul_congr (.eqRefl _) (radius_power U V k hV)).eqTrans
      ((radius_multiply C one (pw U k) A (le_refl one) (pw_one_le hV k)).eqTrans
        (radius_congr (.eqRefl _) (one_mul A)))
  exact (radius_congr (.eqRefl _) shape).eqTrans
    ((radius_rescale (C*pw U k) A B (pw_one_le hV k) (pw_one_le hV (monus N k))).eqTrans read.eqSymm)

/-- Sum a column of normalized powers beginning at its retained entry
index. The finite suffix is exact even when the entry equals its horizon. -/
theorem suffix_against_geometric (f : PTm 2) (x C U V j N : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j N)
    (source : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (monus N j)) ⟶
      (inst2 f (var 0) (Syn.shift x) ≐
        Syn.shift C*pw (Syn.shift U) (Syn.shift j+var 0)*
          pw (Syn.shift V) (monus (Syn.shift N) (Syn.shift j+var 0))))) :
    let L := monus N j
    let r := radiusPoint U V
    Γ ⊢[PRAAx] radiusPoint (ap2 (sumF f) L x) (pw V N) ≐
      qmul (radiusPoint C one) (qmul (power r j) (geometricSum r L)) := by
  intro L r
  let D := pw V N
  let c := radiusPoint C one
  let a := qmul c (power r j)
  have rows : Γ ⊢[PRAAx] termsEqual (radiusBody f) (multiplyBody body) L (radiusData one D x) (pairT a r) := by
    unfold termsEqual
    ipra_enter [hi] using
      [D,r,c,a,subst_radiusData,subst_radiusPoint,subst_pairT,subst_power,subst_qmul,pw,subst_ap2]
    let i : PTm (n+1) := var 0
    let x' := Syn.shift x
    let C' := Syn.shift C
    let U' := Syn.shift U
    let V' := Syn.shift V
    let j' := Syn.shift j
    let N' := Syn.shift N
    let k := j'+i
    let r' := radiusPoint U' V'
    let c' := radiusPoint C' one
    let a' := qmul c' (power r' j')
    let Δ := lt i (Syn.shift L) :: Γ.map Fm.shift
    have hV' : Δ ⊢[PRAAx] le one V' := (Order.shift_one_le hV).wk
    have hj' : Δ ⊢[PRAAx] le j' N' := (Order.shift_le hj).wk
    have hi' : Δ ⊢[PRAAx] lt i (monus N' j') := by
      simpa only [Δ,i,L,N',j',Syn.shift,PTm.subst_monus] using hi
    have hk := le_congr (.eqRefl _) (eq_add_of_le hj').eqSymm (add_le_add_left j' (le_of_lt hi'))
    have read := source.allOpen.wk.impE hi
    have p := (radius_body_at f one (pw V' N') x' i).eqTrans
      (radius_congr ((one_mul _).eqTrans read) (.eqRefl _))
    have q := (normalized_power_row C' U' V' k N' hV' hk).eqTrans
      ((qmul_congr (.eqRefl c') (power_add r' j' i)).eqTrans (qmul_associative c' (power r' j') (power r' i)).eqSymm)
    have back : Δ ⊢[PRAAx] inst2 (multiplyBody body) i (pairT a' r') ≐ qmul a' (power r' i) := by
      simpa only [body_at] using multiply_body_at body a' i r'
    exact p.eqTrans (q.eqTrans back.eqSymm)
  have left := (radius_sum f one D x L (pw_one_le hV N)).eqTrans
    (radius_congr (one_mul _) (.eqRefl D))
  exact left.eqSymm.eqTrans ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ rows).eqTrans
    ((sum_multiply body a L r).eqTrans (qmul_associative c (power r j) (geometricSum r L))))

private theorem original_horizon_at (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (x : PTm n) :
    scalarAt (originalHinge grid horizon data).horizon x = scalarAt horizon (sndT x) := by
  change Syn.subst (fun _ => x) (Syn.subst (fun _ => sndT (var 0 : PTm 1)) horizon) = _
  simp only [scalarAt,Syn.subst_subst,subst_sndT,Syn.subst_var]

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (b : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt b x) = scalarAt b (Syn.subst σ x) := by
  simp only [scalarAt, Syn.subst_subst]

/-- The coefficient of the positive column is the original prime
weight. The negative column also has the original prime-power factor. -/
def columnCoefficient (positive : Bool) (grid : Grid) (horizon : PTm 1)
    (data : SmoothingData) (x : PTm n) : PTm n :=
  let h := originalHinge grid horizon data
  let C := inst2 (arithmeticCoefficient data) (fstT x) (sndT x)
  if positive then C else C*scalarAt h.primePower x

theorem subst_columnCoefficient {m : ℕ} (σ : Fin n → PTm m) (positive : Bool) (grid : Grid)
    (horizon : PTm 1) (data : SmoothingData) (x : PTm n) :
    Syn.subst σ (columnCoefficient positive grid horizon data x) =
      columnCoefficient positive grid horizon data (Syn.subst σ x) := by
  cases positive <;> simp [columnCoefficient, subst_scalarAt, subst_inst2, PTm.subst_mul]

/-- In the positive column the growth cancels from the rate. In the
negative column the original small-base growth is retained. -/
def columnNumeratorBase (positive : Bool) (grid : Grid) (horizon U : PTm 1)
    (data : SmoothingData) (x : PTm n) : PTm n :=
  let h := originalHinge grid horizon data
  scalarAt U (sndT x)*scalarAt (if positive then h.largeBase else h.smallBase) x

ipra_subst columnNumeratorBase [subst_scalarAt]

def columnDenominatorBase (grid : Grid) (horizon V : PTm 1)
    (data : SmoothingData) (x : PTm n) : PTm n :=
  scalarAt V (sndT x)*scalarAt (originalHinge grid horizon data).largeBase x

ipra_subst columnDenominatorBase [subst_scalarAt]

def reweightedColumn (positive : Bool) (grid : Grid) (horizon U V : PTm 1)
    (data : SmoothingData) : PTm 2 :=
  let h := reweight (originalHinge grid horizon data) horizon U V
  if positive then positiveBody h else negativeBody h

private theorem reweighted_column_at (positive : Bool) (grid : Grid) (horizon U V : PTm 1)
    (data : SmoothingData) (k x : PTm n) :
    let N := scalarAt horizon (sndT x)
    let C := columnCoefficient positive grid horizon data x
    let P := columnNumeratorBase positive grid horizon U data x
    let D := columnDenominatorBase grid horizon V data x
    Γ ⊢[PRAAx] inst2 (reweightedColumn positive grid horizon U V data) k x ≐
      C*pw P k*pw D (monus N k) := by
  intro N C P D
  let h := originalHinge grid horizon data
  let g := reweight h horizon U V
  let a := scalarAt V (sndT x)
  let b := scalarAt U (sndT x)
  let A := scalarAt h.largeBase x
  let B := scalarAt h.smallBase x
  let M := inst2 (arithmeticCoefficient data) (fstT x) (sndT x)
  let t := scalarAt h.primePower x
  let L := monus N k
  have readH : scalarAt g.horizon x = N := original_horizon_at grid horizon data x
  have coeff : inst2 h.weight k x = M := by
    change Syn.subst ![k,x] (Syn.subst ![fstT (var 1),sndT (var 1)] (arithmeticCoefficient data)) = _
    rw [Syn.subst_subst]
    congr 1
    funext i
    fin_cases i <;> simp
  have weight : inst2 g.weight k x = M*(pw b k*pw a L) := by
    simp only [g,reweight,inst2,PTm.subst_mul,pw,subst_ap2,PTm.subst_monus,
      subst_scalarAt,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,a,b,L,N]
    rw [show Syn.subst ![k,x] h.weight = M from coeff]
  have shared := pw_mul_bases (Γ := Γ) a A L
  cases positive
  · change Γ ⊢[PRAAx] inst2 (g.weight*pw (scalarAt g.largeBase (var 1)) (monus (scalarAt g.horizon (var 1)) (var 0))*
      (scalarAt g.primePower (var 1)*pw (scalarAt g.smallBase (var 1)) (var 0))) k x ≐ _
    simp only [inst2,PTm.subst_mul,subst_ap2,PTm.subst_monus,subst_scalarAt,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [show Syn.subst ![k,x] g.weight = _ from weight,readH]
    change Γ ⊢[PRAAx] M*(pw b k*pw a L)*pw A L*(t*pw B k) ≐ (M*t)*pw (b*B) k*pw (a*A) L
    exact (by ipra_ring : Γ ⊢[PRAAx] M*(pw b k*pw a L)*pw A L*(t*pw B k) ≐
      (M*t)*(pw b k*pw B k)*(pw a L*pw A L)).eqTrans
      (congrMul (congrMul (.eqRefl _) (pw_mul_bases b B k).eqSymm) shared.eqSymm)
  · change Γ ⊢[PRAAx] inst2 (g.weight*pw (scalarAt g.largeBase (var 1)) (monus (scalarAt g.horizon (var 1)) (var 0))*
      pw (scalarAt g.largeBase (var 1)) (var 0)) k x ≐ _
    simp only [inst2,PTm.subst_mul,subst_ap2,PTm.subst_monus,subst_scalarAt,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [show Syn.subst ![k,x] g.weight = _ from weight,readH]
    change Γ ⊢[PRAAx] M*(pw b k*pw a L)*pw A L*pw A k ≐ M*pw (b*A) k*pw (a*A) L
    exact (by ipra_ring : Γ ⊢[PRAAx] M*(pw b k*pw a L)*pw A L*pw A k ≐
      M*(pw b k*pw A k)*(pw a L*pw A L)).eqTrans
      (congrMul (congrMul (.eqRefl _) (pw_mul_bases b A k).eqSymm) shared.eqSymm)

theorem large_base_positive (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (x : PTm n) :
    Γ ⊢[PRAAx] le one (scalarAt (originalHinge grid horizon data).largeBase x) := by
  simp only [originalHinge,PrimeRemainderGeometricHinge.primeRemainderHinge,PrimeRemainderGeometricHinge.primeHinge,
    scalarAt,PTm.subst_succ,PTm.subst_num,subst_ap2]
  exact pw_one_le (Common.one_le_succ _) _

theorem small_base_le (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (x : PTm n) :
    let h := originalHinge grid horizon data
    Γ ⊢[PRAAx] le (scalarAt h.smallBase x) (scalarAt h.largeBase x) := by
  simp only [originalHinge,PrimeRemainderGeometricHinge.primeRemainderHinge,PrimeRemainderGeometricHinge.primeHinge,
    scalarAt,PTm.subst_succ,PTm.subst_num,subst_ap2]
  exact pw_le_pw _ (le_succ_self _)

/-- The normalized original prime column is its geometric boundary
difference multiplied by the inverse rate gap. The same clipped entry
index works for every rational base below one. -/
theorem original_prime_column_suffix (positive : Bool) (grid : Grid) (horizon U V : PTm 1)
    (data : SmoothingData) (x : PTm n)
    (hV : Γ ⊢[PRAAx] le one (scalarAt V (sndT x)))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U (sndT x)) (scalarAt V (sndT x))) :
    let h := originalHinge grid horizon data
    let j := crossing h x
    let N := scalarAt horizon (sndT x)
    let C := radiusPoint (columnCoefficient positive grid horizon data x) one
    let P := columnNumeratorBase positive grid horizon U data x
    let D := columnDenominatorBase grid horizon V data x
    let r := radiusPoint P D
    let f := offB (reweightedColumn positive grid horizon U V data)
    Γ ⊢[PRAAx] radiusPoint (ap2 (sumF f) (monus N j) (pairT j x)) (pw D N) ≐
      qmul (radiusPoint D (monus D P)) (GaussianRationalMetric.qsub (qmul C (power r j)) (qmul C (power r N))) := by
  intro h j N C P D r f
  let M := columnCoefficient positive grid horizon data x
  let L := monus N j
  have hj : Γ ⊢[PRAAx] le j N := by
    change Γ ⊢[PRAAx] le (crossing h x) (scalarAt horizon (sndT x))
    rw [← original_horizon_at grid horizon data x]
    exact crossing_le h x
  have large := large_base_positive (Γ := Γ) grid horizon data x
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hV large
  have compare : Γ ⊢[PRAAx] le (scalarAt (if positive then h.largeBase else h.smallBase) x)
      (scalarAt h.largeBase x) := by
    cases positive
    · exact small_base_le grid horizon data x
    · exact le_refl _
  have hp : Γ ⊢[PRAAx] lt P D := lt_of_le_of_lt
    (mul_le_mul_left (scalarAt U (sndT x)) compare) (Order.mul_lt_mul_right large huv)
  have source : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      (inst2 f (var 0) (Syn.shift (pairT j x)) ≐ Syn.shift M*pw (Syn.shift P) (Syn.shift j+var 0)*
        pw (Syn.shift D) (monus (Syn.shift N) (Syn.shift j+var 0)))) := by
    ipra_enter [hi] using [N,M,P,D,subst_pairT,subst_sndT,subst_scalarAt,subst_columnCoefficient,
      subst_columnNumeratorBase,subst_columnDenominatorBase]
    exact (inst2_offB_pair (reweightedColumn positive grid horizon U V data) (var 0) (Syn.shift j) (Syn.shift x)).eqTrans
      (reweighted_column_at positive grid horizon U V data (Syn.shift j+var 0) (Syn.shift x))
  exact (suffix_against_geometric f (pairT j x) M P D j N hD hj source).eqTrans
    (normalized_suffix M P D j N hD hp hj)

/-- Entry minus terminal value on the side-specific rate and the
same original clipped index. -/
def columnBoundary (positive : Bool) (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) (x : PTm n) : PTm n :=
  let h := originalHinge grid horizon data
  let j := crossing h x
  let N := scalarAt horizon (sndT x)
  let C := radiusPoint (columnCoefficient positive grid horizon data x) one
  let r := radiusPoint (columnNumeratorBase positive grid horizon U data x)
    (columnDenominatorBase grid horizon V data x)
  qsub (qmul C (power r j)) (qmul C (power r N))

/-- The actual weighted suffix divided by the original common column
denominator. -/
def columnValue (positive : Bool) (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData) (x : PTm n) : PTm n :=
  let h := originalHinge grid horizon data
  let j := crossing h x
  let N := scalarAt horizon (sndT x)
  let f := offB (reweightedColumn positive grid horizon U V data)
  radiusPoint (ap2 (sumF f) (monus N j) (pairT j x)) (pw (columnDenominatorBase grid horizon V data x) N)

/-- Under the common mass, the exact original positive and negative
suffixes reduce respectively to their raw and rate-weighted boundaries. -/
theorem original_prime_column_on_common_mass (positive : Bool) (grid : Grid) (horizon U V : PTm 1)
    (data : SmoothingData) (x : PTm n)
    (hV : Γ ⊢[PRAAx] le one (scalarAt V (sndT x)))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U (sndT x)) (scalarAt V (sndT x))) :
    let h := originalHinge grid horizon data
    let u := scalarAt U (sndT x)
    let v := scalarAt V (sndT x)
    let A := scalarAt h.largeBase x
    let B := scalarAt h.smallBase x
    let boundary := columnBoundary positive grid horizon U V data x
    Γ ⊢[PRAAx] qmul (radiusPoint (monus v u) v) (columnValue positive grid horizon U V data x) ≐
      if positive then boundary else qmul (radiusPoint (monus v u*A) (monus (v*A) (u*B))) boundary := by
  intro h u v A B boundary
  let mass := radiusPoint (monus v u) v
  let P := columnNumeratorBase positive grid horizon U data x
  let D := columnDenominatorBase grid horizon V data x
  let inv := radiusPoint D (monus D P)
  have large := large_base_positive (Γ := Γ) grid horizon data x
  have read : Γ ⊢[PRAAx] columnValue positive grid horizon U V data x ≐ qmul inv boundary :=
    original_prime_column_suffix positive grid horizon U V data x hV huv
  have merge : Γ ⊢[PRAAx] qmul mass (columnValue positive grid horizon U V data x) ≐ qmul (qmul mass inv) boundary :=
    (qmul_congr (.eqRefl mass) read).eqTrans (qmul_associative mass inv boundary).eqSymm
  cases positive
  · exact merge.eqTrans (qmul_congr (suffix_on_common_mass u v B A hV large huv
      (small_base_le grid horizon data x)) (.eqRefl boundary))
  · exact merge.eqTrans ((qmul_congr (positive_suffix_on_common_mass u v A hV large huv) (.eqRefl boundary)).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_one_right boundary (qsub_canonical _ _))))

/-- The original clipped prime contribution under the common mass is
the positive boundary minus the normalized negative-rate boundary. -/
theorem original_prime_clipped_on_common_mass (grid : Grid) (horizon U V : PTm 1)
    (data : SmoothingData) (x : PTm n)
    (hV : Γ ⊢[PRAAx] le one (scalarAt V (sndT x)))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U (sndT x)) (scalarAt V (sndT x))) :
    let h := originalHinge grid horizon data
    let g := reweight h horizon U V
    let u := scalarAt U (sndT x)
    let v := scalarAt V (sndT x)
    let A := scalarAt h.largeBase x
    let B := scalarAt h.smallBase x
    let N := scalarAt horizon (sndT x)
    let D := pw (v*A) N
    Γ ⊢[PRAAx] qmul (radiusPoint (monus v u) v) (radiusPoint (ap2 (sumF (hingeBody g)) N x) D) ≐
      qsub (columnBoundary true grid horizon U V data x)
        (qmul (radiusPoint (monus v u*A) (monus (v*A) (u*B))) (columnBoundary false grid horizon U V data x)) := by
  intro h g u v A B N D
  let j := crossing g x
  let L := monus N j
  let pos := ap2 (sumF (offB (positiveBody g))) L (pairT j x)
  let neg := ap2 (sumF (offB (negativeBody g))) L (pairT j x)
  let num := ap2 (sumF (hingeBody g)) N x
  let m := radiusPoint (monus v u) v
  have hD : Γ ⊢[PRAAx] le one D := pw_one_le (positive_product _ _ hV (large_base_positive grid horizon data x)) N
  have split : Γ ⊢[PRAAx] num+neg ≐ pos := by
    have e := sum_hinge_split (Γ := Γ) g x (small_base_le grid horizon data x)
    have read : scalarAt g.horizon x = N := original_horizon_at grid horizon data x
    simpa only [read] using e
  have asSum : Γ ⊢[PRAAx] radiusPoint pos D ≐ GaussianRationalHorner.qadd (radiusPoint neg D) (radiusPoint num D) :=
    (radius_congr (split.eqSymm.eqTrans (add_comm num neg)) (.eqRefl D)).eqTrans (radius_add_same neg num D hD).eqSymm
  have asDifference : Γ ⊢[PRAAx] radiusPoint num D ≐
      qsub (columnValue true grid horizon U V data x) (columnValue false grid horizon U V data x) :=
    ((qsub_congr asSum (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ (ofGaussian_canonical _ _ hD))).eqSymm
  exact (qmul_congr (.eqRefl m) asDifference).eqTrans ((multiplication_difference _ _ _).eqSymm.eqTrans
    (qsub_congr (original_prime_column_on_common_mass true grid horizon U V data x hV huv)
      (original_prime_column_on_common_mass false grid horizon U V data x hV huv)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalColumnSuffix
