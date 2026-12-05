import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalHinge
import IPRADerivations.Core.BinderTactics

/-! Original unsigned coefficient columns before the geometric weight
and the index power are applied. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeSource

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (Data common hData hFamily kBody lBody momentScale negativeMoment positiveMoment)
open PrimeRemainderGeometricHinge
  (hingeBody hingeMatrix lastCutoff momentNumerator packedGrid packedPrimeHinge packed_denominator_at
    packed_horizon_at packed_order_at primeHinge primeRemainderHinge)
open PrimeRemainderRationalHinge (originalHinge unweightedRows unweighted_row_at)
open SignedGammaGeometricAmplitudeBound (sourceBound)
open SignedGammaGeometricWeights (geometricGrid weight)
open SignedGammaMomentBudget (componentMoment)
open SignedGammaSignedSampleJet (source_bound_from_sum)
open SignedGammaWindow (kernelWeight)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def integerCount (data : Data) : PTm 1 := succ (lastCutoff data.grid data.horizon)

/-- The original clipped prime row with its arithmetic coefficient
and integer cutoff, before adding the outer geometric weight. -/
def primeBody (data : Data) : PTm 2 :=
  unweightedRows (originalHinge data.grid data.horizon (hData data)) (integerCount data)

private def totient (data : Data) (x : PTm n) : PTm n := phi (scalarAt data.arithmetic.modulus x)

/-- The positive original row includes the totient-cleared prime
coefficient and the credit from the signed stored center. -/
def sourcePos (data : Data) : PTm 2 :=
  let x := var 1
  totient data x*primeBody data+common data x*totient data x*scalarAt data.centerNeg x

/-- The original negative row includes the linear logarithmic charge
and the other part of the stored center, on their shared denominator. -/
def sourceNeg (data : Data) : PTm 2 :=
  let x := var 1
  common data x*(scalarAt data.logSlope x*var 0+totient data x*scalarAt data.centerPos x)

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt f x) = scalarAt f (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem subst_common {m : ℕ} (σ : Fin n → PTm m) (data : Data) (x : PTm n) :
    Syn.subst σ (common data x) = common data (Syn.subst σ x) := by
  let a := (primeHinge data.grid data.horizon zero).largeBase
  let K := lastCutoff data.grid data.horizon
  change Syn.subst σ (fact (scalarAt K x)*pw (scalarAt a x) (scalarAt data.horizon x)) =
    fact (scalarAt K (Syn.subst σ x))*pw (scalarAt a (Syn.subst σ x)) (scalarAt data.horizon (Syn.subst σ x))
  simp [fact,pw,subst_ap2,subst_scalarAt]

private theorem subst_totient {m : ℕ} (σ : Fin n → PTm m) (data : Data) (x : PTm n) :
    Syn.subst σ (totient data x) = totient data (Syn.subst σ x) := by
  simp [totient,phi,subst_scalarAt]

theorem source_pos_at (data : Data) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (sourcePos data) i x ≐ totient data x*inst2 (primeBody data) i x+
      common data x*totient data x*scalarAt data.centerNeg x := by
  simp only [inst2,sourcePos,PTm.subst_add,PTm.subst_mul,subst_totient,subst_common,subst_scalarAt,
    Syn.subst_var,Matrix.cons_val_one]
  exact .eqRefl _

theorem source_neg_at (data : Data) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (sourceNeg data) i x ≐ common data x*(scalarAt data.logSlope x*i+
      totient data x*scalarAt data.centerPos x) := by
  simp only [inst2,sourceNeg,PTm.subst_add,PTm.subst_mul,subst_totient,subst_common,subst_scalarAt,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

private theorem k_body_at (data : Data) (i x : PTm n) :
    inst2 (kBody data) i x = pw i (scalarAt data.grid.order x)*
      weight i (scalarAt data.grid.denominator x) (scalarAt data.horizon x) := by
  simp only [kBody,geometricGrid,weight,inst2,PTm.subst_mul,PTm.subst_monus,PTm.subst_num,PTm.subst_succ,
    pw,subst_ap2,subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem matrix_at (h : PrimeRemainderGeometricHinge.Hinge) (i j x : PTm n) :
    inst3 (hingeMatrix h) i j x = inst2 (hingeBody h) i (pairT j x) := by
  simp only [hingeMatrix,inst3,subst_inst2,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

private theorem weighted_entry (data : Data) (i j x : PTm n) :
    let h := hFamily data
    let H := originalHinge data.grid data.horizon (hData data)
    Γ ⊢[PRAAx] inst3 (hingeMatrix h) i j x ≐ inst2 (kBody data) i x*inst3 (hingeMatrix H) i j x := by
  intro h H
  rw [matrix_at,matrix_at]
  let y := pairT j x
  let Y := packedGrid data.grid
  let G := packedPrimeHinge data.grid data.horizon
  have read : inst2 h.weight i y = inst2 H.weight i y*
      (weight i (scalarAt Y.denominator y) (scalarAt G.horizon y)*pw i (scalarAt Y.order y)) := by
    simp only [h,hFamily,H,originalHinge,primeRemainderHinge,primeHinge,Y,G,packedGrid,packedPrimeHinge,
      geometricGrid,weight,inst2,PTm.subst_mul,PTm.subst_monus,PTm.subst_num,PTm.subst_succ,pw,subst_ap2,
      subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [packed_denominator_at,packed_horizon_at,packed_order_at] at read
  have align : Γ ⊢[PRAAx] inst2 h.weight i y ≐ inst2 (kBody data) i x*inst2 H.weight i y := by
    rw [read]
    have move : Γ ⊢[PRAAx] pw i (scalarAt data.grid.order (sndT y))*
        weight i (scalarAt data.grid.denominator (sndT y)) (scalarAt data.horizon (sndT y)) ≐ inst2 (kBody data) i x := by
      rw [← k_body_at data i (sndT y)]
      exact congrInst2 (kBody data) (.eqRefl i) (snd_pair j x)
    exact (by ipra_ring : Γ ⊢[PRAAx]
      inst2 H.weight i y*(weight i (scalarAt data.grid.denominator (sndT y)) (scalarAt data.horizon (sndT y))*
        pw i (scalarAt data.grid.order (sndT y))) ≐
      (pw i (scalarAt data.grid.order (sndT y))*weight i (scalarAt data.grid.denominator (sndT y))
        (scalarAt data.horizon (sndT y)))*inst2 H.weight i y).eqTrans
      (congrMul move (.eqRefl _))
  let f : PTm 2 := pw (scalarAt H.largeBase (var 1)) (monus (scalarAt H.horizon (var 1)) (var 0))
  let g : PTm 2 := monus (pw (scalarAt H.largeBase (var 1)) (var 0))
    (scalarAt H.primePower (var 1)*pw (scalarAt H.smallBase (var 1)) (var 0))
  change Γ ⊢[PRAAx] inst2 (h.weight*f*g) i y ≐ inst2 (kBody data) i x*inst2 (H.weight*f*g) i y
  simp only [inst2,PTm.subst_mul] at align ⊢
  exact (congrMul (congrMul align (.eqRefl _)) (.eqRefl _)).eqTrans (by ipra_ring)

/-- Reinsert exactly the original row weight after summing over the
same original integer cutoff. -/
theorem weighted_prime_row (data : Data) (i x : PTm n) :
    let f := unweightedRows (hFamily data) (integerCount data)
    Γ ⊢[PRAAx] inst2 f i x ≐ inst2 (kBody data) i x*inst2 (primeBody data) i x := by
  intro f
  let h := hFamily data
  let H := originalHinge data.grid data.horizon (hData data)
  let K := scalarAt (integerCount data) x
  let a := hingeMatrix h
  let b := hingeMatrix H
  let y := pairT i x
  let c := inst2 (kBody data) i x
  rw [show f = unweightedRows h (integerCount data) from rfl,primeBody,unweighted_row_at,unweighted_row_at]
  have scaled : Γ ⊢[PRAAx] ap2 (sumF (rowB a)) K y ≐ c*ap2 (sumF (rowB b)) K y := by
    apply sum_scale_bounded
    ipra_enter [index] using [c,y,subst_inst2,subst_pairT]
    let j : PTm (n+1) := var 0
    let z := Syn.shift x
    let k := Syn.shift i
    let Δ := lt j (Syn.shift K) :: Γ.map Fm.shift
    have read (body : PTm 3) : Δ ⊢[PRAAx] inst2 (rowB body) j (pairT k z) ≐ inst3 body k j z := by
      rw [inst2_rowB]
      exact congrInst3 body (fst_pair _ _) (.eqRefl _) (snd_pair _ _)
    exact (read a).eqTrans ((weighted_entry data k j z).eqTrans (congrMul (.eqRefl _) (read b).eqSymm))
  exact (oB_at a i K x).eqTrans (scaled.eqTrans (congrMul (.eqRefl c) (oB_at b i K x).eqSymm))

private theorem subst_momentScale {m : ℕ} (σ : Fin n → PTm m) (data : Data) (x : PTm n) :
    Syn.subst σ (momentScale data x) = momentScale data (Syn.subst σ x) := by
  simp [momentScale,pw,subst_ap2,subst_scalarAt]

private theorem component_as_scaled (data : Data) (f : PTm 2) (x : PTm n) :
    let N := scalarAt data.horizon x
    Γ ⊢[PRAAx] componentMoment (geometricGrid data.grid data.horizon) f N x ≐
      momentScale data x*ap2 (sumF (f*kBody data)) N x := by
  intro N
  let g := geometricGrid data.grid data.horizon
  let y : PTm 2 := var 1
  let W := pw (scalarAt g.scale y) (scalarAt g.order y)*
    kernelWeight (var 0) (scalarAt g.denominator y) (scalarAt g.order y) g.weight
  change Γ ⊢[PRAAx] ap2 (sumF (f*W)) N x ≐ _
  apply sum_scale_bounded
  ipra_enter [index] using [subst_momentScale]
  simp only [W,y,g,geometricGrid,kernelWeight,kBody,inst2,momentScale,PTm.subst_mul,pw,subst_ap2,
    subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_ring

private theorem weighted_prime_sum (data : Data) (x : PTm n) :
    let h := hFamily data
    let K := scalarAt (integerCount data) x
    let N := scalarAt data.horizon x
    Γ ⊢[PRAAx] ap2 (sumF (unweightedRows h (integerCount data))) N x ≐ momentNumerator h N K x := by
  intro h K N
  unfold momentNumerator
  apply sum_congr_bounded
  ipra_enter [index] using [K,subst_pairT,subst_scalarAt]
  rw [unweighted_row_at]
  exact .eqRefl _

private theorem sum_eq_scaled_pair (f g h : PTm 2) (A B N x : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 f (var 0) (Syn.shift x) ≐
        Syn.shift A*inst2 g (var 0) (Syn.shift x)+Syn.shift B*inst2 h (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ A*ap2 (sumF g) N x+B*ap2 (sumF h) N x := by
  have upper := sum_scaled_le_weighted_pair f g h one A B x x x N (by
    ipra_enter [index] using [PTm.subst_succ,PTm.subst_zero]
    exact le_congr (one_mul _).eqSymm (rows.allOpen.wk.impE index) (le_refl _))
  have lower := sum_weighted_pair_le g h f f A B one zero x x x x N (by
    ipra_enter [index] using [PTm.subst_succ,PTm.subst_zero]
    exact le_congr (rows.allOpen.wk.impE index)
      (((congrAdd (one_mul _) (zero_mul _)).eqTrans (add_zero _)).eqSymm) (le_refl _))
  exact le_antisymm (le_congr (one_mul _) (.eqRefl _) upper) (le_congr (.eqRefl _) (by ipra_ring) lower)

/-- The two unsigned sources have the actual original positive and
negative moments at every numerical order. -/
theorem original_source_moments (data : Data) (x : PTm n) :
    let N := scalarAt data.horizon x
    let g := geometricGrid data.grid data.horizon
    Γ ⊢[PRAAx] (componentMoment g (sourcePos data) N x ≐ positiveMoment data x) ⋏
      (componentMoment g (sourceNeg data) N x ≐ negativeMoment data x) := by
  intro N g
  let v := unweightedRows (hFamily data) (integerCount data)
  let w := kBody data
  let l := lBody data
  let A := totient data x
  let B := common data x
  let P := scalarAt data.centerPos x
  let M := scalarAt data.centerNeg x
  let L := scalarAt data.logSlope x
  have pos : Γ ⊢[PRAAx] ap2 (sumF (sourcePos data*w)) N x ≐
      A*ap2 (sumF v) N x+(B*A*M)*ap2 (sumF w) N x := by
    apply sum_eq_scaled_pair
    ipra_enter [index] using [A,B,M,subst_totient,subst_common,subst_scalarAt,PTm.subst_mul]
    let i : PTm (n+1) := var 0
    let z := Syn.shift x
    let t := totient data z
    let c := common data z*totient data z*scalarAt data.centerNeg z
    let p := inst2 (primeBody data) i z
    let k := inst2 w i z
    have align := weighted_prime_row (Γ := lt i (Syn.shift N) :: Γ.map Fm.shift) data i z
    simp only [inst2,PTm.subst_mul]
    exact (congrMul (source_pos_at data i z) (.eqRefl k)).eqTrans
      ((by ipra_ring : (lt i (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] (t*p+c)*k ≐ t*(k*p)+c*k).eqTrans
        (congrAdd (congrMul (.eqRefl t) align.eqSymm) (.eqRefl _)))
  have neg : Γ ⊢[PRAAx] ap2 (sumF (sourceNeg data*w)) N x ≐
      (B*L)*ap2 (sumF l) N x+(B*A*P)*ap2 (sumF w) N x := by
    apply sum_eq_scaled_pair
    ipra_enter [index] using [B,L,A,P,l,lBody,subst_common,subst_totient,subst_scalarAt,PTm.subst_mul]
    let i : PTm (n+1) := var 0
    let z := Syn.shift x
    let k := inst2 w i z
    simp only [inst2,PTm.subst_mul,Syn.subst_var,Matrix.cons_val_zero]
    change (lt i (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] inst2 (sourceNeg data) i z*k ≐
      (common data z*scalarAt data.logSlope z)*(i*k)+(common data z*totient data z*scalarAt data.centerPos z)*k
    exact (congrMul (source_neg_at data i z) (.eqRefl k)).eqTrans (by ipra_ring)
  have first := (component_as_scaled data (sourcePos data) x).eqTrans
    (congrMul (.eqRefl _) (pos.eqTrans
      (congrAdd (congrMul (.eqRefl A) (weighted_prime_sum data x)) (.eqRefl _))))
  have factor : Γ ⊢[PRAAx] (B*L)*ap2 (sumF l) N x+(B*A*P)*ap2 (sumF w) N x ≐
      B*(L*ap2 (sumF l) N x+A*P*ap2 (sumF w) N x) := by ipra_ring
  have last := (component_as_scaled data (sourceNeg data) x).eqTrans (congrMul (.eqRefl _) (neg.eqTrans factor))
  exact .andI first last

/-- Both original source bounds are computed by their own finite sums
at the same selected geometric horizon. -/
theorem original_source_bounds (data : Data) (x : PTm n) :
    let N := scalarAt data.horizon x
    let p := sourcePos data
    let q := sourceNeg data
    Γ ⊢[PRAAx] sourceBound p N x (ap2 (sumF p) N x) ⋏ sourceBound q N x (ap2 (sumF q) N x) :=
  .andI (source_bound_from_sum _ _ _) (source_bound_from_sum _ _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeSource
