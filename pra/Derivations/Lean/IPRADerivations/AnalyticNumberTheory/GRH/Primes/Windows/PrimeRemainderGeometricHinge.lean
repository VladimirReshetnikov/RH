import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaWindowSelection
import IPRADerivations.Core.SumSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricWeights
import IPRADerivations.Core.Fubini
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderHarmonicBound
import IPRADerivations.Analysis.RationalArithmetic.Powers.PowerGap
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeight
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PowerCleared

/-! The positive-part prime kernel on a geometric cutoff grid.
A bounded scan finds the first cutoff containing the prime, and the
transformed contribution splits into two exact weighted suffix sums. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderGeometricHinge

open_ipra
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Scalar bodies read the common parameter. The weight also reads the
row index, so it may contain the power factor of a gamma moment. -/
structure Hinge where
  primePower : PTm 1
  smallBase : PTm 1
  largeBase : PTm 1
  horizon : PTm 1
  weight : PTm 2

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (s : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt s x) = scalarAt s (Syn.subst σ x) := by
  simp only [scalarAt, Syn.subst_subst]

private def enterTest (h : Hinge) : PTm 2 :=
  monus (scalarAt h.primePower (var 1)*pw (scalarAt h.smallBase (var 1)) (var 0))
    (pw (scalarAt h.largeBase (var 1)) (var 0))

/-- The first index at which `(largeBase/smallBase)^i ≥ primePower`,
or the horizon when there is no such index below it. -/
def crossing (h : Hinge) (x : PTm n) : PTm n :=
  Search.mu (enterTest h) (scalarAt h.horizon x) x

private theorem enterTest_at (h : Hinge) (i x : PTm n) :
    (inst2 (enterTest h) i x ≐ zero) =
      le (scalarAt h.primePower x*pw (scalarAt h.smallBase x) i) (pw (scalarAt h.largeBase x) i) := by
  simp only [enterTest, inst2, subst_scalarAt, PTm.subst_monus, PTm.subst_mul, subst_ap2,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, le]

private def rowFactor (h : Hinge) : PTm 2 :=
  h.weight*pw (scalarAt h.largeBase (var 1)) (monus (scalarAt h.horizon (var 1)) (var 0))

/-- The nonnegative numerator before taking the positive part. -/
def positiveBody (h : Hinge) : PTm 2 :=
  rowFactor h*pw (scalarAt h.largeBase (var 1)) (var 0)

/-- The numerator of the term subtracted from the positive column. -/
def negativeBody (h : Hinge) : PTm 2 :=
  rowFactor h*(scalarAt h.primePower (var 1)*pw (scalarAt h.smallBase (var 1)) (var 0))

/-- The weighted numerator of the clipped prime kernel. With positive
bases, the unclipped factor is proportional to
`1/primePower - (smallBase/largeBase)^i`. -/
def hingeBody (h : Hinge) : PTm 2 :=
  rowFactor h*monus (pw (scalarAt h.largeBase (var 1)) (var 0))
    (scalarAt h.primePower (var 1)*pw (scalarAt h.smallBase (var 1)) (var 0))

private def evaluatedFactor (h : Hinge) (i x : PTm n) : PTm n :=
  inst2 (rowFactor h) i x

private theorem read_hinge (h : Hinge) (i x : PTm n) :
    inst2 (hingeBody h) i x =
    evaluatedFactor h i x*monus (pw (scalarAt h.largeBase x) i)
      (scalarAt h.primePower x*pw (scalarAt h.smallBase x) i) := by
  simp only [hingeBody, evaluatedFactor, inst2, PTm.subst_mul, PTm.subst_monus, subst_ap2,
    subst_scalarAt, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem read_positive (h : Hinge) (i x : PTm n) :
    inst2 (positiveBody h) i x = evaluatedFactor h i x*pw (scalarAt h.largeBase x) i := by
  simp only [positiveBody, evaluatedFactor, inst2, PTm.subst_mul, subst_ap2,
    subst_scalarAt, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem read_negative (h : Hinge) (i x : PTm n) :
    inst2 (negativeBody h) i x =
      evaluatedFactor h i x*(scalarAt h.primePower x*pw (scalarAt h.smallBase x) i) := by
  simp only [negativeBody, evaluatedFactor, inst2, PTm.subst_mul, subst_ap2,
    subst_scalarAt, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem crossing_le (h : Hinge) (x : PTm n) :
    Γ ⊢[PRAAx] le (crossing h x) (scalarAt h.horizon x) :=
  (Search.search_spec (f := enterTest h) (scalarAt h.horizon x) zero x).andE₁

private theorem shift_crossing (h : Hinge) (x : PTm n) :
    Syn.shift (crossing h x) = crossing h (Syn.shift x) := by
  simp only [crossing, Search.mu, Syn.shift, subst_ap2, subst_scalarAt]

private theorem zero_before_crossing (h : Hinge) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (crossing h x)) : Γ ⊢[PRAAx] inst2 (hingeBody h) i x ≐ zero := by
  let a := scalarAt h.primePower x*pw (scalarAt h.smallBase x) i
  let b := pw (scalarAt h.largeBase x) i
  have absent := Search.search_minimal (f := enterTest h) hi
  rw [enterTest_at] at absent
  have cut : Γ ⊢[PRAAx] le b a := by
    refine .orE (lt_or_le a b) ?_ Prf.hyp0
    exact .botE _ (.impE absent.wk (le_of_lt Prf.hyp0))
  rw [read_hinge]
  exact (congrMul (.eqRefl _) cut).eqTrans (mul_zero _)

/-- Once a prime power enters the prefix, it stays in all later rows. -/
private theorem growth_preserves_entry (p a b i j : PTm n)
    (base : Γ ⊢[PRAAx] le a b) (hij : Γ ⊢[PRAAx] le j i)
    (entered : Γ ⊢[PRAAx] le (p*pw a j) (pw b j)) :
    Γ ⊢[PRAAx] le (p*pw a i) (pw b i) := by
  let d := monus i j
  have split : Γ ⊢[PRAAx] i ≐ j+d := eq_add_of_le hij
  have rewritePower (s : PTm n) : Γ ⊢[PRAAx] pw s i ≐ pw s j*pw s d :=
    (congrAp2 powF split (.eqRefl _)).eqTrans (pw_add s j d)
  have step := Common.mul_le_mul entered (pw_le_pw d base)
  exact le_congr ((mul_assoc p _ _).eqTrans (congrMul (.eqRefl _) (rewritePower a).eqSymm))
    (rewritePower b).eqSymm step

private theorem enters_after_crossing (h : Hinge) (i x : PTm n)
    (base : Γ ⊢[PRAAx] le (scalarAt h.smallBase x) (scalarAt h.largeBase x))
    (hleft : Γ ⊢[PRAAx] le (crossing h x) i) (hright : Γ ⊢[PRAAx] lt i (scalarAt h.horizon x)) :
    Γ ⊢[PRAAx] le (scalarAt h.primePower x*pw (scalarAt h.smallBase x) i)
      (pw (scalarAt h.largeBase x) i) := by
  have found := Search.search_spec (Γ := Γ) (f := enterTest h) (scalarAt h.horizon x) i x
  have root := found.andE₂.andE₁.impE (lt_of_le_of_lt hleft hright)
  rw [enterTest_at] at root
  exact growth_preserves_entry _ _ _ _ _ base hleft root

private theorem row_add_after_crossing (h : Hinge) (i x : PTm n)
    (base : Γ ⊢[PRAAx] le (scalarAt h.smallBase x) (scalarAt h.largeBase x))
    (hleft : Γ ⊢[PRAAx] le (crossing h x) i) (hright : Γ ⊢[PRAAx] lt i (scalarAt h.horizon x)) :
    Γ ⊢[PRAAx] inst2 (hingeBody h) i x+inst2 (negativeBody h) i x ≐ inst2 (positiveBody h) i x := by
  rw [read_hinge, read_negative, read_positive]
  have paid := eq_add_of_le (enters_after_crossing h i x base hleft hright)
  exact (mul_add _ _ _).eqSymm.eqTrans (congrMul (.eqRefl _) ((add_comm _ _).eqTrans paid.eqSymm))

private theorem offset_lt_horizon (h : Hinge) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (monus (scalarAt h.horizon x) (crossing h x))) :
    Γ ⊢[PRAAx] lt (crossing h x+i) (scalarAt h.horizon x) := by
  let j := crossing h x
  let N := scalarAt h.horizon x
  have length : Γ ⊢[PRAAx] N ≐ j+monus N j := eq_add_of_le (crossing_le h x)
  have shifted := add_le_add_left j hi
  exact le_congr (add_succ _ _) length.eqSymm shifted

/-- The geometric transform of one clipped prime term is the exact
difference of two weighted suffix sums, beginning at the computed
cutoff. The equality also covers a prime that never enters the scan. -/
theorem sum_hinge_split (h : Hinge) (x : PTm n)
    (base : Γ ⊢[PRAAx] le (scalarAt h.smallBase x) (scalarAt h.largeBase x)) :
    let N := scalarAt h.horizon x
    let j := crossing h x
    let K := monus N j
    let y := pairT j x
    Γ ⊢[PRAAx] ap2 (sumF (hingeBody h)) N x+ap2 (sumF (offB (negativeBody h))) K y ≐
      ap2 (sumF (offB (positiveBody h))) K y := by
  intro N j K y
  let hg := hingeBody h
  let ng := negativeBody h
  let pg := positiveBody h
  have bound : Γ ⊢[PRAAx] le j N := crossing_le h x
  have length : Γ ⊢[PRAAx] N ≐ j+K := eq_add_of_le bound
  have first : Γ ⊢[PRAAx] ap2 (sumF hg) j x ≐ zero := by
    refine sum_zero_of_bounded _ _ _ (.allI (.impI ?_))
    rw [show Syn.shift j = crossing h (Syn.shift x) from shift_crossing h x] at *
    exact zero_before_crossing h (var 0) (Syn.shift x) Prf.hyp0
  have suffix : Γ ⊢[PRAAx] ap2 (sumF hg) N x ≐ ap2 (sumF (offB hg)) K y :=
    (congrAp2 (sumF hg) length (.eqRefl _)).eqTrans
      ((sum_split hg j K x).eqTrans ((congrAdd first (.eqRefl _)).eqTrans (zero_add _)))
  have body : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      (inst2 (addBody (offB hg) (offB ng)) (var 0) (Syn.shift y) ≐
        inst2 (offB pg) (var 0) (Syn.shift y))) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift K) :: Γ.map Fm.shift
    let q := Syn.shift j
    let u : PTm (n+1) := q+var 0
    let z := Syn.shift x
    have sN : Syn.shift N = scalarAt h.horizon z := subst_scalarAt _ _ _
    have sj : q = crossing h z := shift_crossing h x
    have hk : Δ ⊢[PRAAx] lt (var 0) (monus (scalarAt h.horizon z) (crossing h z)) := by
      have eq : Syn.shift K = monus (scalarAt h.horizon z) (crossing h z) := by
        change Syn.subst _ (monus N j) = _
        rw [PTm.subst_monus]
        exact congrArg₂ monus sN sj
      exact eq ▸ (show Δ ⊢[PRAAx] lt (var 0) (Syn.shift K) from Prf.hyp0)
    have endlt : Δ ⊢[PRAAx] lt u (scalarAt h.horizon z) :=
      lt_congr (congrAdd (sj ▸ Prf.eqRefl q) (.eqRefl _)).eqSymm (.eqRefl _)
        (offset_lt_horizon h (var 0) z hk)
    have start : Δ ⊢[PRAAx] le (crossing h z) u :=
      le_congr (sj ▸ Prf.eqRefl q) (.eqRefl _) (le_add_right _ _)
    have base' : Δ ⊢[PRAAx] le (scalarAt h.smallBase z) (scalarAt h.largeBase z) := by
      simpa only [z,Syn.shift,subst_scalarAt] using (Order.shift_le base).wk
    rw [inst2_addBody, show Syn.shift y = pairT q z by simp only [y,q,z,Syn.shift,subst_pairT]]
    exact (congrAdd (inst2_offB_pair hg _ q z) (inst2_offB_pair ng _ q z)).eqTrans
      ((row_add_after_crossing h u z base' start endlt).eqTrans (inst2_offB_pair pg _ q z).eqSymm)
  exact (congrAdd suffix (.eqRefl _)).eqTrans ((sum_add _ _ K y).eqSymm.eqTrans
    (sum_congr_bounded _ _ y y K body))

private theorem read_factor (h : Hinge) (i x : PTm n) :
    evaluatedFactor h i x = inst2 h.weight i x*
      pw (scalarAt h.largeBase x) (monus (scalarAt h.horizon x) i) := by
  change Syn.subst ![i, x] (rowFactor h) = _
  simp only [rowFactor, PTm.subst_mul, subst_ap2, PTm.subst_monus, subst_scalarAt, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, inst2]

private theorem positive_normalized (h : Hinge) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] le i (scalarAt h.horizon x)) :
    Γ ⊢[PRAAx] inst2 (positiveBody h) i x ≐
      pw (scalarAt h.largeBase x) (scalarAt h.horizon x)*inst2 h.weight i x := by
  let b := scalarAt h.largeBase x
  let N := scalarAt h.horizon x
  let d := monus N i
  let w := inst2 h.weight i x
  have split : Γ ⊢[PRAAx] pw b N ≐ pw b i*pw b d :=
    (congrAp2 powF (eq_add_of_le hi) (.eqRefl _)).eqTrans (pw_add b i d)
  rw [read_positive, read_factor]
  change Γ ⊢[PRAAx] w*pw b d*pw b i ≐ pw b N*w
  exact (by ipra_ring : Γ ⊢[PRAAx] w*pw b d*pw b i ≐ (pw b i*pw b d)*w).eqTrans
    (congrMul split.eqSymm (.eqRefl w))

/-- The first suffix sum retains the original kernel and one common
power of the cutoff denominator. This is the exact rational normalization
of the first term in the hinge transform. -/
theorem sum_hinge_normalized (h : Hinge) (x : PTm n)
    (base : Γ ⊢[PRAAx] le (scalarAt h.smallBase x) (scalarAt h.largeBase x)) :
    let N := scalarAt h.horizon x
    let j := crossing h x
    let K := monus N j
    let y := pairT j x
    Γ ⊢[PRAAx] ap2 (sumF (hingeBody h)) N x+ap2 (sumF (offB (negativeBody h))) K y ≐
      pw (scalarAt h.largeBase x) N*ap2 (sumF (offB h.weight)) K y := by
  intro N j K y
  let b := scalarAt h.largeBase x
  let C := pw b N
  have sum := sum_scale_bounded (Γ := Γ) (offB (positiveBody h)) (offB h.weight) K C y y
    (.allI (.impI (by
      let z := Syn.shift x
      let q := crossing h z
      let i : PTm (n+1) := var 0
      let Δ := lt i (Syn.shift K) :: Γ.map Fm.shift
      have scan : Syn.shift j = q := shift_crossing h x
      have sca (s : PTm 1) : Syn.shift (scalarAt s x) = scalarAt s z := subst_scalarAt _ _ _
      have count : Syn.shift K = monus (scalarAt h.horizon z) q := by
        change Syn.subst _ (monus N j) = _
        rw [PTm.subst_monus]
        exact congrArg₂ monus (sca _) scan
      have hi : Δ ⊢[PRAAx] lt i (monus (scalarAt h.horizon z) q) :=
        count ▸ (show Δ ⊢[PRAAx] lt i (Syn.shift K) from Prf.hyp0)
      have gone : Syn.shift y = pairT q z := by
        unfold y
        exact (subst_pairT _ j x).trans (congrArg (fun u => pairT u z) scan)
      have amount : Syn.shift C = pw (scalarAt h.largeBase z) (scalarAt h.horizon z) := by
        simp only [C,b,N,z,Syn.shift,subst_ap2,subst_scalarAt]
      rw [gone,amount]
      exact (inst2_offB_pair (positiveBody h) i q z).eqTrans
        ((positive_normalized h (q+i) z (le_of_lt (offset_lt_horizon h i z hi))).eqTrans
          (congrMul (.eqRefl _) (inst2_offB_pair h.weight i q z).eqSymm)))))
  exact (sum_hinge_split h x base).eqTrans sum

open SignedGammaWindowSelection (Grid)
open SignedGammaGeometricWeights (geometricGrid)

/-- The hinge for the geometric sample with physical cutoff
`((S+1)/S)^(a^3*i)` and the original power factor of the gamma kernel. -/
def primeHinge (grid : Grid) (horizon primePower : PTm 1) : Hinge :=
  let scale := pw grid.scale (num 3)
  { primePower := primePower
    smallBase := pw grid.denominator scale
    largeBase := pw (succ grid.denominator) scale
    horizon := horizon
    weight := (geometricGrid grid horizon).weight*pw (var 0) (scalarAt grid.order (var 1)) }

/-- Read both weighted hinge columns as geometric powers over one common
denominator. The negative column retains the exact prime-power multiplier. -/
theorem geometric_column_summand (grid : Grid) (horizon p : PTm 1) (i x : PTm n) :
    let h := primeHinge grid horizon p
    let N := scalarAt horizon x
    let S := scalarAt grid.denominator x
    let U := scalarAt h.largeBase x
    let V := scalarAt h.smallBase x
    let m := scalarAt grid.order x
    let d := monus N i
    Γ ⊢[PRAAx] (inst2 (positiveBody h) i x ≐ pw i m*(num 9*pw (S*U) i*pw (succ S*U) d)) ⋏
      (inst2 (negativeBody h) i x ≐ pw i m*(num 9*scalarAt p x*pw (S*V) i*pw (succ S*U) d)) := by
  intro h N S U V m d
  let t := scalarAt p x
  have hor : scalarAt h.horizon x = N := rfl
  have wt : inst2 h.weight i x = SignedGammaGeometricWeights.weight i S N*pw i m := by
    simp only [h,primeHinge,geometricGrid,SignedGammaGeometricWeights.weight,inst2,scalarAt,subst_ap2,
      PTm.subst_mul,PTm.subst_monus,PTm.subst_num,ConciseIPRA.PTm.subst_succ,Syn.subst_subst,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,N,S,m]
  have factor : evaluatedFactor h i x = SignedGammaGeometricWeights.weight i S N*pw i m*pw U d := by
    change inst2 (rowFactor h) i x = _
    simp only [rowFactor,inst2,PTm.subst_mul,PTm.subst_monus,subst_ap2,subst_scalarAt,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [show Syn.subst ![i,x] h.weight = _ from wt,hor]
  have hk := pw_mul_bases (Γ := Γ) (succ S) U d
  refine .andI ?_ ?_
  · rw [read_positive,factor]
    exact (by
      unfold SignedGammaGeometricWeights.weight
      dsimp only [d]
      ipra_ring : Γ ⊢[PRAAx]
      (SignedGammaGeometricWeights.weight i S N*pw i m*pw U d)*pw U i ≐
        pw i m*(num 9*(pw S i*pw U i)*(pw (succ S) d*pw U d))).eqTrans
      (congrMul (.eqRefl _) (congrMul
        (congrMul (.eqRefl _) (pw_mul_bases S U i).eqSymm) hk.eqSymm))
  · rw [read_negative,factor]
    change Γ ⊢[PRAAx] (SignedGammaGeometricWeights.weight i S N*pw i m*pw U d)*(t*pw V i) ≐ _
    exact (by
      unfold SignedGammaGeometricWeights.weight
      dsimp only [d]
      ipra_ring : Γ ⊢[PRAAx]
      (SignedGammaGeometricWeights.weight i S N*pw i m*pw U d)*(t*pw V i) ≐
        pw i m*(num 9*t*(pw S i*pw V i)*(pw (succ S) d*pw U d))).eqTrans
      (congrMul (.eqRefl _) (congrMul
        (congrMul (.eqRefl _) (pw_mul_bases S V i).eqSymm) hk.eqSymm))

/-- Every prime power's clipped contribution to the finite geometric
moment is the difference of two suffix sums at its computed entry row. -/
theorem prime_hinge_transform (grid : Grid) (horizon primePower : PTm 1) (x : PTm n) :
    let h := primeHinge grid horizon primePower
    let N := scalarAt horizon x
    let j := crossing h x
    let K := monus N j
    let y := pairT j x
    Γ ⊢[PRAAx] ap2 (sumF (hingeBody h)) N x+ap2 (sumF (offB (negativeBody h))) K y ≐
      pw (scalarAt h.largeBase x) N*ap2 (sumF (offB h.weight)) K y := by
  intro h N j K y
  have base : Γ ⊢[PRAAx] le (scalarAt h.smallBase x) (scalarAt h.largeBase x) := by
    simp only [h,primeHinge,scalarAt,subst_ap2,ConciseIPRA.PTm.subst_succ,PTm.subst_num]
    exact pw_le_pw _ (le_succ_self _)
  exact sum_hinge_normalized h x base

private theorem subst_crossing {m : ℕ} (σ : Fin n → PTm m) (h : Hinge) (x : PTm n) :
    Syn.subst σ (crossing h x) = crossing h (Syn.subst σ x) := by
  simp only [crossing, Search.mu, subst_ap2, subst_scalarAt]

/-- Evaluate the scalar program that stores the first occupied row. -/
theorem crossing_at (h : Hinge) (x : PTm n) :
    scalarAt (crossing h (var 0)) x = crossing h x := by
  rw [scalarAt, subst_crossing]
  rfl

/-- Each integer receives the packed parameter `⟨j,x⟩`. Its coefficient
can be included in the hinge weight before the two sums are exchanged. -/
def hingeMatrix (h : Hinge) : PTm 3 :=
  inst2 (hingeBody h) (var 0) (pairT (var 1) (var 2))

private theorem hingeMatrix_at (h : Hinge) (i j x : PTm n) :
    inst3 (hingeMatrix h) i j x = inst2 (hingeBody h) i (pairT j x) := by
  simp only [hingeMatrix, inst3, subst_inst2, subst_pairT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- Dropping the subtracted term bounds a clipped cell by its
exact weight times the full large-base power. -/
theorem hinge_cell_bound (h : Hinge) (i j x : PTm n)
    (hi : Γ ⊢[PRAAx] le i (scalarAt h.horizon (pairT j x))) :
    Γ ⊢[PRAAx] le (inst3 (hingeMatrix h) i j x)
      (inst2 h.weight i (pairT j x)*pw (scalarAt h.largeBase (pairT j x)) (scalarAt h.horizon (pairT j x))) := by
  rw [hingeMatrix_at,read_hinge,read_factor]
  let y := pairT j x
  let B := scalarAt h.largeBase y
  let N := scalarAt h.horizon y
  let W := inst2 h.weight i y
  have cap : Γ ⊢[PRAAx] le (W*pw B (monus N i)*monus (pw B i)
      (scalarAt h.primePower y*pw (scalarAt h.smallBase y) i))
      (W*pw B (monus N i)*pw B i) :=
    mul_le_mul_left _ (Common.monus_le_self _ _)
  have powerEq : Γ ⊢[PRAAx] pw B (monus N i)*pw B i ≐ pw B N :=
    (pw_add B (monus N i) i).eqSymm.eqTrans
      (congrAp2 powF ((add_comm (monus N i) i).eqTrans (eq_add_of_le hi).eqSymm) (.eqRefl B))
  exact le_congr (.eqRefl _) ((mul_assoc W (pw B (monus N i)) (pw B i)).eqTrans
    (congrMul (.eqRefl W) powerEq)) cap

/-- Sum the weighted clipped contributions first by integer and then
across the moment grid. The input horizon is shared by all rows. -/
def momentNumerator (h : Hinge) (N K x : PTm n) : PTm n :=
  ap2 (sumF (oB (hingeMatrix h))) N (pairT K x)

private def suffixBody (h : Hinge) (f : PTm 2) : PTm 2 :=
  let y := pairT (var 0) (var 1)
  let j := crossing h y
  ap2 (sumF (offB f)) (monus (scalarAt h.horizon y) j) (pairT j y)

/-- The second sum in the normalized hinge transform, assembled across
the whole integer coefficient table. -/
def negativeTransform (h : Hinge) : PTm 2 := suffixBody h (negativeBody h)

/-- The first sum in the normalized hinge transform, with its common
power factor and the original kernel on the selected suffix. -/
def positiveTransform (h : Hinge) : PTm 2 :=
  let y := pairT (var 0) (var 1)
  pw (scalarAt h.largeBase y) (scalarAt h.horizon y)*suffixBody h h.weight

private theorem suffixBody_at (h : Hinge) (f : PTm 2) (j x : PTm n) :
    inst2 (suffixBody h f) j x =
      let y := pairT j x
      let start := crossing h y
      ap2 (sumF (offB f)) (monus (scalarAt h.horizon y) start) (pairT start y) := by
  simp only [suffixBody, inst2, subst_ap2, PTm.subst_monus, subst_scalarAt, subst_crossing,
    subst_pairT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem positiveTransform_at (h : Hinge) (j x : PTm n) :
    inst2 (positiveTransform h) j x =
      pw (scalarAt h.largeBase (pairT j x)) (scalarAt h.horizon (pairT j x))*
        inst2 (suffixBody h h.weight) j x := by
  simp only [positiveTransform,inst2,PTm.subst_mul,subst_ap2,subst_scalarAt,subst_pairT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem column_sum (h : Hinge) (j N x : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (hingeMatrix h)) j (pairT N x) ≐
      ap2 (sumF (hingeBody h)) N (pairT j x) := by
  refine (pB_at _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_)))
  rw [show Syn.shift (pairT j x) = pairT (Syn.shift j) (Syn.shift x) by simp only [Syn.shift,subst_pairT],
    inst2_colB,hingeMatrix_at]
  exact congrInst2 (hingeBody h) (.eqRefl _) (congrPairT (fst_pair _ _) (snd_pair _ _))

/-- Exchange the exact finite sums and apply the normalized hinge
identity at every integer. Both transforms are executable finite sums. -/
theorem moment_transform (h : Hinge) (N K x : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      (le (scalarAt h.smallBase (pairT (var 0) (Syn.shift x)))
        (scalarAt h.largeBase (pairT (var 0) (Syn.shift x))) ⋏
      (scalarAt h.horizon (pairT (var 0) (Syn.shift x)) ≐ Syn.shift N)))) :
    Γ ⊢[PRAAx] momentNumerator h N K x+ap2 (sumF (negativeTransform h)) K x ≐
      ap2 (sumF (positiveTransform h)) K x := by
  let a := pB (hingeMatrix h)
  let b := negativeTransform h
  let c := positiveTransform h
  have summed := sum_congr_bounded (Γ := Γ) (PairedSum.mixB a b) c (pairT (pairT N x) x) x K
    (.allI (.impI (by
      let i : PTm (n+1) := var 0
      let z := Syn.shift x
      let v := pairT i z
      let Δ := lt i (Syn.shift K) :: Γ.map Fm.shift
      have data : Δ ⊢[PRAAx] le (scalarAt h.smallBase v) (scalarAt h.largeBase v) ⋏
          (scalarAt h.horizon v ≐ Syn.shift N) := rows.allOpen.wk.impE Prf.hyp0
      have transform := sum_hinge_normalized h v data.andE₁
      have left := (column_sum (Γ := Δ) h i (Syn.shift N) z).eqTrans
        (congrAp2 (sumF (hingeBody h)) data.andE₂.eqSymm (.eqRefl _))
      have first := PairedSum.mix_at (Γ := Δ) a b i (pairT (Syn.shift N) z) z
      rw [show Syn.shift (pairT (pairT N x) x) = pairT (pairT (Syn.shift N) z) z
        by simp only [z,Syn.shift,subst_pairT]]
      refine first.eqTrans ((congrAdd left ?_).eqTrans (transform.eqTrans ?_))
      · unfold b negativeTransform
        rw [suffixBody_at]
        exact .eqRefl _
      · unfold c
        rw [positiveTransform_at,suffixBody_at]
        exact .eqRefl _)))
  exact (congrAdd (fubini (hingeMatrix h) N K x) (.eqRefl _)).eqTrans
    ((PairedSum.sum_mix a b K (pairT N x) x).eqSymm.eqTrans summed)

open PrimeRemainderHarmonicBound (SmoothingData twistedResidue)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open LeanProofs.IPRA.Analysis.Products (fact)

private def secondParameter (s : PTm 1) : PTm 1 := Syn.subst (fun _ => sndT (var 0)) s

private theorem secondParameter_at (s : PTm 1) (x : PTm n) :
    scalarAt (secondParameter s) x = scalarAt s (sndT x) := by
  simp only [secondParameter,scalarAt,Syn.subst_subst,subst_sndT,Syn.subst_var]

private theorem scalarAt_congr (s : PTm 1) {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] scalarAt s x ≐ scalarAt s y :=
  Prf.eqCongr s (fun _ => h)

/-- The integer index carries the actual harmonic Mangoldt weight, the
residue class filter and the quadratic twist. Use the factorial of the
largest integer in the finite scan to clear the reciprocal denominator. -/
def arithmeticCoefficient (data : SmoothingData) : PTm 2 :=
  let x := var 1
  let j := var 0
  let d := scalarAt data.twist x
  let q := scalarAt data.modulus x
  let M := scalarAt data.mesh x
  let F := fact (scalarAt data.horizon x)
  twistedResidue d q j*Lam wt j (pairT M F)*quo (fact (scalarAt data.cutoff x)) j

/-- The actual prime-remainder hinge family. The matrix parameter for
one prime power is `⟨j,x⟩`. Only its cutoff test and coefficient read
the first component. -/
def primeRemainderHinge (grid : Grid) (horizon : PTm 1) (data : SmoothingData) : Hinge :=
  let shiftGrid := { grid with
    scale := secondParameter grid.scale
    denominator := secondParameter grid.denominator
    order := secondParameter grid.order }
  let h := primeHinge shiftGrid (secondParameter horizon) (fstT (var 0))
  { h with weight := inst2 (arithmeticCoefficient data) (fstT (var 1)) (sndT (var 1))*h.weight }

/-- Lift the scalar grid parameters through a pair carrying the integer
index and the original input. -/
def packedGrid (grid : Grid) : Grid :=
  { grid with
    scale := secondParameter grid.scale
    denominator := secondParameter grid.denominator
    order := secondParameter grid.order }

theorem packed_scale_at (grid : Grid) (x : PTm n) :
    scalarAt (packedGrid grid).scale x = scalarAt grid.scale (sndT x) :=
  secondParameter_at _ _

theorem packed_denominator_at (grid : Grid) (x : PTm n) :
    scalarAt (packedGrid grid).denominator x = scalarAt grid.denominator (sndT x) :=
  secondParameter_at _ _

theorem packed_order_at (grid : Grid) (x : PTm n) :
    scalarAt (packedGrid grid).order x = scalarAt grid.order (sndT x) :=
  secondParameter_at _ _

/-- The geometric hinge for the integer in the first field of the pair,
before multiplication by its arithmetic coefficient. -/
def packedPrimeHinge (grid : Grid) (horizon : PTm 1) : Hinge :=
  primeHinge (packedGrid grid) (secondParameter horizon) (fstT (var 0))

theorem packed_horizon_at (grid : Grid) (horizon : PTm 1) (x : PTm n) :
    scalarAt (packedPrimeHinge grid horizon).horizon x = scalarAt horizon (sndT x) :=
  secondParameter_at _ _

/-- A single unweighted clipped contribution, with the original
integer cutoff and the original common geometric scale. -/
def integerMassBody (grid : Grid) (horizon : PTm 1) : PTm 2 :=
  ap2 (sumF (hingeBody (packedPrimeHinge grid horizon))) (scalarAt horizon (var 1))
    (pairT (var 0) (var 1))

theorem integer_mass_at (grid : Grid) (horizon : PTm 1) (p x : PTm n) :
    inst2 (integerMassBody grid horizon) p x =
      ap2 (sumF (hingeBody (packedPrimeHinge grid horizon))) (scalarAt horizon x) (pairT p x) := by
  simp only [integerMassBody,inst2,subst_ap2,subst_scalarAt,subst_pairT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

/-- The integer-indexed clipped contribution with the actual
nonnegative harmonic arithmetic coefficient. -/
def weightedIntegerMassBody (grid : Grid) (horizon : PTm 1) (data : SmoothingData) : PTm 2 :=
  arithmeticCoefficient data*integerMassBody grid horizon

theorem weighted_integer_mass_at (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (p x : PTm n) :
    inst2 (weightedIntegerMassBody grid horizon data) p x =
      inst2 (arithmeticCoefficient data) p x*inst2 (integerMassBody grid horizon) p x := by
  simp only [weightedIntegerMassBody,inst2,PTm.subst_mul]

private theorem weighted_hinge_at (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (i p x : PTm n) :
    let H := primeRemainderHinge grid horizon data
    let h := packedPrimeHinge grid horizon
    Γ ⊢[PRAAx] inst2 (hingeBody H) i (pairT p x) ≐
      inst2 (arithmeticCoefficient data) p x*inst2 (hingeBody h) i (pairT p x) := by
  intro H h
  let y := pairT p x
  have wt : inst2 H.weight i y =
      inst2 (arithmeticCoefficient data) (fstT y) (sndT y)*inst2 h.weight i y := by
    change Syn.subst ![i,y] H.weight = _
    simp only [H,primeRemainderHinge,PTm.subst_mul,subst_inst2,subst_fstT,subst_sndT,
      Syn.subst_var,Matrix.cons_val_one]
    rfl
  rw [show pairT p x = y from rfl,read_hinge,read_hinge,read_factor,read_factor,wt]
  change Γ ⊢[PRAAx] (inst2 (arithmeticCoefficient data) (fstT y) (sndT y)*inst2 h.weight i y)*
      pw (scalarAt h.largeBase y) (monus (scalarAt h.horizon y) i)*
        monus (pw (scalarAt h.largeBase y) i) (scalarAt h.primePower y*pw (scalarAt h.smallBase y) i) ≐ _
  exact (congrMul (congrMul (congrMul (congrInst2 _ (fst_pair p x) (snd_pair p x)) (.eqRefl _))
      (.eqRefl _)) (.eqRefl _)).eqTrans (by ipra_ring)

private theorem weighted_mass_column (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (p N x : PTm n) :
    let H := primeRemainderHinge grid horizon data
    let h := packedPrimeHinge grid horizon
    Γ ⊢[PRAAx] inst2 (pB (hingeMatrix H)) p (pairT N x) ≐
      inst2 (arithmeticCoefficient data) p x*ap2 (sumF (hingeBody h)) N (pairT p x) := by
  intro H h
  refine (column_sum H p N x).eqTrans
    (sum_scale_bounded (hingeBody H) (hingeBody h) N _ (pairT p x) (pairT p x) (.allI (.impI ?_)))
  rw [show Syn.shift (pairT p x) = pairT (Syn.shift p) (Syn.shift x) by simp only [Syn.shift,subst_pairT],
    show Syn.shift (inst2 (arithmeticCoefficient data) p x) =
      inst2 (arithmeticCoefficient data) (Syn.shift p) (Syn.shift x) from subst_inst2 _ _ _ _]
  exact weighted_hinge_at grid horizon data (var 0) (Syn.shift p) (Syn.shift x)

/-- The original geometric moment equals the sum of its unweighted
integer-indexed hinges multiplied by the literal arithmetic coefficients. -/
theorem prime_remainder_weighted_integer_mass (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (x : PTm n) :
    let N := scalarAt horizon x
    let K := succ (scalarAt data.cutoff x)
    let H := primeRemainderHinge grid horizon data
    Γ ⊢[PRAAx] momentNumerator H N K x ≐
      ap2 (sumF (weightedIntegerMassBody grid horizon data)) K x := by
  intro N K H
  refine (fubini (hingeMatrix H) N K x).eqTrans
    (sum_congr_bounded (pB (hingeMatrix H)) (weightedIntegerMassBody grid horizon data)
      (pairT N x) x K (.allI (.impI ?_)))
  rw [show Syn.shift (pairT N x) = pairT (Syn.shift N) (Syn.shift x) by simp only [Syn.shift,subst_pairT],
    weighted_integer_mass_at,integer_mass_at]
  have eq : Syn.shift N = scalarAt horizon (Syn.shift x) := subst_scalarAt _ _ _
  rw [eq]
  exact weighted_mass_column grid horizon data (var 0) _ (Syn.shift x)

/-- Exchange and split the actual finite geometric prime sum. The bounds
and the shared horizon needed in the general transform follow directly
from the geometric grid and its packed parameter. -/
theorem prime_remainder_moment_transform (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (x : PTm n) :
    let N := scalarAt horizon x
    let K := succ (scalarAt data.cutoff x)
    let h := primeRemainderHinge grid horizon data
    Γ ⊢[PRAAx] momentNumerator h N K x+ap2 (sumF (negativeTransform h)) K x ≐
      ap2 (sumF (positiveTransform h)) K x := by
  intro N K h
  refine moment_transform h N K x (.allI (.impI ?_))
  let z := Syn.shift x
  let v := pairT (var 0) z
  let Δ := lt (var 0) (Syn.shift K) :: Γ.map Fm.shift
  have size : Δ ⊢[PRAAx] le (scalarAt h.smallBase v) (scalarAt h.largeBase v) := by
    simp only [h,primeRemainderHinge,primeHinge,scalarAt,subst_ap2,ConciseIPRA.PTm.subst_succ]
    exact pw_le_pw _ (le_succ_self _)
  have horizonAt : scalarAt h.horizon v = scalarAt horizon (sndT v) :=
    secondParameter_at horizon v
  have count : Δ ⊢[PRAAx] scalarAt h.horizon v ≐ Syn.shift N := by
    rw [horizonAt, show Syn.shift N = scalarAt horizon z from subst_scalarAt _ _ _]
    exact scalarAt_congr horizon (snd_pair _ _)
  exact .andI size count

/-- The integer part of the cutoff at the horizon contains every prime
power that has a nonzero hinge contribution along the scan. -/
def lastCutoff (grid : Grid) (horizon : PTm 1) : PTm 1 :=
  let h := primeHinge grid horizon zero
  quo (pw h.largeBase horizon) (pw h.smallBase horizon)

/-- An integer is present in the active prefix exactly when it fits the
last active cutoff. The positivity premise excludes the empty grid. -/
theorem prime_entry_before_horizon_iff (grid : Grid) (horizon p : PTm 1) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt horizon x)) :
    let h := primeHinge grid horizon p
    let N := scalarAt horizon x
    let K := scalarAt (lastCutoff grid (pred horizon)) x
    Γ ⊢[PRAAx] Fm.iff (lt (crossing h x) N) (le (scalarAt p x) K) := by
  intro h N K
  let U := scalarAt h.largeBase x
  let V := scalarAt h.smallBase x
  let q := scalarAt p x
  let j := pred N
  have last : N = scalarAt h.horizon x := rfl
  have hN' : Γ ⊢[PRAAx] N ≐ succ j := Common.pos_of_one_le hN
  have smaller : Γ ⊢[PRAAx] lt j N := Common.pred_lt hN'
  have step : scalarAt (pred horizon) x = j := by
    simp only [scalarAt,pred,ConciseIPRA.PTm.subst_app,N,j]
    congr 1
    funext i
    fin_cases i
    rfl
  have cut : K = quo (pw U j) (pw V j) := by
    unfold K lastCutoff
    simp only [primeHinge, scalarAt, subst_ap2, PTm.subst_num, ConciseIPRA.PTm.subst_succ]
    rw [show Syn.subst (fun _ => x) (pred horizon) = j from step]
    simp only [U,V,h,primeHinge,scalarAt,subst_ap2,PTm.subst_num,ConciseIPRA.PTm.subst_succ]
  have hV : Γ ⊢[PRAAx] le one V := by
    simp only [V,h,primeHinge,scalarAt,subst_ap2,PTm.subst_num]
    exact pw_one_le hS _
  have hd := Common.pos_of_one_le (pw_one_le hV j)
  have bases : Γ ⊢[PRAAx] le V U := by
    simp only [V,U,h,primeHinge,scalarAt,subst_ap2,PTm.subst_num,ConciseIPRA.PTm.subst_succ]
    exact pw_le_pw _ (le_succ_self _)
  change Γ ⊢[PRAAx] (lt (crossing h x) N ⟶ le q K) ⋏ (le q K ⟶ lt (crossing h x) N)
  refine .andI (.impI ?_) (.impI ?_)
  · let Δ := lt (crossing h x) N :: Γ
    have atLast : Δ ⊢[PRAAx] le (crossing h x) j :=
      Order.le_of_lt_succ (le_congr (.eqRefl _) hN'.wk Prf.hyp0)
    have before : Δ ⊢[PRAAx] lt j (scalarAt h.horizon x) := last ▸ smaller.wk
    have inside := enters_after_crossing h j x bases.wk atLast before
    rw [cut]
    exact Division.le_quo_of_mul_le hd.wk (le_congr (mul_comm _ _) (.eqRefl _) inside)
  · have pay : (le q K :: Γ) ⊢[PRAAx] le (pw V j*K) (pw U j) := by
      rw [cut]
      exact Division.mul_quo_le hd.wk
    have test : (le q K :: Γ) ⊢[PRAAx] inst2 (enterTest h) j x ≐ zero := by
      rw [enterTest_at]
      exact le_congr (mul_comm _ _) (.eqRefl _)
        (le_trans (mul_le_mul_left (pw V j) Prf.hyp0) pay)
    have before : (le q K :: Γ) ⊢[PRAAx] lt j (scalarAt h.horizon x) := last ▸ smaller.wk
    exact (Search.search_found test before).andE₁

/-- A prime power that enters a row of the finite scan also fits the
terminal boundary of that same scan. -/
theorem prime_entry_at_boundary (grid : Grid) (horizon p : PTm 1) (x : PTm n)
    (active : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizon p) x) (scalarAt horizon x)) :
    let h := primeHinge grid horizon p
    let N := scalarAt horizon x
    Γ ⊢[PRAAx] le (scalarAt p x*pw (scalarAt h.smallBase x) N) (pw (scalarAt h.largeBase x) N) := by
  intro h N
  let j := crossing h x
  let U := scalarAt h.largeBase x
  let V := scalarAt h.smallBase x
  have bases : Γ ⊢[PRAAx] le V U := by
    simp only [V,U,h,primeHinge,scalarAt,subst_ap2,ConciseIPRA.PTm.subst_succ]
    exact pw_le_pw _ (le_succ_self _)
  exact growth_preserves_entry _ V U N j bases (le_of_lt active)
    (enters_after_crossing h j x bases (le_refl _) active)

/-- A prime power above the final cutoff contributes zero at every
earlier geometric row. -/
theorem prime_hinge_zero_beyond_cutoff (grid : Grid) (horizon p : PTm 1) (i x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hi : Γ ⊢[PRAAx] le i (scalarAt horizon x))
    (hp : Γ ⊢[PRAAx] lt (scalarAt (lastCutoff grid horizon) x) (scalarAt p x)) :
    Γ ⊢[PRAAx] inst2 (hingeBody (primeHinge grid horizon p)) i x ≐ zero := by
  let h := primeHinge grid horizon p
  let a := scalarAt h.smallBase x
  let b := scalarAt h.largeBase x
  let N := scalarAt horizon x
  let t := scalarAt p x
  have abase : Γ ⊢[PRAAx] le one a := by
    simp only [a,h,primeHinge,scalarAt,subst_ap2,PTm.subst_num]
    exact pw_one_le hS _
  have base : Γ ⊢[PRAAx] le a b := by
    simp only [a,b,h,primeHinge,scalarAt,subst_ap2,PTm.subst_num,ConciseIPRA.PTm.subst_succ]
    exact pw_le_pw _ (le_succ_self _)
  have hb : Γ ⊢[PRAAx] lt (quo (pw b N) (pw a N)) t := by
    simpa only [lastCutoff,primeHinge,scalarAt,subst_ap2,PTm.subst_num,ConciseIPRA.PTm.subst_succ,
      a,b,h,N,t] using hp
  have missing : Γ ⊢[PRAAx] lt (pw b N) (t*pw a N) :=
    lt_congr (.eqRefl _) (mul_comm _ _) (Division.lt_mul_of_quo_lt (Common.pos_of_one_le (pw_one_le abase N)) hb)
  have row : Γ ⊢[PRAAx] le (pw b i) (t*pw a i) := by
    refine .orE (lt_or_le (t*pw a i) (pw b i)) ?_ Prf.hyp0
    have included := growth_preserves_entry t a b N i base.wk hi.wk (le_of_lt Prf.hyp0)
    exact lt_irrefl _ _ (lt_of_lt_of_le missing.wk included)
  rw [read_hinge]
  exact (congrMul (.eqRefl _) row).eqTrans (mul_zero _)

/-- Use the cutoff computed from the geometry for the prime coefficient
table itself. The transform includes every prime power that can
contribute on the grid. -/
theorem full_geometric_prime_transform (grid : Grid) (horizon : PTm 1) (data : SmoothingData) (x : PTm n) :
    let cutoff := lastCutoff grid horizon
    let h := primeRemainderHinge grid horizon { data with cutoff := cutoff }
    let N := scalarAt horizon x
    let K := succ (scalarAt cutoff x)
    Γ ⊢[PRAAx] momentNumerator h N K x+ap2 (sumF (negativeTransform h)) K x ≐
      ap2 (sumF (positiveTransform h)) K x :=
  prime_remainder_moment_transform grid horizon { data with cutoff := lastCutoff grid horizon } x

private theorem previous_cutoff (h : Hinge) (x : PTm n)
    (hp : Γ ⊢[PRAAx] le one (scalarAt h.primePower x)) :
    let i := pred (crossing h x)
    Γ ⊢[PRAAx] le (pw (scalarAt h.largeBase x) i)
      (scalarAt h.primePower x*pw (scalarAt h.smallBase x) i) := by
  let j := crossing h x
  let u := scalarAt h.largeBase x
  let v := scalarAt h.smallBase x
  let t := scalarAt h.primePower x
  change Γ ⊢[PRAAx] le (pw u (pred j)) (t*pw v (pred j))
  refine .orE (zero_or_succ j) ?_ ?_
  · let Δ := (j ≐ zero) :: Γ
    have z : Δ ⊢[PRAAx] pred j ≐ zero := (congrPred Prf.hyp0).eqTrans pred_zero
    have atZero (a : PTm n) : Δ ⊢[PRAAx] pw a (pred j) ≐ one :=
      (congrAp2 powF z (.eqRefl _)).eqTrans (pw_zero a)
    exact le_congr (atZero u).eqSymm
      ((congrMul (.eqRefl t) (atZero v)).eqTrans (Common.mul_one_right t)).eqSymm hp.wk
  · let i := pred j
    let Δ := (j ≐ succ i) :: Γ
    have earlier : Δ ⊢[PRAAx] lt i j := Common.pred_lt Prf.hyp0
    have absent := Search.search_minimal (f := enterTest h) earlier
    rw [enterTest_at] at absent
    refine .orE (le_total (pw u i) (t*pw v i)) Prf.hyp0 ?_
    exact .botE _ (.impE absent.wk Prf.hyp0)

/-- The previous row provides a lower bracket on the inverse cutoff
at entry. The statement covers entry at zero as well. -/
private theorem crossing_bracket (h : Hinge) (x : PTm n)
    (bbase : Γ ⊢[PRAAx] le (scalarAt h.smallBase x) (scalarAt h.largeBase x))
    (hp : Γ ⊢[PRAAx] le one (scalarAt h.primePower x))
    (hj : Γ ⊢[PRAAx] lt (crossing h x) (scalarAt h.horizon x)) :
    let j := crossing h x
    let V := scalarAt h.smallBase x
    let U := scalarAt h.largeBase x
    let p := scalarAt h.primePower x
    Γ ⊢[PRAAx] le (p*pw V j) (pw U j) ⋏ le (V*pw U j) (U*(p*pw V j)) := by
  intro j V U p
  have entered := enters_after_crossing h j x bbase (le_refl j) hj
  refine .andI entered (.orE (zero_or_succ j) ?_ ?_)
  · have step : ((j ≐ zero) :: Γ) ⊢[PRAAx] le V (U*p) :=
      le_trans bbase.wk (le_congr (Common.mul_one_right U) (.eqRefl _) (mul_le_mul_left U hp.wk))
    let Δ := (j ≐ zero) :: Γ
    have a : Δ ⊢[PRAAx] pw U j ≐ one :=
      (congrAp2 powF Prf.hyp0 (.eqRefl U)).eqTrans (pw_zero U)
    have b : Δ ⊢[PRAAx] pw V j ≐ one :=
      (congrAp2 powF Prf.hyp0 (.eqRefl V)).eqTrans (pw_zero V)
    have left : Δ ⊢[PRAAx] V*pw U j ≐ V :=
      (congrMul (.eqRefl _) a).eqTrans (Common.mul_one_right V)
    have right : Δ ⊢[PRAAx] U*(p*pw V j) ≐ U*p :=
      congrMul (.eqRefl _) ((congrMul (.eqRefl _) b).eqTrans (Common.mul_one_right p))
    exact le_congr left.eqSymm right.eqSymm step
  · let i := pred j
    let Δ := (j ≐ succ i) :: Γ
    have lePrev : Δ ⊢[PRAAx] le (pw U i) (p*pw V i) := (previous_cutoff h x hp).wk
    have u : Δ ⊢[PRAAx] pw U j ≐ pw U i*U :=
      (congrAp2 powF Prf.hyp0 (.eqRefl U)).eqTrans (pw_succ U i)
    have v : Δ ⊢[PRAAx] pw V j ≐ pw V i*V :=
      (congrAp2 powF Prf.hyp0 (.eqRefl V)).eqTrans (pw_succ V i)
    have lo : Δ ⊢[PRAAx] (U*V)*pw U i ≐ V*pw U j :=
      (by ipra_ring : Δ ⊢[PRAAx] (U*V)*pw U i ≐ V*(pw U i*U)).eqTrans (congrMul (.eqRefl _) u.eqSymm)
    have hi : Δ ⊢[PRAAx] (U*V)*(p*pw V i) ≐ U*(p*pw V j) :=
      (by ipra_ring : Δ ⊢[PRAAx] (U*V)*(p*pw V i) ≐ U*(p*(pw V i*V))).eqTrans
        (congrMul (.eqRefl _) (congrMul (.eqRefl _) v.eqSymm))
    exact le_congr lo hi (mul_le_mul_left (U*V) lePrev)

/-- The exact first occupied grid row and its predecessor enclose the
integer prime power by consecutive powers of the positive cutoff ratio. -/
theorem prime_entry_power_bracket (grid : Grid) (horizon p : PTm 1) (x : PTm n)
    (hp : Γ ⊢[PRAAx] le one (scalarAt p x))
    (hj : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizon p) x) (scalarAt horizon x)) :
    let j := crossing (primeHinge grid horizon p) x
    let s := scalarAt grid.denominator x
    let e := pw (scalarAt grid.scale x) (num 3)
    let t := scalarAt p x
    Γ ⊢[PRAAx] le (t*pw s (e*j)) (pw (succ s) (e*j)) ⋏
      le (pw (succ s) (e*pred j)) (t*pw s (e*pred j)) := by
  intro j s e t
  let h := primeHinge grid horizon p
  have large : scalarAt h.largeBase x = pw (succ s) e := by
    simp only [h,s,e,primeHinge,scalarAt,subst_ap2,PTm.subst_num,ConciseIPRA.PTm.subst_succ]
  have small : scalarAt h.smallBase x = pw s e := by
    simp only [h,s,e,primeHinge,scalarAt,subst_ap2,PTm.subst_num]
  have hs : Γ ⊢[PRAAx] le (scalarAt h.smallBase x) (scalarAt h.largeBase x) := by
    rw [large,small]
    exact pw_le_pw e (le_succ_self s)
  have current := enters_after_crossing h j x hs (le_refl j) hj
  have before := previous_cutoff h x hp
  change Γ ⊢[PRAAx] le (pw (scalarAt h.largeBase x) (pred j))
    (t*pw (scalarAt h.smallBase x) (pred j)) at before
  rw [large,small] at current before
  exact .andI
    (le_congr (congrMul (.eqRefl _) (pw_pow s e j)) (pw_pow (succ s) e j) current)
    (le_congr (pw_pow (succ s) e (pred j)) (congrMul (.eqRefl _) (pw_pow s e (pred j))) before)

/-- A geometric cutoff's one-step relative loss is at most the
integer exponent divided by the upper base. -/
private theorem cutoff_step_loss (s e : PTm n) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] le (succ s*monus (pw (succ s) e) (pw s e)) (e*pw (succ s) e) := by
  let b := succ s
  let m := pred e
  have epos := Common.pos_of_one_le he
  have step : Γ ⊢[PRAAx] b ≐ s+one := succ_eq_add_one s
  have gap := LeanProofs.IPRA.Analysis.PowerGap.power_gap (Γ := Γ) step (le_refl b) m
  have U := congrAp2 powF epos (.eqRefl b)
  have V := congrAp2 powF epos (.eqRefl s)
  have series : Γ ⊢[PRAAx] le (pw b e) (pw s e+e*pw b m) :=
    le_congr U.eqSymm ((congrAdd V.eqSymm ((one_mul _).eqTrans (congrMul epos.eqSymm (.eqRefl _))))) gap
  have loss := Order.monus_le_of_le_add series
  have product : Γ ⊢[PRAAx] b*pw b m ≐ pw b e :=
    (mul_comm _ _).eqTrans ((pw_succ b m).eqSymm.eqTrans U.eqSymm)
  exact le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] b*(e*pw b m) ≐ e*(b*pw b m)).eqTrans
    (congrMul (.eqRefl _) product)) (mul_le_mul_left b loss)

/-- The first geometric cutoff that contains the prime power overshoots
its inverse threshold by a relative amount at most `a^3/(S+1)`.
This estimate is uniform in the integer and the computed entry row. -/
theorem prime_entry_rounding (grid : Grid) (horizon p : PTm 1) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hp : Γ ⊢[PRAAx] le one (scalarAt p x))
    (hj : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizon p) x) (scalarAt horizon x)) :
    let h := primeHinge grid horizon p
    let j := crossing h x
    let s := scalarAt grid.denominator x
    let e := pw (scalarAt grid.scale x) (num 3)
    let U := pw (succ s) e
    let V := pw s e
    Γ ⊢[PRAAx] le (succ s*monus (pw U j) (scalarAt p x*pw V j)) (e*pw U j) := by
  intro h j s e U V
  let t := scalarAt p x
  let d := monus (pw U j) (t*pw V j)
  let g := monus U V
  have readU : scalarAt h.largeBase x = U := by
    simp only [h,U,s,e,primeHinge,scalarAt,subst_ap2,PTm.subst_num,ConciseIPRA.PTm.subst_succ]
  have readV : scalarAt h.smallBase x = V := by
    simp only [h,V,s,e,primeHinge,scalarAt,subst_ap2,PTm.subst_num]
  have base : Γ ⊢[PRAAx] le V U := pw_le_pw e (le_succ_self s)
  have crossingData := crossing_bracket h x (readU ▸ readV ▸ base) hp hj
  rw [readU,readV] at crossingData
  have root : Γ ⊢[PRAAx] pw U j ≐ t*pw V j+d := eq_add_of_le crossingData.andE₁
  have both : Γ ⊢[PRAAx] U ≐ V+g := eq_add_of_le base
  have bracket : Γ ⊢[PRAAx] le (V*pw U j) (U*(t*pw V j)) := crossingData.andE₂
  have compare : Γ ⊢[PRAAx] le (U*d) (g*pw U j) := by
    have balance : Γ ⊢[PRAAx] U*d+U*(t*pw V j) ≐ g*pw U j+V*pw U j :=
      (by ipra_ring : Γ ⊢[PRAAx] U*d+U*(t*pw V j) ≐ U*(t*pw V j+d)).eqTrans
        ((congrMul (.eqRefl _) root.eqSymm).eqTrans
          ((congrMul both (.eqRefl _)).eqTrans (by ipra_ring)))
    exact le_of_add_le_add_right (le_congr (.eqRefl _) balance (add_le_add_left (U*d) bracket))
  have hE : Γ ⊢[PRAAx] le one e := pw_one_le ha (num 3)
  have loss : Γ ⊢[PRAAx] le (succ s*g) (e*U) := cutoff_step_loss s e hE
  have scaled : Γ ⊢[PRAAx] le (U*(succ s*d)) (U*(e*pw U j)) :=
    le_trans (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (succ s) compare))
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right (pw U j) loss))
  exact mul_le_cancel_at (Common.pos_of_one_le (pw_one_le (le_trans hS (le_succ_self s)) e)) scaled


private theorem prime_entry_weight_enclosure (grid : Grid) (horizon p : PTm 1) (x k m : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hp : Γ ⊢[PRAAx] le one (scalarAt p x))
    (hj : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizon p) x) (scalarAt horizon x)) :
    let j := crossing (primeHinge grid horizon p) x
    let s := scalarAt grid.denominator x
    let e := pw (scalarAt grid.scale x) (num 3)
    let w := rootWeight k (one+m*e) e (scalarAt p x)
    let c := pw (scalarAt p x) m
    let D := pw two k
    Γ ⊢[PRAAx] le (D*pw s j) (succ w*c*pw (succ s) j) ⋏
      le (w*c*(s*pw (succ s) j)) (D*(succ s*pw s j)) := by
  intro j s e w c D
  let h := primeHinge grid horizon p
  let a := scalarAt grid.scale x
  let t := scalarAt p x
  let b := succ s
  let u := pw s j
  let v := pw b j
  have he : Γ ⊢[PRAAx] le one e := pw_one_le ha (num 3)
  have epos := Common.pos_of_one_le he
  have readU : scalarAt h.largeBase x = pw b e := by
    simp only [h,b,s,e,primeHinge,scalarAt,subst_ap2,PTm.subst_num,ConciseIPRA.PTm.subst_succ]
  have readV : scalarAt h.smallBase x = pw s e := by
    simp only [h,s,e,primeHinge,scalarAt,subst_ap2,PTm.subst_num]
  have base : Γ ⊢[PRAAx] le (pw s e) (pw b e) := pw_le_pw e (le_succ_self s)
  have bracket := crossing_bracket h x (readU ▸ readV ▸ base) hp hj
  rw [readU,readV] at bracket
  have swap (c : PTm n) : Γ ⊢[PRAAx] pw (pw c j) e ≐ pw (pw c e) j :=
    (pw_pow c j e).eqTrans ((congrAp2 powF (mul_comm j e) (.eqRefl c)).eqTrans (pw_pow c e j).eqSymm)
  have liftU : Γ ⊢[PRAAx] pw u e ≐ pw (pw s e) j := swap s
  have liftV : Γ ⊢[PRAAx] pw v e ≐ pw (pw b e) j := swap b
  have crossLower : Γ ⊢[PRAAx] le (t*pw u e) (pw v e) :=
    le_congr (congrMul (.eqRefl _) liftU).eqSymm liftV.eqSymm bracket.andE₁
  have crossUpper : Γ ⊢[PRAAx] le (pw (s*v) e) (t*pw (b*u) e) :=
    le_congr ((pw_mul_bases _ _ _).eqTrans (congrMul (.eqRefl _) liftV)).eqSymm
      ((by ipra_ring : Γ ⊢[PRAAx] pw b e*(t*pw (pw s e) j) ≐ t*(pw b e*pw (pw s e) j)).eqTrans
        (congrMul (.eqRefl _) ((congrMul (.eqRefl _) liftU.eqSymm).eqTrans (pw_mul_bases _ _ _).eqSymm)))
      bracket.andE₂
  have dPower : Γ ⊢[PRAAx] pw D e ≐ pw two (k*e) := pw_pow two k e
  have cPower : Γ ⊢[PRAAx] pw t (one+m*e) ≐ t*pw c e :=
    (pw_add t one (m*e)).eqTrans (congrMul (pw_one t) (pw_pow t m e).eqSymm)
  have convert {Δ : List (Fm PTm n)} (y : PTm n)
      (hc : Δ ⊢[PRAAx] pw t (one+m*e) ≐ t*pw c e) :
      Δ ⊢[PRAAx] pw y e*pw t (one+m*e) ≐ t*pw (y*c) e :=
    (congrMul (.eqRefl _) hc).eqTrans
      ((by ipra_ring : Δ ⊢[PRAAx] pw y e*(t*pw c e) ≐ t*(pw y e*pw c e)).eqTrans
        (congrMul (.eqRefl _) (pw_mul_bases _ _ _).eqSymm))
  have admissible : Γ ⊢[PRAAx] le (t*pw (w*c) e) (pw D e) :=
    le_congr (convert w cPower) dPower.eqSymm (rw_spec_le k (one+m*e) e t he)
  refine .andI ?_ ?_
  · refine .orE (lt_or_le w D) ?_ ?_
    · let Δ := lt w D :: Γ
      have unreachable : Δ ⊢[PRAAx] lt (pw D e) (t*pw (succ w*c) e) :=
        lt_congr dPower.wk.eqSymm (convert (succ w) cPower.wk) (rw_spec_gt k (one+m*e) e t Prf.hyp0)
      have toward : Δ ⊢[PRAAx] lt (pw D e*pw u e) (t*pw (succ w*c) e*pw u e) :=
        Order.mul_lt_mul_right (pw_one_le hS.wk j |> fun hu => pw_one_le hu e) unreachable
      have upper : Δ ⊢[PRAAx] le (t*pw (succ w*c) e*pw u e) (pw (succ w*c) e*pw v e) :=
        le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (pw (succ w*c) e) crossLower.wk)
      have powers : Δ ⊢[PRAAx] le (pw (D*u) e) (pw (succ w*c*v) e) :=
        le_congr (pw_mul_bases _ _ _).eqSymm (pw_mul_bases _ _ _).eqSymm
          (le_trans (le_of_lt toward) upper)
      exact LeanProofs.IPRA.AnalyticNumberTheory.PowerCleared.pw_le_cancel
        (le_congr (congrAp2 powF epos.wk (.eqRefl _)) (congrAp2 powF epos.wk (.eqRefl _)) powers)
    · have wle := le_trans (Γ := le D w :: Γ) Prf.hyp0 (le_succ_self w)
      have cle : (le D w :: Γ) ⊢[PRAAx] le (succ w) (succ w*c) :=
        le_congr (Common.mul_one_right _ ) (.eqRefl _)
          (mul_le_mul_left (succ w) (pw_one_le hp.wk m))
      exact Common.mul_le_mul (le_trans wle cle) (pw_le_pw j (le_succ_self s))
  · have pows : Γ ⊢[PRAAx] le (t*pw (w*c*(s*v)) e) (t*pw (D*(b*u)) e) := by
      have first := mul_le_mul_left (t*pw (w*c) e) crossUpper
      have second := mul_le_mul_right (pw (b*u) e) admissible
      have third := mul_le_mul_left t second
      have left : Γ ⊢[PRAAx] (t*pw (w*c) e)*pw (s*v) e ≐ t*pw (w*c*(s*v)) e :=
        (by ipra_ring : Γ ⊢[PRAAx] (t*pw (w*c) e)*pw (s*v) e ≐ t*(pw (w*c) e*pw (s*v) e)).eqTrans
          (congrMul (.eqRefl _) (pw_mul_bases _ _ _).eqSymm)
      have right : Γ ⊢[PRAAx] t*(pw D e*pw (b*u) e) ≐ t*pw (D*(b*u)) e :=
        congrMul (.eqRefl _) (pw_mul_bases _ _ _).eqSymm
      exact le_trans (le_congr left (by ipra_ring) first) (le_congr (.eqRefl _) right third)
    exact LeanProofs.IPRA.AnalyticNumberTheory.PowerCleared.pw_le_cancel
      (le_congr (congrAp2 powF epos (.eqRefl _)) (congrAp2 powF epos (.eqRefl _))
        (mul_le_cancel_at (Common.pos_of_one_le hp) pows))

/-- Compare the first contributing row with the fractional part of the
Euler weight. The upper enclosure allows one dyadic unit, and the
lower enclosure loses at most one geometric step. -/
theorem prime_entry_root_weight (grid : Grid) (horizon p : PTm 1) (x k : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hp : Γ ⊢[PRAAx] le one (scalarAt p x))
    (hj : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizon p) x) (scalarAt horizon x)) :
    let j := crossing (primeHinge grid horizon p) x
    let s := scalarAt grid.denominator x
    let w := rootWeight k one (pw (scalarAt grid.scale x) (num 3)) (scalarAt p x)
    let D := pw two k
    Γ ⊢[PRAAx] le (D*pw s j) (succ w*pw (succ s) j) ⋏
      le (w*(s*pw (succ s) j)) (D*(succ s*pw s j)) := by
  intro j s w D
  let t := scalarAt p x
  let e := pw (scalarAt grid.scale x) (num 3)
  let W := rootWeight k (one+zero*e) e t
  have read : Γ ⊢[PRAAx] W ≐ w := by
    ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _, (by ipra_ring : Γ ⊢[PRAAx] one+zero*e ≐ one), .eqRefl _, .eqRefl _]
  have enc := prime_entry_weight_enclosure grid horizon p x k zero hS ha hp hj
  have value (z : PTm n) : Γ ⊢[PRAAx] z*pw t zero ≐ z :=
    (congrMul (.eqRefl _) (pw_zero t)).eqTrans (Common.mul_one_right z)
  exact .andI (le_congr (.eqRefl _) (congrMul ((value (succ W)).eqTrans (congrSucc read)) (.eqRefl _)) enc.andE₁)
    (le_congr (congrMul ((value W).eqTrans read) (.eqRefl _)) (.eqRefl _) enc.andE₂)

/-- At the varied right-line parameter `1+1/a^3`, the normalized first
entry weight divided by the prime power is enclosed by the same rounded
Dirichlet weight used in the raw sampled Euler/Dirichlet identities. -/
theorem prime_entry_dirichlet_weight (grid : Grid) (horizon p : PTm 1) (x k : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hp : Γ ⊢[PRAAx] le one (scalarAt p x))
    (hj : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizon p) x) (scalarAt horizon x)) :
    let j := crossing (primeHinge grid horizon p) x
    let s := scalarAt grid.denominator x
    let e := pw (scalarAt grid.scale x) (num 3)
    let t := scalarAt p x
    let w := rootWeight k (succ e) e t
    let D := pw two k
    Γ ⊢[PRAAx] le (D*pw s j) (succ w*t*pw (succ s) j) ⋏
      le (w*t*(s*pw (succ s) j)) (D*(succ s*pw s j)) := by
  intro j s e t w D
  let W := rootWeight k (one+one*e) e t
  have read : Γ ⊢[PRAAx] W ≐ w := by
    ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _, (by ipra_ring : Γ ⊢[PRAAx] one+one*e ≐ succ e), .eqRefl _, .eqRefl _]
  have enc := prime_entry_weight_enclosure grid horizon p x k one hS ha hp hj
  have value {y z : PTm n} (hz : Γ ⊢[PRAAx] y ≐ z) : Γ ⊢[PRAAx] y*pw t one ≐ z*t :=
    congrMul hz (pw_one t)
  exact .andI (le_congr (.eqRefl _) (congrMul (value (congrSucc read)) (.eqRefl _)) enc.andE₁)
    (le_congr (congrMul (value read) (.eqRefl _)) (.eqRefl _) enc.andE₂)


/-- When the requested precision scale `P` is at most both grid scales,
the two normalized first-entry samples differ by at most `1/P`.
The actual common denominator is `2^k p(S+1)^j`. -/
theorem prime_entry_dirichlet_error (grid : Grid) (horizon p : PTm 1) (x k P : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x))
    (hp : Γ ⊢[PRAAx] le one (scalarAt p x))
    (hj : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizon p) x) (scalarAt horizon x))
    (hP : Γ ⊢[PRAAx] le P (scalarAt grid.denominator x) ⋏ le P (pw two k)) :
    let j := crossing (primeHinge grid horizon p) x
    let S := scalarAt grid.denominator x
    let E := pw (scalarAt grid.scale x) (num 3)
    let q := scalarAt p x
    let D := pw two k
    let V := pw (succ S) j
    let entry := D*pw S j
    let sample := rootWeight k (succ E) E q*q*V
    let denominator := D*q*V
    Γ ⊢[PRAAx] le (P*entry) (P*sample+denominator) ⋏ le (P*sample) (P*entry+denominator) := by
  intro j S E q D V entry sample denominator
  have enc := prime_entry_dirichlet_weight grid horizon p x k hS ha hp hj
  have hLower : Γ ⊢[PRAAx] le entry (sample+q*V) :=
    le_congr (.eqRefl _) (by dsimp only [sample]; ipra_ring) enc.andE₁
  have hUpper : Γ ⊢[PRAAx] le (S*sample) (S*entry+entry) :=
    le_congr (by dsimp only [sample]; ipra_ring) (by dsimp only [entry]; ipra_ring) enc.andE₂
  have denLower : Γ ⊢[PRAAx] le entry denominator := by
    have rise := pw_le_pw j (le_succ_self (Γ := Γ) S)
    have weight : Γ ⊢[PRAAx] le V (q*V) :=
      le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right V hp)
    exact le_congr (.eqRefl _) (by dsimp only [denominator]; ipra_ring)
      (mul_le_mul_left D (le_trans rise weight))
  refine .andI ?_ ?_
  · have pay := mul_le_mul_right (q*V) hP.andE₂
    have scaled : Γ ⊢[PRAAx] le (P*entry) (P*sample+P*(q*V)) :=
      le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left P hLower)
    refine le_trans scaled ?_
    exact add_le_add_left (P*sample)
      (le_congr (.eqRefl _) (by dsimp only [denominator]; ipra_ring) pay)
  · refine .orE (le_total sample entry) ?_ ?_
    · exact le_trans (mul_le_mul_left P Prf.hyp0) (le_add_right _ _)
    · let Δ := le entry sample :: Γ
      let d := monus sample entry
      have decomp : Δ ⊢[PRAAx] sample ≐ entry+d := eq_add_of_le Prf.hyp0
      have balance : Δ ⊢[PRAAx] S*sample ≐ S*d+S*entry :=
        (congrMul (.eqRefl _) decomp).eqTrans (by ipra_ring)
      have cost : Δ ⊢[PRAAx] le (S*d) entry :=
        le_of_add_le_add_right (c := S*entry)
          (le_congr balance (add_comm _ _) hUpper.wk)
      have settle : Δ ⊢[PRAAx] le (P*d) denominator :=
        le_trans (mul_le_mul_right d hP.andE₁.wk) (le_trans cost denLower.wk)
      exact le_congr
        ((congrMul (.eqRefl _) decomp).eqTrans (by ipra_ring)).eqSymm
        (.eqRefl _) (add_le_add_left (P*entry) settle)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderGeometricHinge
