import IPRADerivations.Core.SumOrder
import IPRADerivations.Combinatorics.BinomialTheorem
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderGeometricHinge

/-! Exact boundary identities for geometric moments. All sums are finite
and the boundary and forward-difference terms have the same integer scale. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeometricMomentBoundary

open_ipra
open LeanProofs.IPRA (addBody shiftBody inst2_shiftBody)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderGeometricHinge (primeHinge crossing crossing_at crossing_le geometric_column_summand
  positiveBody negativeBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scaled_sum_eq_pair (f g k : PTm 2) (A B C N x : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (Syn.shift A*inst2 f (var 0) (Syn.shift x) ≐
        Syn.shift B*inst2 g (var 0) (Syn.shift x)+Syn.shift C*inst2 k (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] A*ap2 (sumF f) N x ≐ B*ap2 (sumF g) N x+C*ap2 (sumF k) N x := by
  have upper := sum_scaled_le_weighted_pair f g k A B C x x x N (.allI (.impI
    (le_congr (.eqRefl _) (h.allOpen.wk.impE Prf.hyp0) (le_refl _))))
  have lower := sum_weighted_pair_le g k f f B C A zero x x x x N (.allI (.impI (by
    have z : Syn.shift (zero : PTm n) = zero := by simp [Syn.shift]
    rw [z]
    exact le_congr (h.allOpen.wk.impE Prf.hyp0) (by ipra_ring) (le_refl _))))
  exact le_antisymm upper (le_congr (.eqRefl _) (by ipra_ring) lower)

/-- Multiply two summands at the same index and parameter. -/
def pointwiseProduct (g f : PTm 2) : PTm 2 := g*f

/-- The natural forward difference of a nondecreasing summand. -/
def forwardDifference (g : PTm 2) : PTm 2 := monus (shiftBody g) g

private theorem product_at (g f : PTm 2) (i x : PTm n) :
    inst2 (pointwiseProduct g f) i x = inst2 g i x*inst2 f i x := by
  simp only [inst2,pointwiseProduct,PTm.subst_mul]

private theorem forward_at (g : PTm 2) (i x : PTm n) :
    inst2 (forwardDifference g) i x = monus (inst2 g (succ i) x) (inst2 g i x) := by
  simp only [forwardDifference, inst2, PTm.subst_monus]
  exact congrArg (fun h => monus h (inst2 g i x)) (inst2_shiftBody g i x)

/-- Discrete summation by parts for a geometric weight and any increasing
nonnegative multiplier. A constant, an index power, or an index falling
factorial can be supplied as the multiplier. -/
theorem weighted_boundary (f g : PTm 2) (A B N x : PTm n)
    (hWeight : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (Syn.shift A*inst2 f (succ (var 0)) (Syn.shift x) ≐
        Syn.shift B*inst2 f (var 0) (Syn.shift x))))
    (hMono : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 g (var 0) (Syn.shift x)) (inst2 g (succ (var 0)) (Syn.shift x)))) :
    let v := pointwiseProduct g f
    let u := pointwiseProduct (forwardDifference g) f
    let total := ap2 (sumF v) N x
    Γ ⊢[PRAAx] A*(total+inst2 v N x) ≐ B*total+B*ap2 (sumF u) N x+A*inst2 v zero x := by
  intro v u total
  have summed := scaled_sum_eq_pair (shiftBody v) v u A B B N x (.allI (.impI (by
    let x' := Syn.shift x
    let A' := Syn.shift A
    let B' := Syn.shift B
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
    let g₀ := inst2 g i x'
    let g₁ := inst2 g (succ i) x'
    let f₀ := inst2 f i x'
    let f₁ := inst2 f (succ i) x'
    let d := monus g₁ g₀
    have weight : Δ ⊢[PRAAx] A'*f₁ ≐ B'*f₀ := hWeight.allOpen.wk.impE Prf.hyp0
    have grow : Δ ⊢[PRAAx] le g₀ g₁ := hMono.allOpen.wk.impE Prf.hyp0
    have mult : Δ ⊢[PRAAx] A'*(g₁*f₁) ≐ B'*(g₀*f₀)+B'*(d*f₀) :=
      (by ipra_ring : Δ ⊢[PRAAx] A'*(g₁*f₁) ≐ g₁*(A'*f₁)).eqTrans
        ((congrMul (.eqRefl _) weight).eqTrans
          ((congrMul (eq_add_of_le grow) (.eqRefl _)).eqTrans (by ipra_ring)))
    simpa only [Δ,i,x',A',B',g₀,g₁,f₀,f₁,d,v,u,inst2_shiftBody,product_at,forward_at] using mult)))
  exact (congrMul (.eqRefl _) (sum_shift_balance v N x).eqSymm).eqTrans
    ((by ipra_ring : Γ ⊢[PRAAx] A*(ap2 (sumF (shiftBody v)) N x+inst2 v zero x) ≐
      A*ap2 (sumF (shiftBody v)) N x+A*inst2 v zero x).eqTrans
      (congrAdd summed (.eqRefl _)))

structure Geometry where
  numeratorBase : PTm 1
  denominatorBase : PTm 1
  horizon : PTm 1
  start : PTm 1
  coefficient : PTm 1
  order : PTm 1

/-- The original row index of a suffix summand. -/
def exponentAt (g : Geometry) (i x : PTm n) : PTm n := scalarAt g.start x+i

def weightBody (g : Geometry) : PTm 2 :=
  let i := exponentAt g (var 0) (var 1)
  let x := var 1
  scalarAt g.coefficient x*pw (scalarAt g.numeratorBase x) i*
    pw (scalarAt g.denominatorBase x) (monus (scalarAt g.horizon x) i)

def indexPower (g : Geometry) : PTm 2 :=
  pw (exponentAt g (var 0) (var 1)) (scalarAt g.order (var 1))

private theorem scalar_subst {m : ℕ} (σ : Fin n → PTm m) (f : PTm 1) (y : PTm n) :
    Syn.subst σ (scalarAt f y) = scalarAt f (Syn.subst σ y) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem weight_at (g : Geometry) (i x : PTm n) :
    inst2 (weightBody g) i x = scalarAt g.coefficient x*pw (scalarAt g.numeratorBase x) (exponentAt g i x)*
      pw (scalarAt g.denominatorBase x) (monus (scalarAt g.horizon x) (exponentAt g i x)) := by
  simp only [weightBody,exponentAt,inst2,PTm.subst_mul,PTm.subst_add,PTm.subst_monus,subst_ap2,scalar_subst,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem power_at (g : Geometry) (i x : PTm n) :
    inst2 (indexPower g) i x = pw (exponentAt g i x) (scalarAt g.order x) := by
  simp only [indexPower,exponentAt,inst2,PTm.subst_add,subst_ap2,scalar_subst,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

open LeanProofs.IPRA.Combinatorics.BinomialTheorem (binomial_at congrBinom inst2_t tBody)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_self')

/-- The forward difference of the index power is a binomial sum of strictly
lower powers, with no terms at order zero. -/
theorem index_power_difference (g : Geometry) (i x : PTm n) :
    let j := exponentAt g i x
    let m := scalarAt g.order x
    Γ ⊢[PRAAx] inst2 (forwardDifference (indexPower g)) i x ≐
      ap2 (sumF tBody) m (pairT m j) := by
  intro j m
  have top : Γ ⊢[PRAAx] inst2 tBody m (pairT m j) ≐ pw j m := by
    rw [inst2_t]
    exact (congrMul ((congrBinom (fst_pair m j) (.eqRefl _)).eqTrans (binom_self' m))
      (congrAp2 powF (.eqRefl _) (snd_pair m j))).eqTrans (one_mul _)
  have next : Γ ⊢[PRAAx] pw (exponentAt g (succ i) x) m ≐ pw (succ j) m :=
    congrAp2 powF (.eqRefl _) (add_succ _ _)
  rw [forward_at, power_at, power_at]
  apply Common.monus_of_eq
  exact next.eqTrans ((binomial_at m j).eqSymm.eqTrans
    ((sum_succ' tBody m (pairT m j)).eqTrans
      ((congrAdd (.eqRefl _) top).eqTrans (add_comm _ _))))

private theorem ratio_step (A B H i C : PTm n) (hi : Γ ⊢[PRAAx] lt i H) :
    Γ ⊢[PRAAx] A*(C*pw B (succ i)*pw A (monus H (succ i))) ≐
      B*(C*pw B i*pw A (monus H i)) := by
  let L := monus H (succ i)
  have grow : Γ ⊢[PRAAx] H ≐ i+succ L :=
    ((eq_add_of_le hi).eqTrans (succ_add i L)).eqTrans (add_succ i L).eqSymm
  have exponent : Γ ⊢[PRAAx] monus H i ≐ succ L := Common.monus_of_eq grow
  have old : Γ ⊢[PRAAx] pw A (monus H i) ≐ pw A L*A :=
    (congrAp2 powF exponent (.eqRefl _)).eqTrans (pw_succ _ _)
  exact (congrMul (.eqRefl _) (congrMul (congrMul (.eqRefl _) (pw_succ _ _)) (.eqRefl _))).eqTrans
    ((by ipra_ring : Γ ⊢[PRAAx] A*(C*(pw B i*B)*pw A L) ≐ B*(C*pw B i*(pw A L*A))).eqTrans
      (congrMul (.eqRefl _) (congrMul (.eqRefl _) old.eqSymm)))

/-- The exact normalized numerator of every geometric power-weighted
suffix satisfies the boundary identity at the stated horizon. -/
theorem power_moment_boundary (g : Geometry) (N x : PTm n)
    (hN : Γ ⊢[PRAAx] le (scalarAt g.start x+N) (scalarAt g.horizon x)) :
    let A := scalarAt g.denominatorBase x
    let B := scalarAt g.numeratorBase x
    let v := pointwiseProduct (indexPower g) (weightBody g)
    let u := pointwiseProduct (forwardDifference (indexPower g)) (weightBody g)
    let total := ap2 (sumF v) N x
    Γ ⊢[PRAAx] A*(total+inst2 v N x) ≐ B*total+B*ap2 (sumF u) N x+A*inst2 v zero x := by
  intro A B v u total
  apply weighted_boundary (weightBody g) (indexPower g) A B N x
  · refine .allI (.impI ?_)
    let t := Syn.shift x
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
    have boundary : Δ ⊢[PRAAx] le (scalarAt g.start t+Syn.shift N) (scalarAt g.horizon t) := by
      simpa only [t,Syn.shift,PTm.subst_add,scalar_subst] using (Order.shift_le hN).wk
    have inc : Δ ⊢[PRAAx] le (scalarAt g.start t+succ i) (scalarAt g.start t+Syn.shift N) :=
      add_le_add_left _ Prf.hyp0
    have hi : Δ ⊢[PRAAx] lt (exponentAt g i t) (scalarAt g.horizon t) :=
      le_trans (le_congr (add_succ _ _) (.eqRefl _) inc) boundary
    have atNext : Δ ⊢[PRAAx] exponentAt g (succ i) t ≐ succ (exponentAt g i t) :=
      add_succ (scalarAt g.start t) i
    have shape : Δ ⊢[PRAAx] inst2 (weightBody g) (succ i) t ≐
        scalarAt g.coefficient t*pw (scalarAt g.numeratorBase t) (succ (exponentAt g i t))*
          pw (scalarAt g.denominatorBase t) (monus (scalarAt g.horizon t) (succ (exponentAt g i t))) := by
      rw [weight_at]
      exact congrMul (congrMul (.eqRefl _) (congrAp2 powF atNext (.eqRefl _)))
        (congrAp2 powF (congrMonus (.eqRefl _) atNext) (.eqRefl _))
    rw [show Syn.shift A = scalarAt g.denominatorBase t from scalar_subst _ _ _,
      show Syn.shift B = scalarAt g.numeratorBase t from scalar_subst _ _ _, weight_at g i t]
    exact (congrMul (.eqRefl _) shape).eqTrans (ratio_step _ _ _ _ _ hi)
  · refine .allI (.impI ?_)
    rw [power_at, power_at]
    exact pw_le_pw _ (add_le_add_left _ (le_succ_self _))


/-- The actual two hinge columns have the same cleared denominator base. -/
def primeGeometry (positive : Bool) (grid : Grid) (endRow p : PTm 1) : Geometry :=
  let h := primeHinge grid endRow p
  { numeratorBase := grid.denominator*(if positive then h.largeBase else h.smallBase)
    denominatorBase := succ grid.denominator*h.largeBase
    horizon := endRow
    start := crossing h (var 0)
    coefficient := if positive then num 9 else num 9*p
    order := grid.order }

/-- Select the positive or negative numerator of the prime hinge. -/
def column (positive : Bool) (grid : Grid) (endRow p : PTm 1) : PTm 2 :=
  let h := primeHinge grid endRow p
  if positive then positiveBody h else negativeBody h

/-- Read one row of the actual signed column in the geometric coding. -/
theorem prime_suffix_row (positive : Bool) (grid : Grid) (endRow p : PTm 1) (i x : PTm n) :
    let h := primeHinge grid endRow p
    let j := crossing h x
    let g := primeGeometry positive grid endRow p
    Γ ⊢[PRAAx] inst2 (offB (column positive grid endRow p)) i (pairT j x) ≐
      inst2 (pointwiseProduct (indexPower g) (weightBody g)) i x := by
  intro h j g
  refine (inst2_offB_pair (column positive grid endRow p) i j x).eqTrans ?_
  rw [product_at,power_at,weight_at]
  have ex : exponentAt g i x = j+i := by
    simp only [exponentAt,g,primeGeometry,crossing_at,j,h]
  rw [ex]
  cases positive
  · simpa only [g,primeGeometry,column,Bool.false_eq_true,if_false,scalarAt,PTm.subst_mul,PTm.subst_num,
      ConciseIPRA.PTm.subst_succ,h,j] using (geometric_column_summand grid endRow p (j+i) x).andE₂
  · simpa only [g,primeGeometry,column,if_true,scalarAt,PTm.subst_mul,PTm.subst_num,
      ConciseIPRA.PTm.subst_succ,h,j] using (geometric_column_summand grid endRow p (j+i) x).andE₁

/-- These are the actual two suffix sums in the clipped prime kernel.
Their shared denominator and the entry-row boundary are retained. -/
theorem prime_column_suffix (positive : Bool) (grid : Grid) (endRow p : PTm 1) (x : PTm n) :
    let h := primeHinge grid endRow p
    let j := crossing h x
    let N := monus (scalarAt endRow x) j
    let g := primeGeometry positive grid endRow p
    Γ ⊢[PRAAx] ap2 (sumF (offB (column positive grid endRow p))) N (pairT j x) ≐
      ap2 (sumF (pointwiseProduct (indexPower g) (weightBody g))) N x := by
  intro h j N g
  apply sum_congr_bounded
  refine .allI (.impI ?_)
  let t := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
  have jShift : Syn.shift j = crossing h t := calc
    Syn.shift j = Syn.shift (scalarAt (crossing h (var 0)) x) :=
      congrArg Syn.shift (crossing_at h x).symm
    _ = scalarAt (crossing h (var 0)) t := scalar_subst _ _ _
    _ = crossing h t := crossing_at h t
  have pairShift : Syn.shift (pairT j x) = pairT (crossing h t) t := by
    simp only [Syn.shift,subst_pairT]
    exact congrArg (fun y => pairT y t) jShift
  rw [pairShift]
  exact prime_suffix_row (Γ := Δ) positive grid endRow p i t

/-- The two original prime-kernel suffixes have an exact boundary and
lower-order forward-difference identity for every numerical moment. -/
theorem prime_column_boundary (positive : Bool) (grid : Grid) (endRow p : PTm 1) (x : PTm n) :
    let h := primeHinge grid endRow p
    let j := crossing h x
    let N := monus (scalarAt endRow x) j
    let g := primeGeometry positive grid endRow p
    let A := scalarAt g.denominatorBase x
    let B := scalarAt g.numeratorBase x
    let v := pointwiseProduct (indexPower g) (weightBody g)
    let u := pointwiseProduct (forwardDifference (indexPower g)) (weightBody g)
    let total := ap2 (sumF (offB (column positive grid endRow p))) N (pairT j x)
    Γ ⊢[PRAAx] A*(total+inst2 v N x) ≐ B*total+B*ap2 (sumF u) N x+A*inst2 v zero x := by
  intro h j N g A B v u total
  have bounds : Γ ⊢[PRAAx] le j (scalarAt endRow x) := crossing_le h x
  have covered : Γ ⊢[PRAAx] le (scalarAt g.start x+N) (scalarAt g.horizon x) := by
    change Γ ⊢[PRAAx] le (scalarAt (crossing h (var 0)) x+N) (scalarAt endRow x)
    rw [crossing_at]
    exact le_congr (eq_add_of_le bounds) (.eqRefl _) (le_refl _)
  have rows := prime_column_suffix (Γ := Γ) positive grid endRow p x
  exact (congrMul (.eqRefl _) (congrAdd rows (.eqRefl _))).eqTrans
    ((power_moment_boundary g N x covered).eqTrans
      (congrAdd (congrAdd (congrMul (.eqRefl _) rows.eqSymm) (.eqRefl _)) (.eqRefl _)))


/-- The two geometric rates are strictly below one. The common gap lower
bound is the actual large base of the hinge. -/
theorem prime_rate_gap (positive : Bool) (grid : Grid) (endRow p : PTm 1) (x : PTm n) :
    let g := primeGeometry positive grid endRow p
    let A := scalarAt g.denominatorBase x
    let B := scalarAt g.numeratorBase x
    let U := scalarAt (primeHinge grid endRow p).largeBase x
    Γ ⊢[PRAAx] le U (monus A B) ⋏ lt B A := by
  intro g A B U
  let h := primeHinge grid endRow p
  let S := scalarAt grid.denominator x
  let V := scalarAt h.smallBase x
  have vp : Γ ⊢[PRAAx] le V U := by
    change Γ ⊢[PRAAx] le _ (scalarAt h.largeBase x)
    simp only [V,h,primeHinge,scalarAt,ConciseIPRA.PTm.subst_succ,subst_ap2]
    exact pw_le_pw _ (le_succ_self _)
  have up : Γ ⊢[PRAAx] le one U := by
    simp only [U,primeHinge,scalarAt,ConciseIPRA.PTm.subst_succ,subst_ap2]
    exact pw_one_le (Order.succ_le_succ (zero_le _)) _
  have upper : Γ ⊢[PRAAx] le B (S*U) := by
    cases positive
    · change Γ ⊢[PRAAx] le (scalarAt (grid.denominator*h.smallBase) x) (S*U)
      simpa only [S,h,V,U,scalarAt,PTm.subst_mul] using mul_le_mul_left S vp
    · change Γ ⊢[PRAAx] le (scalarAt (grid.denominator*h.largeBase) x) (S*U)
      simpa only [S,h,U,scalarAt,PTm.subst_mul] using (le_refl (S*U) : Γ ⊢[PRAAx] le (S*U) (S*U))
  have readA : A = succ S*U := by
    simp only [A,g,primeGeometry,S,U,scalarAt,PTm.subst_mul,ConciseIPRA.PTm.subst_succ]
  have step : Γ ⊢[PRAAx] A ≐ S*U+U := readA.symm ▸ succ_mul S U
  have covered : Γ ⊢[PRAAx] le (B+U) A :=
    le_congr (.eqRefl _) step.eqSymm (add_le_add_right U upper)
  have strict : Γ ⊢[PRAAx] lt B A := by
    have base : Γ ⊢[PRAAx] le (B+one) (B+U) := add_le_add_left B up
    exact le_congr (succ_eq_add_one B).eqSymm (.eqRefl _) (le_trans base covered)
  have diff : Γ ⊢[PRAAx] le U (monus A B) := by
    apply le_of_add_le_add_right (c := B)
    exact le_congr (add_comm B U) ((eq_add_of_le (le_of_lt strict)).eqTrans (add_comm _ _)) covered
  exact .andI diff strict

/-- Isolate the actual rate gap and retain the two endpoints. This form
requires no rational division in the object theory. -/
theorem prime_column_gap_identity (positive : Bool) (grid : Grid) (endRow p : PTm 1) (x : PTm n) :
    let h := primeHinge grid endRow p
    let j := crossing h x
    let N := monus (scalarAt endRow x) j
    let g := primeGeometry positive grid endRow p
    let A := scalarAt g.denominatorBase x
    let B := scalarAt g.numeratorBase x
    let v := pointwiseProduct (indexPower g) (weightBody g)
    let u := pointwiseProduct (forwardDifference (indexPower g)) (weightBody g)
    let total := ap2 (sumF (offB (column positive grid endRow p))) N (pairT j x)
    Γ ⊢[PRAAx] monus A B*total+A*inst2 v N x ≐ B*ap2 (sumF u) N x+A*inst2 v zero x := by
  intro h j N g A B v u total
  have gap : Γ ⊢[PRAAx] A ≐ B+monus A B :=
    eq_add_of_le (le_of_lt (prime_rate_gap (Γ := Γ) positive grid endRow p x).andE₂)
  have eq := prime_column_boundary (Γ := Γ) positive grid endRow p x
  have split : Γ ⊢[PRAAx] A*(total+inst2 v N x) ≐
      B*total+(monus A B*total+A*inst2 v N x) :=
    (by ipra_ring : Γ ⊢[PRAAx] A*(total+inst2 v N x) ≐ A*total+A*inst2 v N x).eqTrans
      ((congrAdd (congrMul gap (.eqRefl _)) (.eqRefl _)).eqTrans (by ipra_ring))
  apply add_left_cancel (a := B*total)
  exact split.eqSymm.eqTrans (eq.eqTrans (by ipra_ring))

/-- At order zero the forward-difference charge vanishes entirely. -/
theorem prime_zero_order_boundary (positive : Bool) (grid : Grid) (endRow p : PTm 1) (x : PTm n)
    (hOrder : Γ ⊢[PRAAx] scalarAt grid.order x ≐ zero) :
    let h := primeHinge grid endRow p
    let j := crossing h x
    let N := monus (scalarAt endRow x) j
    let g := primeGeometry positive grid endRow p
    let A := scalarAt g.denominatorBase x
    let B := scalarAt g.numeratorBase x
    let f := weightBody g
    let total := ap2 (sumF (offB (column positive grid endRow p))) N (pairT j x)
    Γ ⊢[PRAAx] monus A B*total+A*inst2 f N x ≐ A*inst2 f zero x := by
  intro h j N g A B f total
  let v := pointwiseProduct (indexPower g) f
  let u := pointwiseProduct (forwardDifference (indexPower g)) f
  have endpoint (i : PTm n) : Γ ⊢[PRAAx] inst2 v i x ≐ inst2 f i x := by
    rw [show v = pointwiseProduct (indexPower g) f from rfl,product_at,power_at]
    exact (congrMul ((congrAp2 powF hOrder (.eqRefl _)).eqTrans (pw_zero _)) (.eqRefl _)).eqTrans (one_mul _)
  have vanishes : Γ ⊢[PRAAx] ap2 (sumF u) N x ≐ zero := by
    apply sum_zero_of_bounded
    refine .allI (.impI ?_)
    let t := Syn.shift x
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
    have order : Δ ⊢[PRAAx] scalarAt g.order t ≐ zero := by
      simpa only [g,primeGeometry,t,Syn.shift,scalar_subst,ConciseIPRA.PTm.subst_zero] using
        (Order.shift_eq hOrder).wk
    rw [show u = pointwiseProduct (forwardDifference (indexPower g)) f from rfl,product_at]
    have diff := (index_power_difference (Γ := Δ) g i t).eqTrans
      ((congrAp2 (sumF tBody) order (.eqRefl _)).eqTrans (sum_zero tBody _))
    exact (congrMul diff (.eqRefl _)).eqTrans (zero_mul _)
  have reduce : Γ ⊢[PRAAx] B*ap2 (sumF u) N x+A*inst2 v zero x ≐ A*inst2 f zero x :=
    (congrAdd ((congrMul (.eqRefl _) vanishes).eqTrans (mul_zero _))
      (congrMul (.eqRefl _) (endpoint zero))).eqTrans (zero_add _)
  exact (congrAdd (.eqRefl _) (congrMul (.eqRefl _) (endpoint N).eqSymm)).eqTrans
    ((prime_column_gap_identity positive grid endRow p x).eqTrans reduce)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeometricMomentBoundary
