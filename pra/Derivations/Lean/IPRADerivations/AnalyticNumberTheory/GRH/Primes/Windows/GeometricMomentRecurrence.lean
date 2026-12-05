import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.GeometricMomentBoundary

/-! Rewrite the finite forward-difference charge as a binomial-weighted
sum of lower moments of the same geometric suffix. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeometricMomentRecurrence

open_ipra
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (tBody inst2_t congrBinom congrPw)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderGeometricHinge (primeHinge crossing)
open GeometricMomentBoundary (Geometry weightBody indexPower exponentAt pointwiseProduct forwardDifference
  primeGeometry column index_power_difference prime_column_gap_identity)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt f x) = scalarAt f (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem subst_exponent {m : ℕ} (σ : Fin n → PTm m) (g : Geometry) (i x : PTm n) :
    Syn.subst σ (exponentAt g i x) = exponentAt g (Syn.subst σ i) (Syn.subst σ x) := by
  simp only [exponentAt,PTm.subst_add,subst_scalarAt]

private theorem congrScalar (f : PTm 1) {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] scalarAt f x ≐ scalarAt f y :=
  Prf.eqCongr f (fun _ => h)

private theorem congrExponent (g : Geometry) {i j x y : PTm n}
    (hi : Γ ⊢[PRAAx] i ≐ j) (hx : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] exponentAt g i x ≐ exponentAt g j y :=
  congrAdd (congrScalar g.start hx) hi

/-- Rows are suffix indices and columns are lower powers. -/
def lowerPowerMatrix (g : Geometry) : PTm 3 :=
  let i := var 0
  let k := var 1
  let x := var 2
  binom (scalarAt g.order x) k*pw (exponentAt g i x) k*inst2 (weightBody g) i x

private theorem matrix_at (g : Geometry) (i k x : PTm n) :
    inst3 (lowerPowerMatrix g) i k x =
      binom (scalarAt g.order x) k*pw (exponentAt g i x) k*inst2 (weightBody g) i x := by
  simp [lowerPowerMatrix,inst3,subst_scalarAt,subst_exponent]

/-- The case of variable numerical order, carried in the first component
of the parameter. -/
def powerBody (g : Geometry) : PTm 2 :=
  let i := var 0
  let z := var 1
  pw (exponentAt g i (sndT z)) (fstT z)*inst2 (weightBody g) i (sndT z)

private theorem power_at (g : Geometry) (i z : PTm n) :
    inst2 (powerBody g) i z = pw (exponentAt g i (sndT z)) (fstT z)*inst2 (weightBody g) i (sndT z) := by
  change Syn.subst ![i,z] (powerBody g) = _
  simp only [powerBody,PTm.subst_mul,subst_ap2,subst_exponent,subst_sndT,subst_fstT,subst_inst2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

/-- One cleared moment at the specified numerical order. -/
def momentAt (g : Geometry) (N k x : PTm n) : PTm n :=
  ap2 (sumF (powerBody g)) N (pairT k x)

private theorem row_charge (g : Geometry) (i x : PTm n) :
    let m := scalarAt g.order x
    Γ ⊢[PRAAx] inst2 (oB (lowerPowerMatrix g)) i (pairT m x) ≐
      inst2 (pointwiseProduct (forwardDifference (indexPower g)) (weightBody g)) i x := by
  intro m
  let a := lowerPowerMatrix g
  let j := exponentAt g i x
  let w := inst2 (weightBody g) i x
  refine (oB_at a i m x).eqTrans ?_
  have scale := sum_scale_bounded (Γ := Γ) (rowB a) tBody m w (pairT m j) (pairT i x)
    (.allI (.impI (by
      let t := Syn.shift x
      let I := Syn.shift i
      let M := Syn.shift m
      let J := Syn.shift j
      let k : PTm (n+1) := var 0
      let Δ := lt k (Syn.shift m) :: Γ.map Fm.shift
      have pairI : Syn.shift (pairT i x) = pairT I t := by simp only [I,t,Syn.shift,subst_pairT]
      have pairJ : Syn.shift (pairT m j) = pairT M J := by simp only [M,J,Syn.shift,subst_pairT]
      have shiftW : Syn.shift w = inst2 (weightBody g) I t := subst_inst2 _ _ _ _
      have readM : M = scalarAt g.order t := subst_scalarAt _ _ _
      have readJ : J = exponentAt g I t := subst_exponent _ _ _ _
      rw [pairI,pairJ,shiftW,inst2_rowB,matrix_at,inst2_t,readM,readJ]
      have leftBinom : Δ ⊢[PRAAx] binom (scalarAt g.order (sndT (pairT I t))) k ≐
          binom (scalarAt g.order t) k := congrBinom (congrScalar g.order (snd_pair _ _)) (.eqRefl _)
      have rightBinom : Δ ⊢[PRAAx] binom (fstT (pairT (scalarAt g.order t) (exponentAt g I t))) k ≐
          binom (scalarAt g.order t) k := congrBinom (fst_pair _ _) (.eqRefl _)
      have leftPower : Δ ⊢[PRAAx] pw (exponentAt g (fstT (pairT I t)) (sndT (pairT I t))) k ≐
          pw (exponentAt g I t) k :=
        congrPw (congrExponent g (fst_pair _ _) (snd_pair _ _)) (.eqRefl _)
      have rightPower : Δ ⊢[PRAAx] pw (sndT (pairT (scalarAt g.order t) (exponentAt g I t))) k ≐
          pw (exponentAt g I t) k := congrPw (snd_pair _ _) (.eqRefl _)
      have readW := congrInst2 (weightBody g) (Γ := Δ) (fst_pair I t) (snd_pair I t)
      exact (congrMul (congrMul leftBinom leftPower) readW).eqTrans
        ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) (congrMul rightBinom rightPower).eqSymm)))))
  exact scale.eqTrans ((mul_comm _ _).eqTrans (by
    rw [show inst2 (pointwiseProduct (forwardDifference (indexPower g)) (weightBody g)) i x =
      inst2 (forwardDifference (indexPower g)) i x*w from by simp only [pointwiseProduct,inst2,PTm.subst_mul,w]]
    exact congrMul (index_power_difference g i x).eqSymm (.eqRefl _)))

/-- Each column is one lower moment scaled by its binomial coefficient. -/
theorem column_moment (g : Geometry) (k N x : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (lowerPowerMatrix g)) k (pairT N x) ≐
      binom (scalarAt g.order x) k*momentAt g N k x := by
  let a := lowerPowerMatrix g
  refine (pB_at a k N x).eqTrans ?_
  apply sum_scale_bounded (colB a) (powerBody g) N _ (pairT k x) (pairT k x)
  refine .allI (.impI ?_)
  let t := Syn.shift x
  let K := Syn.shift k
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
  have pairK : Syn.shift (pairT k x) = pairT K t := by simp only [K,t,Syn.shift,subst_pairT]
  have shiftCoeff : Syn.shift (binom (scalarAt g.order x) k) = binom (scalarAt g.order t) K := by
    simp [K,t,Syn.shift,subst_scalarAt]
  rw [pairK,shiftCoeff,inst2_colB,matrix_at,power_at]
  have coeff : Δ ⊢[PRAAx] binom (scalarAt g.order (sndT (pairT K t))) (fstT (pairT K t)) ≐
      binom (scalarAt g.order t) K := congrBinom (congrScalar g.order (snd_pair _ _)) (fst_pair _ _)
  exact (congrMul (congrMul coeff (.eqRefl _)) (.eqRefl _)).eqTrans (mul_assoc _ _ _)

/-- Exchange the suffix-index sum and the lower-order sum, preserving
the finite terminal horizon in each column. -/
theorem forward_charge_as_lower_moments (g : Geometry) (N x : PTm n) :
    let m := scalarAt g.order x
    let u := pointwiseProduct (forwardDifference (indexPower g)) (weightBody g)
    Γ ⊢[PRAAx] ap2 (sumF u) N x ≐
      ap2 (sumF (pB (lowerPowerMatrix g))) m (pairT N x) := by
  intro m u
  let a := lowerPowerMatrix g
  have rows := sum_congr_bounded (Γ := Γ) (oB a) u (pairT m x) x N
    (.allI (.impI (by
      let t := Syn.shift x
      have read : Syn.shift (pairT m x) = pairT (scalarAt g.order t) t := by
        simp only [m,t,Syn.shift,subst_pairT,subst_scalarAt]
      rw [read]
      exact row_charge g (var 0) t)))
  exact rows.eqSymm.eqTrans (fubini a N m x)

/-- The literal two prime suffixes obey a triangular recurrence. Every
term in the charge is a lower moment with the same geometric data. -/
theorem prime_column_recurrence (positive : Bool) (grid : Grid) (endRow p : PTm 1) (x : PTm n) :
    let h := primeHinge grid endRow p
    let j := crossing h x
    let N := monus (scalarAt endRow x) j
    let g := primeGeometry positive grid endRow p
    let A := scalarAt g.denominatorBase x
    let B := scalarAt g.numeratorBase x
    let v := pointwiseProduct (indexPower g) (weightBody g)
    let total := ap2 (sumF (offB (column positive grid endRow p))) N (pairT j x)
    let low := ap2 (sumF (pB (lowerPowerMatrix g))) (scalarAt grid.order x) (pairT N x)
    Γ ⊢[PRAAx] monus A B*total+A*inst2 v N x ≐ B*low+A*inst2 v zero x := by
  intro h j N g A B v total low
  exact (prime_column_gap_identity positive grid endRow p x).eqTrans
    (congrAdd (congrMul (.eqRefl _) (forward_charge_as_lower_moments g N x)) (.eqRefl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeometricMomentRecurrence
