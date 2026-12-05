import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogCauchy
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogInduction

/-! Cofinal convergence of the original finite Euler logarithmic moments
from the finite triangular error comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogCofinal

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianDyadicPrefixBounds (subst_capLinear)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_radius_mono)
open GaussianRationalRiemannRefinement (termsDistance subst_termsDistance term_distance_at)
open RetainedMobiusRightStripLower (denominatorLinear)
open RetainedVaryingEulerCutoff (subst_data)
open RetainedVaryingEulerCutoffClock (subst_cutoffClock)
open RetainedVaryingEulerLogRecurrence (factorError subst_factorError jointCutoff jointClock subst_jointCutoff
  subst_jointClock named_cutoff_le_joint named_clock_le_joint)
open RetainedVaryingEulerLogStability (eulerHead eulerHeadBody eulerHeadData subst_eulerHeadData euler_head_at
  lowerError subst_lowerError)
open RetainedVaryingEulerLogInduction (comparison_induction)
open RetainedVaryingEulerLogCauchy (sampleData recurrenceError stepError distance_at_order)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem subst_sampleData {m : ℕ} (σ : Fin n → PTm m) (q o a b u v den floor X p : PTm n) :
    Syn.subst σ (sampleData q o a b u v den floor X p) =
      sampleData (Syn.subst σ q) (Syn.subst σ o) (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ u)
        (Syn.subst σ v) (Syn.subst σ den) (Syn.subst σ floor) (Syn.subst σ X) (Syn.subst σ p) := by
  simp only [sampleData,subst_data,subst_cutoffClock,PTm.subst_add,PTm.subst_num]

private theorem subst_denominator {m : ℕ} (σ : Fin n → PTm m) (b : PTm n) :
    Syn.subst σ (denominatorLinear b) = denominatorLinear (Syn.subst σ b) := by
  simp only [denominatorLinear,subst_capLinear,one,two,PTm.subst_mul,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

private theorem subst_recurrenceError {m : ℕ} (σ : Fin n → PTm m) (b k : PTm n) :
    Syn.subst σ (recurrenceError b k) = recurrenceError (Syn.subst σ b) (Syn.subst σ k) := by
  simp only [recurrenceError,subst_denominator,subst_factorError,PTm.subst_add,PTm.subst_mul,
    PTm.subst_succ,PTm.subst_num,PTm.subst_zero,one,two]

private theorem subst_stepError {m : ℕ} (σ : Fin n → PTm m) (b k A : PTm n) :
    Syn.subst σ (stepError b k A) = stepError (Syn.subst σ b) (Syn.subst σ k) (Syn.subst σ A) := by
  simp only [stepError,subst_recurrenceError,subst_denominator,subst_lowerError,PTm.subst_add,PTm.subst_mul,
    PTm.subst_num,PTm.subst_succ,PTm.subst_zero,one,two]

/-- If the lower-order error is at least one unit, the entire next
error is bounded by that error times the single-unit allowance. -/
private theorem step_error_le (b j A C : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hC : Γ ⊢[PRAAx] le (stepError b j one) C) :
    Γ ⊢[PRAAx] le (stepError b j A) (C*A) := by
  let B := two*recurrenceError b j
  let D := two*denominatorLinear b
  let R := unit j*RawCharacterFractionalLogNameBounds.radius j b
  have h : Γ ⊢[PRAAx] le (B+(D*j)*(R*A)) ((B+(D*j)*R)*A) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add₂ (le_congr (one_mul B) (mul_comm A B) (mul_le_mul_right B hA))
        (le_congr (by ipra_ring) (.eqRefl _) (le_refl ((D*j)*R*A))))
  exact le_trans
    (le_congr (by unfold stepError lowerError R D B; ipra_ring) (.eqRefl _) h)
    (mul_le_mul_right A (le_congr (by unfold stepError lowerError R D B; ipra_ring) (.eqRefl _) hC))

private def allowanceBody : PTm 2 := stepError (var 1) (var 0) one

/-- A bound for every single-unit recurrence error up to order k. -/
def allowance (b k : PTm n) : PTm n :=
  succ (ap2 (sumF allowanceBody) (succ k) b)

private theorem subst_allowance {m : ℕ} (σ : Fin n → PTm m) (b k : PTm n) :
    Syn.subst σ (allowance b k) = allowance (Syn.subst σ b) (Syn.subst σ k) := by
  simp only [allowance,subst_ap2,PTm.subst_succ]

private theorem allowance_bounds (b k j : PTm n) (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] le (stepError b j one) (allowance b k) := by
  have read : inst2 allowanceBody j b = stepError b j one := by
    simp only [allowanceBody,inst2,subst_stepError,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
      PTm.subst_succ,PTm.subst_zero,one]
  have entry := sum_term_le allowanceBody (x := b) (Order.lt_succ_of_le hj)
  exact le_trans (by simpa only [read] using entry) (le_succ_self _)

/-- Compare the original moments through order k at independently
refined cutoffs and clocks. -/
theorem distance_through_orders (s q o a b u v den floor X Y p t k : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hX : Γ ⊢[PRAAx] le (jointCutoff s b k) X)
    (hY : Γ ⊢[PRAAx] le (jointCutoff s b k) Y)
    (hp : Γ ⊢[PRAAx] le (jointClock s X b k) p)
    (ht : Γ ⊢[PRAAx] le (jointClock s Y b k) t)
    (hPrec : Γ ⊢[PRAAx] le (two*denominatorLinear b) (unit s)) :
    let x := sampleData q o a b u v den floor X p
    let y := sampleData q o a b u v den floor Y t
    Γ ⊢[PRAAx] termsDistance eulerHeadBody eulerHeadBody (succ k) (eulerHeadData X p x) (eulerHeadData Y t y)
      (pw (allowance b k) (succ k)) (unit s) := by
  intro x y
  let C := allowance b k
  let E := unit s
  refine comparison_induction eulerHeadBody eulerHeadBody k _ _ C E (Common.one_le_succ _) (unit_positive s) (.allI (.impI (.impI ?_)))
  let sh (w : PTm n) := Syn.shift w
  let j : PTm (n+1) := var 0
  let A := pw (sh C) j
  let I := termsDistance eulerHeadBody eulerHeadBody j (sh (eulerHeadData X p x)) (sh (eulerHeadData Y t y)) A (sh E)
  let Δ := I :: lt j (succ (sh k)) :: Γ.map Fm.shift
  have hj : Δ ⊢[PRAAx] le j (sh k) := Order.le_of_lt_succ Prf.hyp1
  have source : Δ ⊢[PRAAx] RawCharacterFractionalLogName.source (sh q) (sh o) (sh a) (sh b) (sh den) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,RawCharacterFractionalLogName.subst_source] using hs.shift.wk.wk
  have Xcut : Δ ⊢[PRAAx] le (jointCutoff (sh s) (sh b) (sh k)) (sh X) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_jointCutoff] using hX.shift.wk.wk
  have Ycut : Δ ⊢[PRAAx] le (jointCutoff (sh s) (sh b) (sh k)) (sh Y) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_jointCutoff] using hY.shift.wk.wk
  have pClock : Δ ⊢[PRAAx] le (jointClock (sh s) (sh X) (sh b) (sh k)) (sh p) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_jointClock] using hp.shift.wk.wk
  have tClock : Δ ⊢[PRAAx] le (jointClock (sh s) (sh Y) (sh b) (sh k)) (sh t) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_jointClock] using ht.shift.wk.wk
  have inv : Δ ⊢[PRAAx] le (two*denominatorLinear (sh b)) (unit (sh s)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,subst_unit,subst_denominator,two,one,PTm.subst_succ,PTm.subst_zero] using hPrec.shift.wk.wk
  let x' := sampleData (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den) (sh floor) (sh X) (sh p)
  let y' := sampleData (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den) (sh floor) (sh Y) (sh t)
  let left := eulerHeadData (sh X) (sh p) x'
  let right := eulerHeadData (sh Y) (sh t) y'
  have readX : sh (eulerHeadData X p x) = left := by
    simp only [left,x',x,sh,Syn.shift,subst_eulerHeadData,subst_sampleData]
  have readY : sh (eulerHeadData Y t y) = right := by
    simp only [right,y',y,sh,Syn.shift,subst_eulerHeadData,subst_sampleData]
  have readE : sh E = unit (sh s) := by simp only [E,sh,Syn.shift,subst_unit]
  have bound : sh C = allowance (sh b) (sh k) := by simp only [C,sh,Syn.shift,subst_allowance]
  have lowerOrders : Δ ⊢[PRAAx] termsDistance eulerHeadBody eulerHeadBody j left right A (unit (sh s)) := by
    have previous : Δ ⊢[PRAAx] I := Prf.hyp0
    unfold I at previous
    rw [readX,readY,readE] at previous
    exact previous
  have head : Δ ⊢[PRAAx] distanceBounded (eulerHead j (sh X) (sh p) x') (eulerHead j (sh Y) (sh t) y')
      (stepError (sh b) j A) (unit (sh s)) :=
    distance_at_order (sh s) (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den) (sh floor)
      (sh X) (sh Y) (sh p) (sh t) j A source
      (le_trans (named_cutoff_le_joint _ _ _ _ hj) Xcut) (le_trans (named_cutoff_le_joint _ _ _ _ hj) Ycut)
      (le_trans (named_clock_le_joint _ _ _ _ _ hj) pClock) (le_trans (named_clock_le_joint _ _ _ _ _ hj) tClock)
      inv lowerOrders
  have nonzero : Δ ⊢[PRAAx] le one (sh C) := by rw [bound]; exact Common.one_le_succ _
  have cap : Δ ⊢[PRAAx] le (stepError (sh b) j one) (sh C) := by
    rw [bound]
    exact allowance_bounds (sh b) (sh k) j hj
  have growth : Δ ⊢[PRAAx] le (stepError (sh b) j A) (sh C*A) :=
    step_error_le (sh b) j A (sh C) (pw_one_le nonzero j) cap
  have scale : Δ ⊢[PRAAx] sh C*A ≐ pw (sh C) (succ j) :=
    (mul_comm (sh C) A).eqTrans (pw_succ (sh C) j).eqSymm
  have near := distance_radius_mono_same (unit_positive (sh s))
    (le_congr (.eqRefl _) scale growth) head
  have ready : Δ ⊢[PRAAx] distanceBounded (inst2 eulerHeadBody j left) (inst2 eulerHeadBody j right)
      (pw (sh C) (succ j)) (unit (sh s)) :=
    distance_congr (euler_head_at (sh X) (sh p) x' j).eqSymm (euler_head_at (sh Y) (sh t) y' j).eqSymm
      (.eqRefl _) (.eqRefl _) near
  change Δ ⊢[PRAAx] distanceBounded (inst2 eulerHeadBody j (sh (eulerHeadData X p x)))
    (inst2 eulerHeadBody j (sh (eulerHeadData Y t y))) (pw (sh C) (succ j)) (sh E)
  rw [readX,readY,readE]
  exact ready

/-- The common absolute comparison accuracy includes the recurrence's
finite amplification through order k and the inverse denominator floor. -/
def observationIndex (r b k : PTm n) : PTm n :=
  r+binaryLength (pw (allowance b k) (succ k)+two*denominatorLinear b)

theorem subst_observationIndex {m : ℕ} (σ : Fin n → PTm m) (r b k : PTm n) :
    Syn.subst σ (observationIndex r b k) = observationIndex (Syn.subst σ r) (Syn.subst σ b) (Syn.subst σ k) := by
  simp only [observationIndex,GaussianRootSchedule.subst_binaryLength,subst_allowance,subst_denominator,
    PTm.subst_add,PTm.subst_mul,PTm.subst_num,PTm.subst_succ,PTm.subst_zero,subst_ap2,pw,one,two]

/-- Given a requested dyadic radius 2^-r, the computed cutoff and clocks
compare the original finite Euler head at any two later observations. -/
theorem cofinal (r q o a b u v den floor X Y p t k : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hX : Γ ⊢[PRAAx] le (jointCutoff (observationIndex r b k) b k) X)
    (hY : Γ ⊢[PRAAx] le (jointCutoff (observationIndex r b k) b k) Y)
    (hp : Γ ⊢[PRAAx] le (jointClock (observationIndex r b k) X b k) p)
    (ht : Γ ⊢[PRAAx] le (jointClock (observationIndex r b k) Y b k) t) :
    let x := sampleData q o a b u v den floor X p
    let y := sampleData q o a b u v den floor Y t
    Γ ⊢[PRAAx] distanceBounded (eulerHead k X p x) (eulerHead k Y t y) one (unit r) := by
  intro x y
  let B := pw (allowance b k) (succ k)
  let D := two*denominatorLinear b
  let h := binaryLength (B+D)
  let s := observationIndex r b k
  have paid : Γ ⊢[PRAAx] le (B+D) (unit h) := (binary_length_correct _).andE₁
  have units : Γ ⊢[PRAAx] unit s ≐ unit r*unit h := pw_add two r h
  have hPrec : Γ ⊢[PRAAx] le D (unit s) :=
    le_trans (le_add_left _ _) (le_trans paid (GaussianExponentialReference.unit_monotone (le_add_left h r)))
  have orders := distance_through_orders s q o a b u v den floor X Y p t k hs hX hY hp ht hPrec
  have atK := term_distance_at eulerHeadBody eulerHeadBody (succ k) _ _ B (unit s) k orders (le_refl _)
  have dyadic : Γ ⊢[PRAAx] le (B*unit r) (one*unit s) :=
    le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (units.eqSymm.eqTrans (one_mul _).eqSymm))
      (mul_le_mul_right (unit r) (le_trans (le_add_right _ _) paid))
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive s) (unit_positive r) dyadic
    (distance_congr (euler_head_at X p x k) (euler_head_at Y t y k) (.eqRefl _) (.eqRefl _) atK)


end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogCofinal
