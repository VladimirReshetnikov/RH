import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwoRadiusOverlap

/-! The backward accuracy clock and the eight literal neighboring
centers of the finite positive continuation step. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwoRadiusChain

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalMetric (bounded subst_bounded)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle subst_evaluatedCircle)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients subst_canonicalCoefficients)
open PrimeRemainderTwoRadiusPropagation (inputPrecision)
open PrimeRemainderTwoRadiusOverlap
  (stepPrecision subst_stepPrecision middleDisk subst_middleDisk overlap subst_overlap disk_from_two_circles propagate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def clockStep : PTm 4 := stepPrecision (var 2) (var 1)
def clockF : PR 3 := recDef (var 1 : PTm 2) clockStep
def clock (M k j : PTm n) : PTm n := ap3 clockF j M k
ipra_subst clock

theorem clock_zero (M k : PTm n) : Γ ⊢[PRAAx] clock M k zero ≐ k := by
  simpa only [clock,clockF,ap3,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using
    rec_zero_vecCons (Γ := Γ) (var 1 : PTm 2) clockStep ![M,k]

theorem clock_succ (M k j : PTm n) : Γ ⊢[PRAAx] clock M k (succ j) ≐ stepPrecision M (clock M k j) := by
  simpa [clock,clockF,clockStep,ap3,subst_stepPrecision] using
    rec_succ_vecCons (Γ := Γ) (var 1 : PTm 2) clockStep j ![M,k]

def chart (C : PTm 2) (x j : PTm n) : PTm n := inst2 C j x
ipra_subst chart [subst_inst2]

def stepReady (C s : PTm 2) (d x M k j : PTm n) : Fm PTm n :=
  (length (chart C x j) ≐ succ d) ⋏
  canonicalCoefficients (chart C x j) d (succ d) ⋏
  bounded (chart s x j) one two ⋏
  overlap (chart C x (succ j)) (chart C x j) (chart s x j) (clock M k (succ j)) ⋏
  evaluatedCircle (chart C x j) (radiusPoint two one) M one
ipra_subst stepReady [subst_chart,subst_length,subst_canonicalCoefficients,subst_overlap]

def chainRows (C s : PTm 2) (d x M k N : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ stepReady C s (Syn.shift d) (Syn.shift x) (Syn.shift M) (Syn.shift k) (var 0))

private theorem step_ready_at (C s : PTm 2) (d x M k N j : PTm n)
    (h : Γ ⊢[PRAAx] chainRows C s d x M k N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] stepReady C s d x M k j := by
  ipra_elim h at j with [hj] using [chainRows,subst_stepReady]

private theorem scheduled_step (C s : PTm 2) (d x M k j : PTm n)
    (h : Γ ⊢[PRAAx] stepReady C s d x M k j)
    (prior : Γ ⊢[PRAAx] middleDisk (chart C x (succ j)) (clock M k (succ j))) :
    Γ ⊢[PRAAx] middleDisk (chart C x j) (clock M k j) := by
  let P := chart C x (succ j)
  let Q := chart C x j
  let S := chart s x j
  let i := clock M k j
  let e := clock_succ (Γ := Γ) M k j
  have prev : Γ ⊢[PRAAx] middleDisk P (stepPrecision M i) := by
    ipra_eqSubst (middleDisk (Syn.shift P) (var 0)) using e, prior [subst_middleDisk,P,i]
  have source := h.andE₂.andE₂.andE₂.andE₁
  have agree : Γ ⊢[PRAAx] overlap P Q S (stepPrecision M i) := by
    ipra_eqSubst (overlap (Syn.shift P) (Syn.shift Q) (Syn.shift S) (var 0)) using e, source [subst_overlap,P,Q,S,i]
  exact propagate P Q S d M i h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁ prev agree h.andE₂.andE₂.andE₂.andE₂

/-- A fixed number of neighboring rational disks can be unrolled in
the derivation. The requested precisions use the primitive-recursive
backward clock at each numerical chart index. -/
theorem fixed_chain (C s : PTm 2) (d x M k N : PTm n) (m : ℕ)
    (hm : Γ ⊢[PRAAx] le (num m) N)
    (rows : Γ ⊢[PRAAx] chainRows C s d x M k N)
    (start : Γ ⊢[PRAAx] middleDisk (chart C x (num m)) (clock M k (num m))) :
    Γ ⊢[PRAAx] middleDisk (chart C x zero) k := by
  induction m with
  | zero =>
    change Γ ⊢[PRAAx] middleDisk (chart C x zero) (clock M k zero) at start
    have e := clock_zero (Γ := Γ) M k
    ipra_eqSubst (middleDisk (Syn.shift (chart C x zero)) (var 0)) using e, start [subst_middleDisk]
  | succ m ih =>
    have live : Γ ⊢[PRAAx] lt (num m) N := hm
    have row := step_ready_at C s d x M k N (num m) rows live
    exact ih (le_of_lt live) (scheduled_step C s d x M k (num m) row start)

/-- Eight overlaps and one enlargement at the initial center give
the final closed middle-disk accuracy of the positive finite step. -/
theorem eight_shifts (C s : PTm 2) (d x M k : PTm n)
    (rows : Γ ⊢[PRAAx] chainRows C s d x M k (num 8))
    (h0 : Γ ⊢[PRAAx] length (chart C x (num 8)) ≐ succ d)
    (can0 : Γ ⊢[PRAAx] canonicalCoefficients (chart C x (num 8)) d (succ d))
    (inner : Γ ⊢[PRAAx] evaluatedCircle (chart C x (num 8)) (radiusPoint one two) one
      (unit (inputPrecision M (clock M k (num 8)))))
    (outer : Γ ⊢[PRAAx] evaluatedCircle (chart C x (num 8)) (radiusPoint two one) M one) :
    Γ ⊢[PRAAx] middleDisk (chart C x zero) k :=
  fixed_chain C s d x M k (num 8) 8 (le_refl _) rows
    (disk_from_two_circles (chart C x (num 8)) d M (clock M k (num 8)) h0 can0 inner outer)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwoRadiusChain
