import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborShellSampling

/-! A separately counted subset of the square shell suffices.
Its size may vary by class, including zero. We only need a lower
density after weighting by the reciprocal automorphism orders. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborShellSampling

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open SpreadMassOrbit (mass marked marked_at)
open SpreadMassFormula (lower)
open SpreadMassNeighbors (shellScale)
open FinalLevelPiBracket (numerator denominator precision)
open SpreadNeighborMetricProgram (Chart)
open SpreadNeighborMetricProgram.Chart (chains subst_chains subst_root)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def trials (A : Program) (U H Q : PTm 2) (y : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.counts (Syn.shift y)) ⟶
    tests A.base.forms A.params.targets U H (inst1 A.params.forms (Syn.shift y))
      (inst1 A.base.size (Syn.shift y)) (inst2 Q (var 0) (Syn.shift y)) (pairT (var 0) (Syn.shift y)))

def credit (W Q : PTm 2) : PTm 2 := inst2 W (var 0) (var 1)*inst2 Q (var 0) (var 1)

def density (A : Program) (Q : PTm 2) (p i f x D a : PTm n) :=
  let y := pairT (succ i) x
  let N := inst1 A.counts y
  lower (two*mass (credit A.weights Q) N y) (mass A.weights N y*shellScale p i f)
    D f i one two (numerator (precision a)) (denominator (precision a))

theorem credit_at (W Q : PTm 2) (t y : PTm n) :
    inst2 (credit W Q) t y = inst2 W t y*inst2 Q t y := by
  change Syn.subst ![t,y] (credit W Q) = _
  simp only [credit,PTm.subst_mul,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem weighted (K : Chart) (Z : Family) (A : Program) (seed : PTm 1) (U H Q : PTm 2) (i x : PTm n)
    (h : Γ ⊢[PRAAx] K.root Z x) (v : Γ ⊢[PRAAx] chains Z ((K.schedule Z A seed).sized seed) x)
    (hi : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x)) :
    let B := ((K.prepared Z A seed).sized seed).compact
    let y := pairT (succ i) x
    let N := inst1 B.counts y
    (Γ ⊢[PRAAx] trials B U H Q y) →
    (Γ ⊢[PRAAx] le (mass (credit B.weights Q) N y) (mass (marked B.classes) N y)) := by
  intro B y N u
  dsimp only [N,y,mass] at u ⊢
  ipra_sum_lin on (inst1 B.counts (pairT (succ i) x)) [ht] with [h,v,hi] using
    [subst_inst1,subst_chains,subst_root]
  rw [credit_at,marked_at]
  have a := u.allOpen
  simp only [Syn.shift,subst_pairT,PTm.subst_succ] at a
  exact mul_le_mul_left _ (sampled K Z A seed U H _ _ _ _ h v hi ht (a.wk.impE ht))

theorem sufficient (K : Chart) (Z : Family) (A : Program) (seed : PTm 1) (U H Q : PTm 2) (p i f x D a : PTm n)
    (h : Γ ⊢[PRAAx] K.root Z x) (v : Γ ⊢[PRAAx] chains Z ((K.schedule Z A seed).sized seed) x)
    (hi : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x)) :
    let B := ((K.prepared Z A seed).sized seed).compact
    (Γ ⊢[PRAAx] trials B U H Q (pairT (succ i) x)) →
    (Γ ⊢[PRAAx] density B Q p i f x D a) →
    (Γ ⊢[PRAAx] B.shell p i f x D a) := by
  intro B u e
  have c := weighted K Z A seed U H Q i x h v hi u
  exact le_trans e (mul_le_mul_right _ (pw_le_pw (num 4) (mul_le_mul_right _
    (mul_le_mul_right _ (mul_le_mul_right _ (mul_le_mul_left two c))))))

#print axioms weighted
#print axioms sufficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborShellSampling
