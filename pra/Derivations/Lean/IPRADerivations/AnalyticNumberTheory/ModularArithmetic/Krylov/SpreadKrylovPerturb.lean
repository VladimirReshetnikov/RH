import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovRecover
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModArith

/-! Add the probe rows to the covector, with the digits as
coefficients. The formulas here are exact before reduction
modulo the prime. The common data z specify the rows and x
specifies the original covector and the digits. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mixed (w v : PTm 2) : PTm 2 :=
  inst2 w (var 0) (fstT (var 1))*inst2 v (var 0) (sndT (var 1))

def dot (w v : PTm 2) (N x z : PTm n) :=
  ap2 (sumF (mixed w v)) N (pairT x z)

def increment (A b : PTm 2) : PTm 2 :=
  let u := sndT (var 1)
  inst2 A (fstT (var 1)) (pairT (var 0) (fstT u))*inst2 b (var 0) (sndT u)

def shiftRow (w A b : PTm 2) : PTm 2 :=
  let u := sndT (var 1)
  inst2 w (var 0) (sndT u) + ap2 (sumF (increment A b)) (fstT (var 1)) (pairT (var 0) u)

def state (M z x : PTm n) := pairT M (pairT z x)

ipra_subst dot
ipra_subst state

theorem mixed_at (w v : PTm 2) (j x z : PTm n) :
    Γ ⊢[PRAAx] inst2 (mixed w v) j (pairT x z) ≐ inst2 w j x*inst2 v j z := by
  ipra_eval [mixed]
  exact congrMul (congrInst2 _ (.eqRefl _) (fst_pair _ _)) (congrInst2 _ (.eqRefl _) (snd_pair _ _))

theorem increment_at (A b : PTm 2) (j i z x : PTm n) :
    Γ ⊢[PRAAx] inst2 (increment A b) i (state j z x) ≐
      inst2 A j (pairT i z)*inst2 b i x := by
  unfold state
  ipra_eval [increment]
  refine congrMul (congrInst2 A ?_ ?_) (congrInst2 b (.eqRefl _) ?_) <;> ipra_pair_simp

theorem shift_at (w A b : PTm 2) (j M z x : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftRow w A b) j (state M z x) ≐
      inst2 w j x + ap2 (sumF (increment A b)) M (state j z x) := by
  unfold state
  ipra_eval [shiftRow]
  refine congrAdd (congrInst2 w (.eqRefl _) ?_) ?_ <;> ipra_pair_simp

theorem initial (w A b v : PTm 2) (N z x u : PTm n) :
    Γ ⊢[PRAAx] dot (shiftRow w A b) v N (state zero z x) u ≐ dot w v N x u := by
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_state]
  ipra_rw [mixed_at, mixed_at w, shift_at, sum_zero, add_zero] using [subst_inst2]

theorem step (w A b v : PTm 2) (M N z x u : PTm n) :
    Γ ⊢[PRAAx] dot (shiftRow w A b) v N (state (succ M) z x) u ≐
      dot (shiftRow w A b) v N (state M z x) u + dot A v N (pairT M z) u * inst2 b M x := by
  unfold dot
  ipra_sum_lin on N [hi] using [subst_state]
  ipra_rw [mixed_at, mixed_at, mixed_at A,
    shift_at, shift_at, sum_succ', increment_at] using [subst_inst2,subst_state]
  ipra_ring

#print axioms step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
