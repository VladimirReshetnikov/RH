import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitTensor

/-! Place programs of a single copy of the ordinary order. Use the integral-basis interface so that the trace tests can be consumed without changing the local membership formulas. -/

set_option autoImplicit false
set_option maxHeartbeats 245000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open Totient (phi)
open SpreadNeighborLinear (contract contract_at summand summand_at)
open SpreadNeighborMatrix (transpose transpose_at)
open SpreadNeighborIntegralBasis (Basis shape data subst_data)
open SpreadNeighborTraceTable (gram address subst_address)
open SpreadNeighborTraceProducts (agrees row subst_agrees)
open SpreadNeighborIntegralResidue (holds subst_holds)
variable (P Q : PTm 1)

def plusAt (p q t i : PTm n) :=
  pw (alpha p q) (quo i (phi q)) * forward p q t (rem i (phi q))

def minusAt (p q t i : PTm n) :=
  pw (beta p q) (quo i (phi q)) * backward p q t (rem i (phi q))

ipra_subst plusAt [subst_alpha,subst_forward,phi]
ipra_subst minusAt [subst_beta,subst_backward,phi]

def first : PTm 2 :=
  let u := sndT (var 1)
  plusAt (inst1 P (sndT u)) (inst1 Q (sndT u)) (fstT u) (var 0)

def second : PTm 2 :=
  let u := sndT (var 1)
  minusAt (inst1 P (sndT u)) (inst1 Q (sndT u)) (fstT u) (var 0)

def basis : Basis := ⟨width Q, P*P, first P Q, second P Q⟩

theorem basis_shape (y : PTm n) :
    Γ ⊢[PRAAx] shape (basis P Q) (width (inst1 Q y)) (inst1 P y*inst1 P y) y := by
  simp only [shape,basis,inst1,subst_width,PTm.subst_mul]
  exact .andI (.eqRefl _) (.eqRefl _)

theorem first_at (y t i : PTm n) :
    Γ ⊢[PRAAx] inst2 (first P Q) i (pairT zero (pairT t y)) ≐
      plusAt (inst1 P y) (inst1 Q y) t i := by
  ipra_eval [first,subst_plusAt,subst_inst1]

theorem second_at (y t i : PTm n) :
    Γ ⊢[PRAAx] inst2 (second P Q) i (pairT zero (pairT t y)) ≐
      minusAt (inst1 P y) (inst1 Q y) t i := by
  ipra_eval [second,subst_minusAt,subst_inst1]

theorem single (U V : PTm 2) (y t i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (contract (transpose U) V) i (address zero t j y) ≐
      inst2 U j (pairT zero (pairT t y))*inst2 V i (pairT zero (pairT t y)) := by
  unfold address
  ipra_rw [contract_at,sum_succ',sum_zero,zero_add,summand_at,transpose_at]

theorem pair_at (y t i j : PTm n) :
    let p := inst1 P y
    let q := inst1 Q y
    Γ ⊢[PRAAx] inst2 (SpreadNeighborTraceTable.block (basis P Q)) i
      (pairT t (pairT zero (pairT j y))) ≐
      plusAt p q t i * minusAt p q t j + plusAt p q t j * minusAt p q t i := by
  refine (SpreadNeighborTraceTable.block_at _ _ _ _ _ _).eqTrans ?_
  simp only [basis]
  ipra_rw [single,single,first_at,first_at,second_at,second_at]
  ipra_ring

#print axioms basis_shape
#print axioms pair_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
