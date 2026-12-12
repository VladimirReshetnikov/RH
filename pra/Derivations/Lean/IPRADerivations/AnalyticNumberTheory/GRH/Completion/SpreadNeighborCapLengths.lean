import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCapRecursion

/-! Identify the recursive slot count with the product used by
the existing program. The product stops just before the current
rank, so its charges can be paid at every live slot. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem sweep_next (A : Program) (W : PTm 2) (seed : PTm 1) {j x : PTm n}
    (h : Γ ⊢[PRAAx] lt j (inst1 A.height x)) :
    let B := A.funded W seed
    (Γ ⊢[PRAAx] A.sweep W seed j x ≐ inst1 seed x * ap2 (prodF B.stride) j x) →
    (Γ ⊢[PRAAx] A.sweep W seed (succ j) x ≐ inst1 seed x * ap2 (prodF B.stride) (succ j) x) := by
  intro B ih
  have z : Γ ⊢[PRAAx] inst2 B.stride j x ≐
      A.allowance W (A.sweep W seed j x) (pairT (A.depth j x) x) := by
    rw [stride_at]
    exact A.allowance_at W seed h
  refine (A.sweep_step W seed j x).eqTrans ((congrMul ih z.eqSymm).eqTrans ?_)
  ipra_rw [prod_succ]
  unfold inst2
  ipra_ring

theorem sweep_product (A : Program) (W : PTm 2) (seed : PTm 1) (j x : PTm n)
    (h : Γ ⊢[PRAAx] le j (inst1 A.height x)) :
    Γ ⊢[PRAAx] A.sweep W seed j x ≐ inst1 seed x * ap2 (prodF (A.funded W seed).stride) j x := by
  ipra_induct_upto j (trivial) using [subst_sweep,subst_inst1]
  · ipra_rw [prod_zero,Common.mul_one_right]
    exact A.sweep_zero W seed x
  · ipra_step [ih,ht] with [h] using [subst_sweep,subst_inst1]
    exact sweep_next A W seed (le_trans ht h) ih

theorem raw_count (A : Program) (W : PTm 2) (seed : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] inst1 ((A.funded W seed).sized seed).counts (pairT i x) ≐
      A.rawCount W seed i x :=
  (count_sized _ _ _ _).eqTrans
    (A.sweep_product W seed (A.depth i x) x (Common.monus_le_self _ _)).eqSymm

theorem limit_exact (A : Program) (W : PTm 2) (seed : PTm 1) (i x : PTm n) :
    let B := (A.funded W seed).sized seed
    let y := pairT i x
    Γ ⊢[PRAAx] inst1 B.params.limit y ≐ A.cap W (inst1 B.counts y) y := by
  intro B y
  refine (A.limit_at_rank W seed i x).eqTrans ?_
  unfold y B
  ipra_rw [A.raw_count W seed i x] using [subst_cap]

theorem charge_paid (A : Program) (W : PTm 2) (seed : PTm 1) (t i x : PTm n) :
    let B := (A.funded W seed).sized seed
    let y := pairT i x
    (Γ ⊢[PRAAx] lt t (inst1 B.counts y)) →
    (Γ ⊢[PRAAx] le (inst1 A.params.limit y + inst2 W t y) (inst1 B.params.limit y)) := by
  intro B y ht
  have h := term_le_sum W (x := y) ht
  apply le_congr (.eqRefl _) (A.limit_exact W seed i x).eqSymm
  unfold cap
  ipra_le sl h

#print axioms raw_count
#print axioms charge_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
