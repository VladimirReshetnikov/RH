import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovPerturb

/-! Evaluate a displaced covector on one test vector. For the
Krylov choice the test is X^j v, the ith added row is w₀ X^(L−i),
and its evaluation is the moment c_(L−i+j). -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowValues (A v c : PTm 2) (p N L j z M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    rem (dot A v (Syn.shift N) (pairT (var 0) (Syn.shift z)) (pairT (Syn.shift j) (Syn.shift z)))
      (Syn.shift p) ≐
    rem (inst2 c (monus (Syn.shift L) (var 0)+Syn.shift j) (Syn.shift z)) (Syn.shift p))

ipra_subst rowValues [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]

theorem evaluate (w A b v c : PTm 2) (p N L j z x M : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] rowValues A v c p N L j z M) :
    Γ ⊢[PRAAx] rem (dot (shiftRow w A b) v N (state M z x) (pairT j z)) p ≐
      rem (dot w v N x (pairT j z) + probeSum c b L j z x M) p := by
  ipra_induct_upto M using [subst_dot,subst_state,subst_probeSum]
  · unfold probeSum
    ipra_rw [initial, sum_zero, add_zero] using [subst_dot,subst_state,subst_args]
  · ipra_step [ih,hi] with [hp] using [subst_dot,subst_state,subst_probeSum]
    ipra_scope i sh Δ shifting [p,N,L,j,z,x]
    have row := h.allOpen.wk2.impE hi
    have e := rem_add_congr (Common.pos_of_two_le hp) ih
      (rem_mul_congr (Common.pos_of_two_le hp) row (.eqRefl (rem (inst2 b i x') p')))
    refine (congrAp2 remF (step w A b v i N' z' x' (pairT j' z')) (.eqRefl _)).eqTrans
      (e.eqTrans (congrAp2 remF ?_ (.eqRefl _)))
    refine (add_assoc _ _ _).eqTrans (congrAdd (.eqRefl _) (Prf.eqSymm ?_))
    exact (sum_succ' _ _ _).eqTrans (congrAdd (.eqRefl _) (body_at _ _ _ _ _ _ _))

#print axioms evaluate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
