import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussDyadic

/-! Use the same common denominator for radial cancellation,
constant phases and the stationary rank calculation. A discarded
frequency still has zero loss, including at scale zero. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

def affordable (A : System) (K E : PTm 1) (x : PTm n) :=
  le (pw (inst1 A.q x) (inst1 A.f x+num 3) *
    loss (A.chosen K E).Z (inst1 (A.chosen K E).volume x) x)
    (common (inst1 K x) (inst1 A.f x) (num 11) (inst1 A.d x))

theorem four (A : System) (K E : PTm 1) (x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (cut : Γ ⊢[PRAAx] le (inst1 A.q x) (succ (inst1 K x)))
    (h : Γ ⊢[PRAAx] le one (inst1 (A.chosenScale K E) x) ⟶
      le (loss (A.chosen K E).Z (A.size x) x) (A.size x*num 4)) :
    Γ ⊢[PRAAx] A.affordable K E x := by
  unfold affordable
  ipra_rcases eq_or_ne (inst1 E x) one as hit | miss with [hq,cut,h]
  · have w : (inst1 E x ≐ one) :: Γ ⊢[PRAAx] le one (inst1 (A.chosenScale K E) x) := by
      rw [chosen_at]
      exact le_congr (.eqRefl _) ((congrMul (eqb_of_eq hit) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
        (scale_positive _ _ _ _ (le_trans Common.one_le_two hq) cut)
    have volume : inst1 (A.chosen K E).volume x = A.size x := by
      simp only [chosen,sampled,model,shiftedModel,complete,inst1,subst_ap2,size]
    rw [volume]
    exact pay_four _ _ _ _ _ hq cut (h.impE w)
  · ipra_rw [A.omitted K E _ x miss,mul_zero] using [subst_loss]
    exact zero_le _

theorem affordable_direct (A : System) (K E : PTm 1) (h x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (cut : Γ ⊢[PRAAx] le (inst1 A.q x) (succ (inst1 K x)))
    (rad : Γ ⊢[PRAAx] A.radical h x)
    (nz : Γ ⊢[PRAAx] le one (rem (A.response h x) (inst1 A.q x))) :
    Γ ⊢[PRAAx] A.affordable K E x :=
  A.four K E x hq cut (.impI (A.direct _ _ _ hq.wk Prf.hyp0 rad.wk nz.wk))

theorem affordable_flat (A : System) (K E : PTm 1) (w x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (cut : Γ ⊢[PRAAx] le (inst1 A.q x) (succ (inst1 K x)))
    (all : Γ ⊢[PRAAx] A.flat x) (s : Γ ⊢[PRAAx] A.seed w x) :
    Γ ⊢[PRAAx] A.affordable K E x :=
  A.four K E x hq cut (.impI (A.flat_loss _ _ _ hq.wk Prf.hyp0 all.wk s.wk))

#print axioms affordable_direct

#print axioms affordable_flat

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.System
