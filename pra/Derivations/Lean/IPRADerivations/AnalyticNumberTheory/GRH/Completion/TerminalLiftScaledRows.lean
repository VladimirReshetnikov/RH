import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftQuoted

/-! Convert nonnegative diagram numerators to integer row allowances
at the price scale J. One unit is used for rounding the quotient up,
one for the exponential ceiling. The constant term is twice x^50
because we estimate squared energy. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftScaledRows

open_ipra exports
open TerminalLiftKernel.Program (withRates)
open TerminalLiftSigned

variable {n : ℕ} {Γ : List (Fm PTm n)}

def extra (X J : PTm n) := two*pw X (num 50)*J+two
def input (X J D y : PTm n) := pairT (pairT X J) (pairT D y)
def cost (f : PTm 2) (i X J D y : PTm n) := extra X J+quo (J*inst2 f i y) D
def body (f : PTm 2) : PTm 2 :=
  let l := fstT (var 1)
  let r := sndT (var 1)
  cost f (var 0) (fstT l) (sndT l) (fstT r) (sndT r)

ipra_subst extra
ipra_subst input
ipra_subst cost

theorem read (f : PTm 2) (i X J D y : PTm n) :
    Γ ⊢[PRAAx] inst2 (body f) i (input X J D y) ≐ cost f i X J D y := by
  have l := fst_pair (Γ := Γ) (pairT X J) (pairT D y)
  have r := snd_pair (Γ := Γ) (pairT X J) (pairT D y)
  ipra_congr (cost f (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl i,l.fstE,l.sndE,r.fstE,r.sndE] using [body,input,inst2,subst_cost]

theorem above (f : PTm 2) (i X J D y : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (J*(inst2 f i y+D*(two*pw X (num 50)))+D)
      (D*inst2 (body f) i (input X J D y)) := by
  ipra_rw [read f i X J D y]
  have e : Γ ⊢[PRAAx] lt (J*inst2 f i y) (D*succ (quo (J*inst2 f i y) D)) :=
    Division.lt_mul_succ_quo (Common.pos_of_one_le hd)
  ipra_le! with [le_of_lt e] using [cost,extra]

def fits (f : PTm 2) (k X J D y : PTm n) :=
  le (D*ap2 (sumF (body f)) k (input X J D y))
    (J*ap2 (sumF f) k y+D*k*extra X J)

ipra_subst fits

private theorem next_bound (f : PTm 2) (k X J D y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (ih : Γ ⊢[PRAAx] fits f k X J D y) :
    Γ ⊢[PRAAx] fits f (succ k) X J D y := by
  have bound : Γ ⊢[PRAAx] le (D*quo (J*inst2 f k y) D) (J*inst2 f k y) :=
    Division.mul_quo_le (Common.pos_of_one_le hd)
  unfold fits at ih ⊢
  ipra_rw [sum_succ' (body f) k (input X J D y),sum_succ' f k y,read f k X J D y]
  ipra_le! with [ih,bound] using [cost]

theorem sum_bound (f : PTm 2) (k X J D y : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] fits f k X J D y := by
  ipra_induct_upto k (le_QF _ _) using [subst_fits]
  · unfold fits
    ipra_rw [sum_zero (body f) (input X J D y),sum_zero f y]
    ipra_le!
  · ipra_step [ih,hk] with [hd] using [subst_fits]
    exact next_bound f _ _ _ _ _ hd ih

#print axioms above
#print axioms sum_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftScaledRows
