import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDoubleStep

/-! Arbitrarily many doublings can be undone by quantifier-free induction on the finite reciprocal tests. The height and the number of doublings are both internal terms. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDoubleDescent

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianNameReciprocal (apart subst_apart)
open GaussianNamedApartnessTransport (transport)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma)
open TerminalVacuumJacobiSigmaChartModulus (subst_sigma)
open TerminalVacuumJacobiSigmaSignedCongr (sigma_congr)
open TerminalVacuumJacobiSigmaDoubleApart (descend)
open TerminalVacuumJacobiSigmaDoubleClock (times subst_times clock subst_clock start next_clock)
open TerminalVacuumJacobiSigmaDoubleStep (test subst_test begin_test next_test)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def invariant (B d H T k i : PTm n) (a b : ZT n) :=
  le i T ⟶ test B d H T k i a b
ipra_subst invariant

private theorem advance (B d H T k i : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] invariant B d H T k i a b) :
    Γ ⊢[PRAAx] invariant B d H T k (succ i) a b :=
  .impI (next_test B d H T k i a b hB.wk hd.wk
    (Prf.impE h.wk (le_trans (le_succ_self _) Prf.hyp0)) Prf.hyp0)

theorem iterate (B d H T k i : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] apart sigmaF k (sigma B d H (times T a) (times T b))) :
    Γ ⊢[PRAAx] invariant B d H T k i a b := by
  ipra_induct i (⟨le_QF _ _,le_QF _ _⟩) using [subst_invariant]
  · exact .impI (begin_test B d H T k a b hB hd h).wk
  · ipra_step [ih] with [hB,hd]
    exact advance _ _ _ _ _ (var 0) _ _ hB hd ih

def height (B d H T k : PTm n) (a b : ZT n) := succ (clock B d H T k T a b)
ipra_subst height

theorem descend (B d H T k : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] apart sigmaF k (sigma B d H (times T a) (times T b))) :
    Γ ⊢[PRAAx] apart sigmaF (height B d H T k a b) (sigma B d H a b) := by
  have r := Prf.impE (iterate B d H T k T a b hB hd h) (le_refl T)
  exact transport _ _ _ _ _ r (sigma_congr B d H _ _ a b hB hd
    (TerminalVacuumJacobiSigmaDoubleStep.last T a) (TerminalVacuumJacobiSigmaDoubleStep.last T b))

def law (B d H T k : PTm n) (a b : ZT n) :=
  (le one B ⋏ le (num 5) d) ⟶ apart sigmaF k (sigma B d H (times T a) (times T b)) ⟶
    apart sigmaF (height B d H T k a b) (sigma B d H a b)

theorem result (B d H T k : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] law B d H T k a b :=
  .impI (.impI (descend B d H T k a b Prf.hyp1.andE₁ Prf.hyp1.andE₂ Prf.hyp0))

theorem descent_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (law (var 0) (var 1) (var 2) (var 3) (var 4) ⟨var 5,var 6⟩ ⟨var 7,var 8⟩) :=
  closeUniv 9 (result _ _ _ _ _ _ _)

#print axioms iterate
#print axioms descend
#print axioms result
#print axioms descent_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDoubleDescent
