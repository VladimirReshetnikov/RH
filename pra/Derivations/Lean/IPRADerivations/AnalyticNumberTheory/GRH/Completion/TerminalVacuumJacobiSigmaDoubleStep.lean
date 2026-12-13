import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDoubleClock
import IPRADerivations.Analysis.Names.Rates.Order.GaussianNamedApartnessTransport

/-! Each stage of the descending recurrence tests an actual rational sample of the signed sigma name. Signed presentations are changed by the mixed-clock transport theorem. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDoubleStep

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def test (B d H T k i : PTm n) (a b : ZT n) :=
  apart sigmaF (clock B d H T k i a b) (sigma B d H (times (monus T i) a) (times (monus T i) b))

ipra_subst test

theorem change_clock {j k x : PTm n} (h : Γ ⊢[PRAAx] j ≐ k)
    (ok : Γ ⊢[PRAAx] apart sigmaF j x) : Γ ⊢[PRAAx] apart sigmaF k x := by
  ipra_eqSubsts (apart sigmaF (var 0) (var 1) : Fm PTm 2) with [h,.eqRefl x] from ok

private theorem initial (T : PTm n) (a : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (times T a) (times (monus T zero) a) := by
  have h : Γ ⊢[PRAAx] unit T ≐ unit (monus T zero) :=
    congrAp2 powF (monus_zero _).eqSymm (.eqRefl two)
  ipra_lc [times] ZT.toZ Γ a * natEq h

theorem begin_test (B d H T k : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] apart sigmaF k (sigma B d H (times T a) (times T b))) :
    Γ ⊢[PRAAx] test B d H T k zero a b :=
  change_clock (start B d H T k a b).eqSymm
    (transport _ _ _ _ _ h (sigma_congr B d H _ _ _ _ hB hd (initial T a) (initial T b)))

theorem double_at (T i : PTm n) (a : ZT n) (hi : Γ ⊢[PRAAx] lt i T) :
    Γ ⊢[PRAAx] ZT.eq (times (monus T i) a)
      (times (monus T (succ i)) a+times (monus T (succ i)) a) := by
  have h : Γ ⊢[PRAAx] unit (monus T i) ≐ unit (monus T (succ i))*two :=
    (congrAp2 powF (Common.monus_succ_of_lt hi) (.eqRefl two)).eqTrans (pw_succ _ _)
  ipra_lc [times] ZT.toZ Γ a * natEq h

theorem next_test (B d H T k i : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] test B d H T k i a b) (hi : Γ ⊢[PRAAx] lt i T) :
    Γ ⊢[PRAAx] test B d H T k (succ i) a b := by
  have e := sigma_congr B d H _ _ _ _ hB hd (double_at T i a hi) (double_at T i b hi)
  exact change_clock (next_clock B d H T k i a b).eqSymm
    (descend B d H _ _ _ hB hd (transport _ _ _ _ _ h e))

theorem last (T : PTm n) (a : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (times (monus T T) a) a := by
  have h : Γ ⊢[PRAAx] unit (monus T T) ≐ one :=
    (congrAp2 powF (monus_self _) (.eqRefl two)).eqTrans (pw_zero _)
  ipra_lc [times] ZT.toZ Γ a * natEq h

#print axioms change_clock
#print axioms begin_test
#print axioms double_at
#print axioms next_test
#print axioms last

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDoubleStep
