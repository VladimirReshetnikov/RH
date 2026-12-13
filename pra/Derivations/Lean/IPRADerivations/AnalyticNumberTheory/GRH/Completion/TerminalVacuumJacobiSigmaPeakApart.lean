import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakAnchor

/-! An explicit common reciprocal height for the two Jacobi names. At every address at least one of their finite apartness tests succeeds. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakApart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (decode)
open GaussianCoefficientNameBounds (unit)
open GaussianNameReciprocal (apart anchor)
open GaussianRationalMetric (qnormSq squaredTolerance)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiNormalizedCofinal (cost)
open TerminalVacuumJacobiPointName (nameF data)
open TerminalVacuumJacobiScheduled (phase gaussian coefficient paid)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaPeakAnchor (test small)
open TerminalVacuumJacobiSigmaPeakJacobi (accuracy)
open TerminalVacuumJacobiSigmaPeakSeparation (clock separation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def hit (N d : PTm n) (a b : ZT n) :=
  apart nameF (accuracy d) (data N d a b)

private theorem compare (N d : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] hit N d a b ⋎ test N d a b :=
  RationalArgmin.total (squaredTolerance one (unit (accuracy d)))
    (qnormSq (ap2 nameF (anchor (accuracy d)) (data N d a b)))

private theorem conflict (B d : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (left : Γ ⊢[PRAAx] test (two*B) d a b)
    (right : Γ ⊢[PRAAx] test (two*B) d (halfAddress B a) b) :
    Γ ⊢[PRAAx] Fm.bot := by
  let N := two*B
  let E := unit (anchor (accuracy d))
  let r := coefficient N d E
  let c := numerator d r
  let e := denominator r
  let L := succ ((num 36*pw (num 3) (num 8))*(cost d*E))
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have hr := coefficient_range d r hd
  have bad := separation (phase N d E+clock N c e) (gaussian N d E) B c e L a b
    hB hr.andE₁ hr.andE₂.andE₁ (le_add_left _ _)
    (paid (Γ := Γ) N d E).andE₂.andE₂.andE₂
    (small N d a b hN hd left) (small N d (halfAddress B a) b hN hd right)
  exact succ_ne_zero (le_antisymm bad (zero_le _))

theorem either (B d : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] hit (two*B) d a b ⋎ hit (two*B) d (halfAddress B a) b := by
  refine .orE (compare (two*B) d a b) (.orI₁ Prf.hyp0) ?_
  have h : test (two*B) d a b :: Γ ⊢[PRAAx] test (two*B) d a b := Prf.hyp0
  exact .orE (compare (two*B) d (halfAddress B a) b) (.orI₂ Prf.hyp0)
    (.botE _ (conflict B d a b hB.wk.wk hd.wk.wk h.wk Prf.hyp0))

def statement (B d : PTm n) (a b : ZT n) :=
  (le one B ⋏ le (num 5) d) ⟶ (hit (two*B) d a b ⋎ hit (two*B) d (halfAddress B a) b)

theorem apart_law (B d : PTm n) (a b : ZT n) : Γ ⊢[PRAAx] statement B d a b :=
  .impI (either B d a b Prf.hyp0.andE₁ Prf.hyp0.andE₂)

theorem apart_law_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (statement (var 0) (var 1) (decode (var 2)) (decode (var 3))) :=
  closeUniv 4 (apart_law _ _ _ _)

#print axioms either
#print axioms apart_law
#print axioms apart_law_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakApart
