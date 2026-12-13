import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHorizontalConflict

/-! On integral rows the middle-third horizontal band excludes cancellation at the selected clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalExcludes

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianNameReciprocal (apart anchor)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiNormalizedCofinal (cost)
open TerminalVacuumJacobiScheduled (phase gaussian coefficient paid)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaPeakJacobi (accuracy)
open TerminalVacuumJacobiSigmaPeakSeparation (clock)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma)
open TerminalVacuumJacobiNormalizer (gaussianClock)
open TerminalVacuumJacobiSigmaBandOrbit (band)
open TerminalVacuumJacobiSigmaBandThree (cancellation alternative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem excludes (B d : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hb : Γ ⊢[PRAAx] remainder b (two*B) ≐ zero)
    (ha : Γ ⊢[PRAAx] band (two*B) a) :
    Γ ⊢[PRAAx] neg (cancellation (two*B) d (halfAddress B a) b) := by
  let N := two*B
  let E := unit (anchor (accuracy d))
  let r := coefficient N d E
  let c := numerator d r
  let e := denominator r
  let L := succ ((num 36*pw (num 3) (num 8))*(cost d*E))
  have hr := coefficient_range d r hd
  have ph : Γ ⊢[PRAAx] le (clock N c e) (phase N d E+clock N c e) := le_add_left _ _
  have clk : Γ ⊢[PRAAx] le (gaussianClock c e (succ L)) (unit (gaussian N d E)) :=
    (paid (Γ := Γ) N d E).andE₂.andE₂.andE₂
  refine .impI ?_
  have bad := TerminalVacuumJacobiSigmaHorizontalConflict.separation _ _ B c e (succ L) a b
    hB.wk hr.andE₁.wk hr.andE₂.andE₁.wk ph.wk clk.wk hb.wk ha.wk
    (Γ := cancellation N d (halfAddress B a) b :: Γ) Prf.hyp0
  exact succ_ne_zero (le_antisymm bad (zero_le _))

theorem middle (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hb : Γ ⊢[PRAAx] remainder b (two*B) ≐ zero)
    (ha : Γ ⊢[PRAAx] band (two*B) a) :
    Γ ⊢[PRAAx] apart sigmaF (TerminalVacuumJacobiSigmaHalfVertical.height B d H a b) (sigma B d H a b) := by
  have k := excludes B d a b hB hd hb ha
  exact .orE (alternative B d H a b hB hd) Prf.hyp0 (.botE _ (k.wk.impE Prf.hyp0))

#print axioms excludes
#print axioms middle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHorizontalExcludes
