import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDyadicFiberLaw

/-! A failed reciprocal test implies cancellation already in a sum of just three raw Gaussian modes. The observation clocks here are fixed by N and d alone. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandThree

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianNameReciprocal (apart anchor)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder euclidean quotient)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiNormalizedCofinal (cost)
open TerminalVacuumJacobiScheduled (phase gaussian coefficient paid)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaPeakAnchor (test small)
open TerminalVacuumJacobiSigmaPeakJacobi (accuracy)
open TerminalVacuumJacobiSigmaPeakSeparation (clock)
open TerminalVacuumJacobiSigmaPeakApart (hit)
open TerminalVacuumJacobiSigmaHalfWave (midway)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name)
open private compare from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakApart
open TerminalVacuumJacobiSigmaPeakWindow (main truncate)
open TerminalVacuumJacobiOriginSchedule (lowerDenominator)
open GaussianRationalMetric (bounded)
open TerminalVacuumJacobiNormalizer (gaussianClock phaseFloor)
open private late_mono lower_den_positive from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizer
open private small_main from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakGap

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cancellation (N d : PTm n) (a b : ZT n) :=
  let E := unit (anchor (accuracy d))
  let r := coefficient N d E
  let c := numerator d r
  let e := denominator r
  bounded (main (phase N d E+clock N c e) (gaussian N d E) N c e a b)
    (num 75) (num 128*lowerDenominator c e)

theorem reduce (N d : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (h : Γ ⊢[PRAAx] test N d a b) :
    Γ ⊢[PRAAx] cancellation N d a b := by
  let E := unit (anchor (accuracy d))
  let r := coefficient N d E
  let c := numerator d r
  let e := denominator r
  let L := succ ((num 36*pw (num 3) (num 8))*(cost d*E))
  let p := phase N d E+clock N c e
  let q := gaussian N d E
  have hr := coefficient_range d r hd
  have ph : Γ ⊢[PRAAx] le (phaseFloor n) p := le_trans (le_add_right _ _) (le_add_left _ _)
  have clk : Γ ⊢[PRAAx] le (gaussianClock c e (succ L)) (unit q) :=
    (paid (Γ := Γ) N d E).andE₂.andE₂.andE₂
  have tail := le_trans (late_mono c e L _ (le_succ_self _)) (le_trans (le_add_right _ _) clk)
  have result := truncate p q N c e L a b hN hr.andE₁ hr.andE₂.andE₁ (le_trans (le_add_left _ _) ph) tail
  exact small_main _ _ _ (lower_den_positive c e) (small N d a b hN hd h) result

theorem alternative (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] apart sigmaF (TerminalVacuumJacobiSigmaHalfVertical.height B d H a b) (sigma B d H a b) ⋎
      cancellation (two*B) d (halfAddress B a) b :=
  .orE (compare (two*B) d (halfAddress B a) b)
    (.orI₁ (TerminalVacuumJacobiSigmaPeakEither.transfer B d H a b a hB.wk hd.wk Prf.hyp0 (by ipra_lc)))
    (.orI₂ (reduce (two*B) d _ _ (Common.one_le_mul _ _ Common.one_le_two hB.wk) hd.wk Prf.hyp0))

#print axioms reduce
#print axioms alternative

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandThree
