import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaBandSmall

/-! Rule out cancellation of the three leading Jacobi modes in the entire vertical middle third for every mesh and discriminant in range. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandVertical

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
open TerminalVacuumJacobiSigmaBandOrbit (band)
open TerminalVacuumJacobiSigmaBandThree (cancellation alternative)
open TerminalVacuumJacobiSigmaBandTimes (floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem separation (p q N c d L : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] le (two*d) c)
    (hp : Γ ⊢[PRAAx] le (phaseFloor n) p)
    (hq : Γ ⊢[PRAAx] le (gaussianClock c d L) (unit q))
    (hm : Γ ⊢[PRAAx] band N b)
    (hs : Γ ⊢[PRAAx] bounded (main p q N c d a b) (num 75) (num 128*lowerDenominator c d)) :
    Γ ⊢[PRAAx] le one zero := by
  let j := floor c d
  refine .orE (zero_or_succ j) ?_ ?_
  · exact TerminalVacuumJacobiSigmaBandSmall.small p q N c d L a b
      hN.wk hd.wk hc.wk hp.wk hq.wk (.orI₁ Prf.hyp0) hm.wk hs.wk
  · refine .orE (zero_or_succ (pred j)) ?_ ?_
    · exact TerminalVacuumJacobiSigmaBandSmall.small p q N c d L a b
        hN.wk.wk hd.wk.wk hc.wk.wk hp.wk.wk hq.wk.wk
        (.orI₂ (Prf.hyp1.eqTrans (congrSucc Prf.hyp0))) hm.wk.wk hs.wk.wk
    · exact TerminalVacuumJacobiSigmaBandConflict.large p q N c d L (pred (pred j)) a b
        hN.wk.wk hd.wk.wk hp.wk.wk hq.wk.wk
        (Prf.hyp1.eqTrans (congrSucc Prf.hyp0)) hm.wk.wk hs.wk.wk

theorem excludes (N d : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hm : Γ ⊢[PRAAx] band N b) :
    Γ ⊢[PRAAx] neg (cancellation N d a b) := by
  let E := unit (anchor (accuracy d))
  let r := coefficient N d E
  let c := numerator d r
  let e := denominator r
  let L := succ ((num 36*pw (num 3) (num 8))*(cost d*E))
  have hr := coefficient_range d r hd
  have ph : Γ ⊢[PRAAx] le (phaseFloor n) (phase N d E+clock N c e) :=
    le_trans (le_add_right _ _) (le_add_left _ _)
  have clk : Γ ⊢[PRAAx] le (gaussianClock c e (succ L)) (unit (gaussian N d E)) :=
    (paid (Γ := Γ) N d E).andE₂.andE₂.andE₂
  refine .impI ?_
  have bad := separation _ _ N c e (succ L) a b hN.wk hr.andE₁.wk hr.andE₂.andE₁.wk
    ph.wk clk.wk hm.wk (Γ := cancellation N d a b :: Γ) Prf.hyp0
  exact succ_ne_zero (le_antisymm bad (zero_le _))

#print axioms separation
#print axioms excludes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandVertical
