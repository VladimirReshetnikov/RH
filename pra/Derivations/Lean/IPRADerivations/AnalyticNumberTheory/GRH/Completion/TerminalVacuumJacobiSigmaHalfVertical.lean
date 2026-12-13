import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHalfSeparation

/-! The vertical half-period has an explicit reciprocal for every horizontal coordinate and every chart parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfVertical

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem jacobi (N d : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hm : Γ ⊢[PRAAx] midway N b) :
    Γ ⊢[PRAAx] hit N d a b := by
  let E := unit (anchor (accuracy d))
  let r := coefficient N d E
  let c := numerator d r
  let e := denominator r
  let L := succ ((num 36*pw (num 3) (num 8))*(cost d*E))
  have hr := coefficient_range d r hd
  refine .orE (compare N d a b) Prf.hyp0 ?_
  have bad := TerminalVacuumJacobiSigmaHalfSeparation.separation
    (phase N d E+clock N c e) (gaussian N d E) N c e L a b hN.wk hr.andE₁.wk hr.andE₂.andE₁.wk
    (le_trans (le_add_right _ _) (le_add_left _ _)) (paid (Γ := test N d a b :: Γ) N d E).andE₂.andE₂.andE₂
    hm.wk (small N d a b hN.wk hd.wk Prf.hyp0)
  exact .botE _ (succ_ne_zero (le_antisymm bad (zero_le _)))

def height (B d H : PTm n) (a b : ZT n) :=
  TerminalVacuumJacobiSigmaPeakEither.cost B d H a b a

theorem vertical (B d H : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hm : Γ ⊢[PRAAx] midway (two*B) b) :
    Γ ⊢[PRAAx] apart sigmaF (height B d H a b) (sigma B d H a b) :=
  TerminalVacuumJacobiSigmaPeakEither.transfer B d H a b a hB hd
    (jacobi (two*B) d (halfAddress B a) b (Common.one_le_mul _ _ Common.one_le_two hB) hd hm)
    (by ipra_lc)

#print axioms jacobi
#print axioms vertical

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfVertical
