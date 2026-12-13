import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaBandOffsets

/-! Separate the three Gaussian times in the vertical middle third using the actual integer cutoff of the Jacobi normalizer. The central time is at most T/9 and each neighbor costs at least 25(T−1)/9. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandTimes

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalReciprocal (bounded_product bound_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder euclidean remainder_range)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_neg)
open TerminalVacuumJacobiIndex (mode stepIndex)
open TerminalVacuumJacobiSummand (wave halfIndex sample phaseIndex phaseOrder order_positive)
open TerminalVacuumJacobiSigmaPeakWave (offset)
open TerminalVacuumJacobiSigmaPeakWindow (center adjacent main truncate)
open TerminalVacuumJacobiOriginFloor (phaseClock)
open TerminalVacuumJacobiOriginSchedule (lowerDenominator)
open private den from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakSample
open TerminalVacuumJacobiSigmaBandOrbit (band)
open private wave_centered centeredOffset from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWaveRange
open TerminalVacuumJacobiSigmaBandOffsets (bounds)
open TerminalVacuumJacobiOriginSchedule (ceiling head_time denominator_positive)
open TerminalVacuumJacobiOrigin (timeDenominator time odd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def argument (c x : PTm n) := c*(x*x)
def divisor (N d : PTm n) := d*((two*N)*(two*N))
def floor (c d : PTm n) := quo c (timeDenominator d)

theorem early (N c d X : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] le (num 3*X) N) :
    Γ ⊢[PRAAx] le (num 9*argument c X) (ceiling c d*divisor N d) := by
  have r := mul_le_mul_left c (Common.mul_le_mul h h)
  have s := mul_le_mul_right (N*N) (head_time c d hd)
  exact le_trans (le_congr (by unfold argument; ipra_ring) (.eqRefl _) r)
    (le_congr (by unfold time odd; ipra_ring) (by unfold divisor timeDenominator; ipra_ring) s)

theorem late (N c d X : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] le (num 5*N) (num 3*X)) :
    Γ ⊢[PRAAx] le (num 25*floor c d*divisor N d) (num 9*argument c X) := by
  have div := div_mod_at (x := c) (Common.pos_of_one_le' _ (denominator_positive d hd))
  have r := Common.mul_le_mul (le_of_eq_add div.andE₁) (Common.mul_le_mul h h)
  exact le_congr (by unfold floor divisor timeDenominator; ipra_ring) (by unfold argument; ipra_ring) r

theorem separation (N c d : PTm n) (b : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] band N b) :
    Γ ⊢[PRAAx] le (num 9*argument c (offset true N b zero)) (ceiling c d*divisor N d) ⋏
      le (num 25*floor c d*divisor N d) (num 9*argument c (offset false N b zero)) ⋏
      le (num 25*floor c d*divisor N d) (num 9*argument c (offset true N b one)) := by
  have h := bounds N b hN hm
  exact .andI (early N c d _ hd h.andE₁)
    (.andI (late N c d _ hd h.andE₂.andE₁) (late N c d _ hd h.andE₂.andE₂.andE₁))

#print axioms early
#print axioms late
#print axioms separation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandTimes
