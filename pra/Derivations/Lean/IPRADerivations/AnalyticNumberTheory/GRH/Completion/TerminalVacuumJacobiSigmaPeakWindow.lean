import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakTail

/-! The three central frequencies determine the full window up
to 4/(7·3ᵀ). This is smaller than the lower bound 21/(32·3ᵀ)
for the middle frequency alone. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakWindow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr)
open MetricTactics (bounded_sum_same)
open QSumTactics (qsum_shift_of_eq qsum_read_shift)
open TerminalVacuumJacobiIndex (mode paired)
open TerminalVacuumJacobiNormalizer (tailClock)
open TerminalVacuumJacobiOriginSchedule (lowerDenominator)
open TerminalVacuumJacobiSigmaPeakSample (far)
open TerminalVacuumJacobiSigmaPeakTail (suffix suffix_bound)
open TerminalVacuumJacobiSummand (sample)
open TerminalVacuumJacobiWindow (body body_at data window)
open private late_mono lower_den_positive from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizer

variable {n : ℕ} {Γ : List (Fm PTm n)}

def center (p q N c d : PTm n) (a b : ZT n) := sample p q N c d a b (mode true N b zero)
def adjacent (p q N c d : PTm n) (a b : ZT n) :=
  qadd (sample p q N c d a b (mode false N b zero)) (sample p q N c d a b (mode true N b one))
def main (p q N c d : PTm n) (a b : ZT n) :=
  qadd (center p q N c d a b) (adjacent p q N c d a b)

private theorem rearrange (u v x y z : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd (qadd u v) (qadd (qadd x y) z)) (qadd v (qadd u y)) ≐ qadd x z := by
  ipra_gauss_eq

theorem truncate (p q N c d L : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (scale : Γ ⊢[PRAAx] le (two*d) c) (hp : Γ ⊢[PRAAx] le (num 552) p)
    (hq : Γ ⊢[PRAAx] le (tailClock c d L) (unit q)) :
    Γ ⊢[PRAAx] distanceBounded (window p q N c d (succ (succ L)) a b)
      (main p q N c d a b) (num 4) (num 7*lowerDenominator c d) := by
  let x := data p q N c d a b
  let B := lowerDenominator c d
  have hB := lower_den_positive (Γ := Γ) c d
  have hD := Common.one_le_mul (num 224) B (by ipra_le!) hB
  have h := far p q N c d zero a b _ hN hd scale hp (le_trans (late_mono c d zero L (zero_le _)) hq)
    (TerminalVacuumJacobiSigmaPeakWave.positive N one b hN)
  have base := bound_congr (.eqRefl _) (.eqRefl _) ((congrMul (.eqRefl _) (pw_zero _)).eqTrans (Common.mul_one_right _)) h
  have adj := bounded_radius_mono _ _ _ (num 56) _ (Common.one_le_mul _ B (by ipra_le!) hB) hD (by ipra_le!) base
  have rest := bounded_sum_same hD adj (suffix_bound p q N c d L a b hN hd scale hp hq)
  have total := bounded_radius_mono _ _ _ (num 4) (num 7*B) hD (Common.one_le_mul _ _ (by ipra_le!) hB)
    (by ipra_le!) rest
  have h1 := qsum_shift_of_eq body (Γ := Γ) (x := x) (.eqRefl (succ (succ L)))
  have h2 := qsum_shift_of_eq (shiftBody body) (Γ := Γ) (x := x) (.eqRefl (succ L))
  have h3 := h2.eqTrans (qadd_congr (qsum_read_shift body zero x (body_at p q N c d one a b)) (.eqRefl _))
  have all := h1.eqTrans (qadd_congr (body_at p q N c d zero a b) h3)
  exact bound_congr ((GaussianRationalSyntheticDivision.qsub_congr all (.eqRefl (main p q N c d a b))).eqTrans
    (rearrange _ _ _ _ _)).eqSymm (.eqRefl _) (.eqRefl _) total

#print axioms truncate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakWindow
