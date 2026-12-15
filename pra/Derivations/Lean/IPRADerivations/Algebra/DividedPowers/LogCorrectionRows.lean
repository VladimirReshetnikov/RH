import IPRADerivations.Algebra.DividedPowers.LogCorrection
import IPRADerivations.Algebra.FiniteSeries.ProjectCoordinates

/-! # Exact slope rows through the truncation bound

The second derivative supplies the rows above p. A vanishing hypothesis
on the projection supplies the remaining rows, even at short precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (project_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree subst_inertDegree)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

theorem log_correction_row (p d F R S X U V a h H j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h₃ : Γ ⊢[PRAAx] le (succ two) p)
    (hq : Γ ⊢[PRAAx] le two (pw p (d+d)))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (root : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffPower q F R S X (inertDegree p) ≐ coeffScale q F p U)
    (inv : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (second : Γ ⊢[PRAAx] projectedLogSecond p (d+d) F R S X d a H)
    (low : Γ ⊢[PRAAx] jetVanish p F (succ d) (projectJet p F (succ d) H) (succ p))
    (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    let q := pw p (d+d)
    let y := slopeData p (d+d) F R S d a h
    let Z := logCorrection q p F R S X V y j (entry H j)
    let B := translatedSlopeTarget q p F R S X (pred (pw p two)) y j
    Γ ⊢[PRAAx] coeffScale q F (inst2 derivativeWeight j p)
        (coeffMul q F R S (coeffPower q F R S X (p+one)) Z) ≐ B ⋏
      coeffScale p F one Z ≐ coeffScale p F one (entry H j) := by
  intro q y Z B
  ipra_cases (lt_or_le p j) as [high,small] with [hp,h₃,hq,hF,hR,root,inv,second,low,hj]
  · exact log_correction_high p d F R S X U V y j (entry H j) hp h₃ hq hF hR root inv high
      (Common.le_of_lt_succ hj) (projected_log_row_second _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR hj high second)
  have zeroZ := log_correction_low q p F R S X V y j (entry H j) small
  have target : (le j p :: Γ) ⊢[PRAAx] B ≐ coeffZero q F := by
    ipra_cases (lt_or_le j one) as [start,live] with [hp,hq,hF,hR,small]
    · exact translated_slope_target_zero p d F R S X a h _ j hp hq hF hR
        (lt_of_lt_of_le start Common.one_le_two)
    · exact translated_slope_low q p F R S X y j hp (le_trans Common.one_le_two hq) live small
  refine .andI ?_ ?_
  · exact (scalar_right_congr _ _ _ ((mul_pair_congr _ _ _ _ (.eqRefl _) zeroZ).eqTrans
      (empty_product _ _ _ _ _))).eqTrans ((scalar_zero_vec _ _ _).eqTrans target.eqSymm)
  · refine (scalar_right_congr _ _ _ zeroZ).eqTrans ?_
    rw [coordinate_scale,coordinate_scale,coordinate_zero]
    have vz := jet_vanish_at _ _ _ _ _ _ low hj (Common.lt_succ_of_le small)
    rw [coordinate_zero] at vz
    exact (project_zero p q F F (le_refl _)).eqTrans
      (vz.eqSymm.eqTrans
        (project_jet_at _ _ _ _ _ hj))

#print axioms log_correction_row

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
