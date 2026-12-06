import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairedNearBound

/-! Absorb the selected far-window error into the original near-rank
denominator and retain the polynomial loss in the level logarithm. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderNearScalePayment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The far-window error is bounded by one unit of the original
rank denominator once the tolerance exponent pays the weight
and the admitted power bound on the near rank. -/
theorem window_error_le_one_rank (a b m k U V : PTm n)
    (ha : Γ ⊢[PRAAx] le (num 5) a)
    (hRank : Γ ⊢[PRAAx] le m (pw a k))
    (hRatio : Γ ⊢[PRAAx] le V (U*pw a (num 12)))
    (hb : Γ ⊢[PRAAx] le (num 13+k) b) :
    Γ ⊢[PRAAx] le (m*(num 3*U+two*V)) (pw a b*U) := by
  let P := pw a (num 12)
  have ha₀ : Γ ⊢[PRAAx] le one a := le_trans (Common.one_le_succ (num 4)) ha
  have hU : Γ ⊢[PRAAx] le U (U*P) :=
    le_congr (Common.mul_one_right U) (.eqRefl _) (mul_le_mul_left U (pw_one_le ha₀ _))
  have ratio : Γ ⊢[PRAAx] le (num 3*U+two*V) (U*pw a (num 13)) := by
    have combined := add_le_add₂ (mul_le_mul_left (num 3) hU) (mul_le_mul_left two hRatio)
    have sum : Γ ⊢[PRAAx] num 3*(U*P)+two*(U*P) ≐ (num 5*P)*U := by ipra_ring
    have wide := mul_le_mul_right U (mul_le_mul_right P ha)
    have read : Γ ⊢[PRAAx] (a*P)*U ≐ U*pw a (num 13) :=
      (congrMul ((mul_comm a P).eqTrans (pw_succ a (num 12)).eqSymm) (.eqRefl U)).eqTrans (mul_comm _ _)
    exact le_trans (le_congr (.eqRefl _) sum combined) (le_congr (.eqRefl _) read wide)
  have both := Common.mul_le_mul hRank ratio
  have read : Γ ⊢[PRAAx] pw a k*(U*pw a (num 13)) ≐ pw a (num 13+k)*U :=
    (by ipra_ring : Γ ⊢[PRAAx] _ ≐ (pw a (num 13)*pw a k)*U).eqTrans
      (congrMul (pw_add a (num 13) k).eqSymm (.eqRefl U))
  exact le_trans (le_congr (.eqRefl _) read both) (mul_le_mul_right U (pw_le_pw_exp ha₀ hb))

/-- Clear the original near inequality at its rank denominator.
The coefficient is exactly eleven times the modulus totient,
the supplied place-ratio cap and the fourth power of the level
logarithm cap, plus the one unit reserved for the far window. -/
theorem rank_scaled_remainder (q m logB logDen ratio logCap B U V D A C : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hU : Γ ⊢[PRAAx] le one U)
    (hLogDen : Γ ⊢[PRAAx] le one logDen)
    (hRatio : Γ ⊢[PRAAx] le V (U*ratio))
    (hLog : Γ ⊢[PRAAx] le logB (logCap*logDen))
    (hWindow : Γ ⊢[PRAAx] le (m*(num 3*U+two*V)) (B*U)) :
    let Y := pw logDen (num 4)
    let J := m*Y
    let H := num 11*phi q*V*pw logB (num 4)
    (Γ ⊢[PRAAx] le (B*J*U*A) (B*J*U*C+D*(B*H+J*(num 3*U+two*V)))) →
    (Γ ⊢[PRAAx] le (m*A) (m*C+D*(num 11*phi q*ratio*pw logCap (num 4)+one))) := by
  intro Y J H near
  let F := B*(U*Y)
  let K := num 11*phi q*ratio*pw logCap (num 4)
  change Γ ⊢[PRAAx] le (m*A) (m*C+D*(K+one))
  have hF := positive_product B (U*Y) hB (positive_product _ _ hU (pw_one_le hLogDen _))
  have log : Γ ⊢[PRAAx] le (pw logB (num 4)) (pw logCap (num 4)*Y) :=
    le_congr (.eqRefl _) (pw_mul_bases logCap logDen (num 4)) (pw_le_pw (num 4) hLog)
  have mainLoss : Γ ⊢[PRAAx] le (B*H) (F*K) :=
    le_congr (by dsimp only [H]; ipra_ring) (by dsimp only [F, K]; ipra_ring)
      (mul_le_mul_left (B*(num 11*phi q)) (Common.mul_le_mul hRatio log))
  have windowLoss : Γ ⊢[PRAAx] le (J*(num 3*U+two*V)) F :=
    le_congr (by dsimp only [J]; ipra_ring) (by dsimp only [F]; ipra_ring) (mul_le_mul_right Y hWindow)
  have error : Γ ⊢[PRAAx] le (B*H+J*(num 3*U+two*V)) (F*(K+one)) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ mainLoss windowLoss)
  have paid := le_trans near (add_le_add_left (B*J*U*C) (mul_le_mul_left D error))
  exact Common.mul_cancel_le hF (le_congr (by dsimp only [J,F]; ipra_ring)
    (by dsimp only [J,F]; ipra_ring) paid)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderNearScalePayment
