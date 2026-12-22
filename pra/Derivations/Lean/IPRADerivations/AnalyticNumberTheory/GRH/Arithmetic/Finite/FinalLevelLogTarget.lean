import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelPlaceCount
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.PrimeRemainderPlaceWeights

/-! Cleared logarithms in the original target for the final prime.
The average uses every infinite place and the two actual weights. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelLogTarget

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPlaceWeights (offWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Numerator of the average weight logarithm, at denominator
`f*F`, with `u` marked places out of the full `f`. -/
def meanNumerator (u f M F x N b : PTm n) : PTm n :=
  u*logNum M F b+monus f u*logNum M F (offWeight x N b)

private theorem log_le (M F w b : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] le w b) :
    Γ ⊢[PRAAx] le (logNum M F w) (logNum M F b) := by
  have hBase : Γ ⊢[PRAAx] le (S M F) (S (M*b) F) :=
    S_mono F (le_congr (Common.mul_one_right M) (.eqRefl _) (mul_le_mul_left M hb))
  exact Order.monus_le_of_le_add (le_congr (.eqRefl _) (eq_add_of_le hBase) (S_mono F (mul_le_mul_left M h)))

theorem mean_le (u f M F x N b : PTm n)
    (marked : Γ ⊢[PRAAx] le u f) (hb : Γ ⊢[PRAAx] le one b)
    (wLe : Γ ⊢[PRAAx] le (offWeight x N b) b) :
    Γ ⊢[PRAAx] le (meanNumerator u f M F x N b) (f*logNum M F b) := by
  let L := logNum M F b
  have add := mul_le_mul_left (monus f u) (log_le M F (offWeight x N b) b hb wLe)
  have split : Γ ⊢[PRAAx] u*L+monus f u*L ≐ f*L :=
    (by ipra_ring : Γ ⊢[PRAAx] u*L+monus f u*L ≐ (u+monus f u)*L).eqTrans
      (congrMul (eq_add_of_le marked).eqSymm (.eqRefl L))
  exact le_congr (.eqRefl _) split (add_le_add_left (u*L) add)

/-- Clear the common denominator `2*f*F` in the final level target.
`L` is the numerator of log b, `A` of the total weight log at
denominator F, and `C` of log(M rd_E/(2π)) at denominator F. -/
def targetNumerator (m f L A C : PTm n) : ZT n :=
  ⟨two*(m*A+f*pred m*C), num 15*f*L⟩

/-- The lower bound on the final-level target only uses the
rank guard and the lower scaled-log coefficient. -/
theorem rank_scale_lower (m : PTm n) (hm : Γ ⊢[PRAAx] le two m) :
    Γ ⊢[PRAAx] le (two*m+num 15) (num 38*pred m) := by
  let k := pred m
  have split : Γ ⊢[PRAAx] m ≐ succ k := Common.pos_of_two_le hm
  have hk : Γ ⊢[PRAAx] le one k := Order.le_of_lt_succ (le_congr (.eqRefl _) split hm)
  have e : Γ ⊢[PRAAx] two*m+num 15 ≐ two*k+num 17 :=
    (congrAdd (congrMul (.eqRefl _) split) (.eqRefl _)).eqTrans (by ipra_ring)
  have h17 : Γ ⊢[PRAAx] le (num 17) (num 17*k) :=
    le_congr (Common.mul_one_right (num 17)) (.eqRefl _) (mul_le_mul_left (num 17) hk)
  have collect : Γ ⊢[PRAAx] two*k+num 17*k ≐ num 19*k := by ipra_ring
  have cap : Γ ⊢[PRAAx] le (num 19) (num 38) := le_of_eq_add (d := num 19) (by ipra_ring)
  exact le_trans (le_congr e.eqSymm collect (add_le_add_left (two*k) h17)) (mul_le_mul_right k cap)

/-- The original target lies between m log b and 24 m log b at the
common rational observations. -/
theorem target_range (m f L A C : PTm n)
    (hm : Γ ⊢[PRAAx] le two m)
    (mean : Γ ⊢[PRAAx] le A (f*L))
    (scaledLo : Γ ⊢[PRAAx] le (num 19*L) C)
    (scaledHi : Γ ⊢[PRAAx] le C (num 23*L)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (two*f*(m*L))) (targetNumerator m f L A C) ⋏
      zle (targetNumerator m f L A C) (ZT.ofNat (two*f*(num 24*m*L))) := by
  let k := pred m
  have split : Γ ⊢[PRAAx] m ≐ succ k := Common.pos_of_two_le hm
  have kLe : Γ ⊢[PRAAx] le k m := le_of_lt (Common.pred_lt split)
  have lowScalar := rank_scale_lower m hm
  have low : Γ ⊢[PRAAx] le (two*f*(m*L)+num 15*f*L) (two*(m*A+f*k*C)) := by
    have step : Γ ⊢[PRAAx] le (two*f*(m*L)+num 15*f*L) (two*(f*k*(num 19*L))) :=
      le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (f*L) lowScalar)
    exact le_trans (le_trans step (mul_le_mul_left two (mul_le_mul_left (f*k) scaledLo)))
      (mul_le_mul_left two (le_add_left _ _))
  have upper : Γ ⊢[PRAAx] le (two*(m*A+f*k*C)) (two*f*(num 24*m*L)) := by
    have product := Common.mul_le_mul (mul_le_mul_left f kLe) scaledHi
    exact le_congr (.eqRefl _) (by ipra_ring)
      (mul_le_mul_left two (add_le_add₂ (mul_le_mul_left m mean) product))
  exact .andI (le_congr (.eqRefl _) (add_zero _).eqSymm low)
    (le_congr (add_zero _).eqSymm (.eqRefl _) (le_trans upper (le_add_right _ _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinalLevelLogTarget
