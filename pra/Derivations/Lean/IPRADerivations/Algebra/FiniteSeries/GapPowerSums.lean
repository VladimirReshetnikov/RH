import IPRADerivations.Foundations.DescendingPowers
import IPRADerivations.Algebra.FiniteSeries.GapProgression
import IPRADerivations.Algebra.FiniteSeries.DiagonalWeights

/-! # Powers indexed by the positive and full gap tables

The full table begins with a zero gap. Its contribution p^J must
be separated before summing the positive part. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gapPowerBody : PTm 2 :=
  let a := fstT (var 1)
  pw (fstT a) (monus (sndT a) (entry (sndT (var 1)) (var 0)))

def gapPowerSum (p J E r : PTm n) := ap2 (sumF gapPowerBody) r (pairT (pairT p J) E)
ipra_subst gapPowerSum

theorem gap_power_at (p J E i : PTm n) :
    Γ ⊢[PRAAx] inst2 gapPowerBody i (pairT (pairT p J) E) ≐ pw p (monus J (entry E i)) := by
  ipra_eval [gapPowerBody,subst_entry]

theorem positive_gap_sum (p s r : PTm n) {I : PTm n}
    (hI : Γ ⊢[PRAAx] pw p (succ s) ≐ I + one) :
    Γ ⊢[PRAAx] I * gapPowerSum p (succ s*r) (positiveGaps (succ s) r) r ≐
      pw p s * monus (pw p (succ s*r)) one := by
  unfold gapPowerSum
  apply GeometricSum.descending_powers _ _ _ _ _ hI
  ipra_enter [hi] using [subst_pairT,subst_positiveGaps]
  ipra_rw [gap_power_at,positive_gap_at _ _ _ hi]

/-- The coefficient can be supplied by ExponentialScales.inert_square. -/
theorem odd_gap_sum (p r : PTm n) {I : PTm n} (sq : Γ ⊢[PRAAx] succ I ≐ p*p) :
    Γ ⊢[PRAAx] I * gapPowerSum p (two*r) (positiveGaps two r) r ≐
      p * monus (pw p (two*r)) one := by
  have h := (Common.pw_two (Γ := Γ) p).eqTrans (sq.eqSymm.eqTrans (succ_eq_add_one I))
  exact (positive_gap_sum p one r h).eqTrans (congrMul (pw_one p) (.eqRefl _))

theorem unit_stride_sum (p r : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] monus p one * gapPowerSum p r (positiveGaps one r) r ≐ monus (pw p r) one := by
  have h := (pw_one (Γ := Γ) p).eqTrans ((eq_add_of_le hp).eqTrans (add_comm _ _))
  have sum := positive_gap_sum p zero r h
  ipra_rw [one_mul r,pw_zero,one_mul] at sum using [subst_gapPowerSum]
  exact sum

theorem full_gap_split (p J r : PTm n) :
    Γ ⊢[PRAAx] gapPowerSum p J (fullGaps r) (succ r) ≐
      pw p J + gapPowerSum p J (positiveGaps one r) r := by
  unfold gapPowerSum
  refine (sum_shift _ _ _).eqTrans (congrAdd ?_ ?_)
  · ipra_rw [gap_power_at,full_gap_at r zero (Common.one_le_succ r),monus_zero]
  · apply sum_congr_bounded
    ipra_enter [hi] using [subst_pairT,subst_positiveGaps,subst_fullGaps]
    rw [inst2_shiftBody]
    ipra_rw [gap_power_at,gap_power_at,full_gap_at _ _ (Common.succ_le_succ hi),
      positive_gap_at _ _ _ hi,one_mul]

theorem full_gap_sum (p r : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] monus p one * gapPowerSum p r (fullGaps r) (succ r) ≐
      monus p one * pw p r + monus (pw p r) one := by
  ipra_rw [full_gap_split,mul_add,unit_stride_sum p r hp]

#print axioms gap_power_at
#print axioms positive_gap_sum
#print axioms odd_gap_sum
#print axioms unit_stride_sum
#print axioms full_gap_split
#print axioms full_gap_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
