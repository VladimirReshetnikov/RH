import IPRADerivations.Algebra.FiniteSeries.GapProgression
import IPRADerivations.Foundations.BlockedSum
import IPRADerivations.Foundations.NaturalMinimum

/-! # The number of powers below a strict cutoff

A progression with exponent 1 + u a is inactive from T onwards once
N ≤ p^(1 + u T). The table may end before the cutoff or start beyond it. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.BlockedSum (sum_trim)
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel (meet_left meet_right)
open LeanProofs.IPRA.Foundations.NaturalMinimum (minimum)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def activeGapBody : PTm 2 :=
  let z := sndT (var 1)
  sg (monus (fstT z) (pw (fstT (var 1)) (entry (sndT z) (var 0))))

def activeCount (p N E r : PTm k) :=
  ap2 (sumF activeGapBody) r (pairT p (pairT N E))
ipra_subst activeCount

theorem active_gap_at (p N E a : PTm k) :
    Γ ⊢[PRAAx] inst2 activeGapBody a (pairT p (pairT N E)) ≐
      sg (monus N (pw p (entry E a))) := by
  ipra_eval [activeGapBody,sg,pw,subst_ap2,subst_entry]

theorem active_count_le (p N E r : PTm k) :
    Γ ⊢[PRAAx] le (activeCount p N E r) r := by
  unfold activeCount
  ipra_sum_lin on r [_ha]
  ipra_rw [active_gap_at]
  exact Common.sg_le_one _

theorem active_count_cut (p N u r T : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (far : Γ ⊢[PRAAx] le N (pw p (succ (u*T)))) :
    Γ ⊢[PRAAx] le (activeCount p N (positiveGaps u r) r) (minimum r T) := by
  ipra_rcases le_total r T as early | late with [hp,far]
  · exact le_congr (.eqRefl _) (meet_left early).eqSymm (active_count_le _ _ _ _)
  · refine le_congr (sum_trim activeGapBody (pairT p (pairT N (positiveGaps u r))) T r late ?_).eqSymm
      (meet_right late).eqSymm (active_count_le p N (positiveGaps u r) T)
    ipra_enter [ha,large] with [hp,far] using [subst_positiveGaps,pw,subst_ap2]
    have exp := Common.succ_le_succ (mul_le_mul_left (Syn.shift u) large)
    have atGap := positive_gap_at (Syn.shift u) _ _ ha
    have low := le_trans far (pw_le_pw_exp hp (le_congr (.eqRefl _) atGap.eqSymm exp))
    exact (active_gap_at _ _ _ _).eqTrans ((Common.congrSg low).eqTrans sg_zero)

/-- With Y zero above the cutoff, only the part proportional to q
needs a uniform allowance. Keep the remainder X at its own scale. -/
theorem cutoff_quotient {q N F m μ B X Y : PTm k}
    (hq : Γ ⊢[PRAAx] le one q) (rate : Γ ⊢[PRAAx] le m μ)
    (small : Γ ⊢[PRAAx] le Y (q*B+X)) (off : Γ ⊢[PRAAx] le N q ⟶ Y ≐ zero) :
    Γ ⊢[PRAAx] le (m*quo F q*Y) (sg (monus N q)*(μ*F*B) + μ*(quo F q*X)) := by
  ipra_rcases lt_or_le q N as active | far with [hq,rate,small,off]
  · have div := Division.mul_quo_le (x := F) (Common.pos_of_one_le hq)
    ipra_rw [Common.sg_of_one_le (Common.one_le_monus_of_lt q N active),one_mul]
    ipra_le 𝔞 (quo F q*Y)*sl rate + 𝔞 (μ*quo F q)*sl small + 𝔞 (μ*B)*sl div
  · ipra_rw [off.impE far,mul_zero]
    exact zero_le _

#print axioms active_gap_at
#print axioms active_count_le
#print axioms active_count_cut
#print axioms cutoff_quotient

end LeanProofs.IPRA.Algebra.FiniteSeries
