import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentPosition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerDegree

/-! The sum of the band addresses is the Kronecker substitution
at radix p^c. This gives a direct bound and the closed formula on digits. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalFillingKronecker (labelRange)
open TerminalFillingTraceLabelCounts (degreeCounts)
open private weightedCountsBody weighted_counts_body_at from
  IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem band_kronecker (p J c P Q : PTm n) :
    Γ ⊢[PRAAx] bandIndex p J c P Q ≐ kroneckerExponent p J (pw p c) P Q := by
  refine sum_congr_bounded addressBody (weightedCountsBody kroneckerBody) _ _ _ ?_
  ipra_enter [_hs] using [subst_addressData,subst_pairT]
  ipra_rw [address_body,weighted_counts_body_at,kronecker_weight_at]
  unfold bandAddress kroneckerWeight
  ipra_rw [site_weight]
  ipra_ring

theorem band_limit (p J c P Q : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] labelRange P Q (pw p c)) :
    Γ ⊢[PRAAx] lt (bandIndex p J c P Q) (pw p J * pw (pw p c) Q) :=
  lt_congr (band_kronecker _ _ _ _ _).eqSymm (.eqRefl _) (kronecker_lt _ _ _ _ _ hp h)

theorem band_code (p J c e Q : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (he : Γ ⊢[PRAAx] lt e (pw (pw p c) Q)) :
    Γ ⊢[PRAAx] bandIndex p J c (degreeCounts (pw p c) e Q) Q ≐ pw p J * e :=
  (band_kronecker _ _ _ _ _).eqTrans (degree_exponent _ _ _ _ _ (pw_one_le hp c) he)

#print axioms band_kronecker
#print axioms band_limit
#print axioms band_code

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
