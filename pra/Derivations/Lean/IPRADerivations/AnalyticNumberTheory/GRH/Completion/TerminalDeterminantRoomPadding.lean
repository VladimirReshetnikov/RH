import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantRoomSpare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantRoomRates

/-! Spend the exact unused part of the greedy allowance on archimedean
or finite rounding. The usual four rate estimates are unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLocalHeight (Budget)
open TerminalRateVolumeCancellation (tests)
open TerminalRateBudget (padded)
open TerminalLongFormBudget (rankFactor)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalJoinNearBound (rankFraction base farCutoff)
open TerminalAmountReserve (level)

variable {Γ : List (Fm PTm 1)}

def withPadding (D F S P₀ r m k units u e : PTm 1) (b : Budget) (arch W : ZT 1) :=
  zle (ZT.ofNat (S*P₀*F)*arch+ZT.ofNat D*(W+ZT.ofNat (P₀*r*m*k*units)))
    (ZT.ofNat (S*P₀*F)*(b.total u+ZT.ofNat e))

theorem padded_measure (D F S P₀ r m k units u e : PTm 1) (b : Budget) (arch W : ZT 1)
    (he : Γ ⊢[PRAAx] le one e)
    (pay : Γ ⊢[PRAAx] measured D F S P₀ r m k units u (padded b) arch W) :
    Γ ⊢[PRAAx] withPadding D F S P₀ r m k units u e b arch W := by
  unfold measured at pay
  unfold withPadding
  dsimp only [Budget.total,padded] at pay ⊢
  ipra_zle zsl pay + 𝔞 (S*P₀*F)*sl he

theorem original_with_padding (b : Budget)
    (u r v N base ℓ U idx D E F S m a k c H J p Δ units P₀ e : PTm 1)
    (arch W : ZT 1) (rv : Γ ⊢[PRAAx] le r v)
    (gap : Γ ⊢[PRAAx] E*units+Δ ≐ S*J)
    (available : Γ ⊢[PRAAx] room N base ℓ U idx v r+e ≐ perCopy r v ℓ U)
    (rates : Γ ⊢[PRAAx] tests b u r v N base ℓ U idx D E F S m a k c H J p Δ)
    (pay : Γ ⊢[PRAAx] withPadding D F S P₀ r m k units u e b arch W) :
    Γ ⊢[PRAAx] originalNet E F D m c H a p (S*P₀) r v ℓ U arch W := by
  unfold tests at rates
  ipra_rcases rates as ⟨cov,vol,index,aux⟩
  unfold withPadding Budget.total at pay
  unfold room at available
  unfold originalNet
  ipra_zle 𝔞 E*zsl pay + 𝔞 (S*P₀)*zsl cov + 𝔞 P₀*zsl vol +
    𝔞 (S*P₀*E*F*two)*zsl index + 𝔞 (S*P₀*E*F)*zsl aux +
    𝔞 (D*P₀*m*k*Δ)*sl rv with 𝔞 (D*P₀*r*m*k)*natEq gap - 𝔞 (S*P₀*E*F)*natEq available

theorem small_rank_full (K r v : PTm 1) (rv : Γ ⊢[PRAAx] le r v)
    (fit : Γ ⊢[PRAAx] le (K*v) ((K+one)*r)) (small : Γ ⊢[PRAAx] le v K) :
    Γ ⊢[PRAAx] r ≐ v := by
  ipra_cases (lt_or_le r v) as [ltv,ge] with [rv,fit,small]
  · have high : (lt r v :: Γ) ⊢[PRAAx] le K r := by ipra_le 𝔞 K*sl ltv + sl fit
    exact .botE _ (le_lt_absurd _ (le_trans small high) ltv)
  · exact le_antisymm rv ge

theorem full_spare (s : Inputs) (n t B r v d : PTm 1) (full : Γ ⊢[PRAAx] r ≐ v) :
    Γ ⊢[PRAAx] le (v*level s n t B) (spare s n t B r v d) := by
  let K := rankFactor (farCutoff s n t) (base s n t)
  have score : Γ ⊢[PRAAx] rankRest K r v ≐ v := by
    have e : Γ ⊢[PRAAx] (K+one)*r ≐ v+K*v := by ipra_lc 𝔞 (K+one)*natEq full
    exact (congrMonus e (zero_add (K*v)).eqSymm).eqTrans
      ((monus_add_add v zero (K*v)).eqTrans (monus_zero v))
  exact le_congr (congrMul score (.eqRefl _)) (.eqRefl _) (le_add_right _ _)

#print axioms padded_measure
#print axioms original_with_padding
#print axioms small_rank_full
#print axioms full_spare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
