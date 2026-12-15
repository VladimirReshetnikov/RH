import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetPrimePower

/-! The degree-zero summand vanishes. The remaining powers cost at most
the digit budget of the factorial, for any partner selection. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength)
open Products (fact)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (qB' qB'_at telescope)
open TerminalOriginalPrimeGainSum (data subst_data placeData subst_placeData powerBody localSum power_term_at)
open TerminalOriginalPrimeGain (gainRow zero_at_zero_exponent partner selected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem skip_zero (d p Q places x N b Y τ : PTm n) :
    Γ ⊢[PRAAx] le (localSum N (data d p Q places x N b) Y τ)
      (ap2 (sumF (shiftBody powerBody)) (binaryLength N)
        (placeData (data d p Q places x N b) Y τ)) := by
  let z := placeData (data d p Q places x N b) Y τ
  have h : Γ ⊢[PRAAx] inst2 powerBody zero z ≐ zero :=
    (power_term_at d p zero Q places x N b Y τ).eqTrans
      (zero_at_zero_exponent d p zero Q places x N b Y τ (.eqRefl _))
  have e := (sum_shift_balance (Γ := Γ) powerBody (binaryLength N) z).eqSymm.eqTrans
    ((congrAdd (.eqRefl _) h).eqTrans (add_zero _))
  exact le_congr (.eqRefl _) e (le_add_right _ _)

theorem quotient_total (d p Q places x N b Y τ : PTm n) :
    Γ ⊢[PRAAx] le (localSum N (data d p Q places x N b) Y τ)
      (two*Y*ap2 (sumF qB') (binaryLength N) (pairT p (fact N))) := by
  refine le_trans (skip_zero d p Q places x N b Y τ) ?_
  ipra_sum_lin on (binaryLength N) [_hi] using [subst_data,subst_placeData,fact,subst_ap2]
  ipra_scope j sh Δ shifting [d,p,Q,places,x,N,b,Y,τ]
  exact le_congr (power_term_at d' p' (succ j) Q' places' x' N' b' Y' τ').eqSymm
    (congrMul (.eqRefl _) (qB'_at j p' (fact N')).eqSymm) (row_quotient _ _ _ _ _ _)

theorem local_cap (d p Q places x N b Y τ : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le (monus p one*localSum N (data d p Q places x N b) Y τ)
      (two*fact N*Y) := by
  have r := quotient_total (Γ := Γ) d p Q places x N b Y τ
  have e := telescope (ValuationMul.p_pos hp) (binaryLength N) (fact N)
  have budget := le_trans (le_add_left _ _) (le_congr (.eqRefl _) e (le_add_right _ _))
  ipra_le 𝔞 (monus p one)*sl r + 𝔞 (two*Y)*sl budget

theorem double_cap (p S F : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] le (monus p one*S) (two*F)) :
    Γ ⊢[PRAAx] le (p*S) (num 4*F) := by
  have split := eq_add_of_le (le_trans Common.one_le_two hp)
  have u : Γ ⊢[PRAAx] le p (two*monus p one) := by
    ipra_le sl hp with -2*natEq split
  ipra_le 𝔞 S*sl u + 2*sl h

#print axioms skip_zero
#print axioms quotient_total
#print axioms local_cap
#print axioms double_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
