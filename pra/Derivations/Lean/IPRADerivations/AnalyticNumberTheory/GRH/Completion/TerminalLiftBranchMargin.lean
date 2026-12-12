import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftRateChoice

/-! The accumulated discretization losses cost at most x^6 on
the logarithmic scale. The same final price therefore suffices
with a joint source and branching estimate using x^69. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftRateChoice

open_ipra
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open TerminalRateBudget (scale scale_positive refinement)

variable {Γ : List (Fm PTm 1)}

theorem rounding_bound (x m H u : PTm 1)
    (hx : Γ ⊢[PRAAx] le two x) (hm : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (hh : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] le (rounding m H u) (scale H u*pw x (num 6)) := by
  let J := scale H u
  have hj := scale_positive H u hh
  have hq : Γ ⊢[PRAAx] le (refinement u) J :=
    le_congr (one_mul _ ) (.eqRefl _) (mul_le_mul_right (refinement u) hh)
  have low : Γ ⊢[PRAAx] le m (num 4*x) :=
    le_trans (le_congr (.eqRefl _) (Common.pw_two m) (le_base_pw Common.one_le_two)) hm
  have grow : Γ ⊢[PRAAx] le (num 32*x) (pw x (num 6)) :=
    le_congr (.eqRefl _) (pw_succ x (num 5)).eqSymm (mul_le_mul_right x
      (le_congr (pw_numeral 2 5) (.eqRefl _) (pw_le_pw (num 5) hx)))
  refine le_trans ?_ (mul_le_mul_left J grow)
  dsimp only [rounding]
  ipra_le! with [hj,hq,mul_le_mul_left J hx,mul_le_mul_left J low,mul_le_mul_left m hj]

theorem margin (x m f F P E debit H u : PTm 1) (i a : ZT 1)
    (hx : Γ ⊢[PRAAx] le two x) (hm : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (hh : Γ ⊢[PRAAx] le one H)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat (E*F)*(i+a))
      (ZT.ofNat (scale H u)*(ZT.ofNat (E*(F*pw x (num 69)+f*m*pw (auxiliaryRank x) (num 8)*P))
        -ZT.ofNat debit))) :
    Γ ⊢[PRAAx] room x m f F P E debit H u i a := by
  have small : Γ ⊢[PRAAx] le (pw x (num 6)) (pw x (num 69)) :=
    pw_le_pw_exp (le_trans Common.one_le_two hx) (by ipra_le!)
  have large : Γ ⊢[PRAAx] le (two*pw x (num 69)) (pw x (num 70)) :=
    le_congr (mul_comm _ _) (pw_succ x (num 69)).eqSymm (mul_le_mul_left _ hx)
  have cap : Γ ⊢[PRAAx] le (pw x (num 69)+pw x (num 6)) (pw x (num 70)) := by
    ipra_le! with [small,large]
  have fee := rounding_bound x m H u hx hm hh
  unfold room
  ipra_zle zsl h + 𝔞 (E*F)*sl fee + 𝔞 (E*F*scale H u)*sl cap

#print axioms rounding_bound
#print axioms margin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftRateChoice
