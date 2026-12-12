import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceOneBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPriceBound

/-! A nonnegative archimedean allowance automatically admits the
unit correction packet. The logarithm of one is obtained by the
zero power of a paid rational rate, at the existing denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceOne

open_ipra
open TerminalGeneratorHankel (close)
open TerminalLiftKernel.Program (spend)
open TerminalRateBudget (raw scale refinement scale_positive)
open TerminalRateCeiling (paid top bottom fits)
open TerminalRateObservations (radius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ceiling (D : PTm n) (a : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] zle (ZT.ofNat zero) a) :
    Γ ⊢[PRAAx] le (bottom D a) (top D a) := by
  have h := TerminalRateProduct.power zero hD (paid D a hD)
  have e : Γ ⊢[PRAAx] zle (ZT.ofNat zero*(a+ZT.ofNat one)) a := by ipra_zle zsl ha
  have u := fits _ _ D a hD (spend hD h e)
  ipra_rw [pw_zero (top D a),pw_zero (bottom D a),one_mul (bottom D a),Common.mul_one_right (top D a)] at u
  exact u

theorem automatic {Δ : List (Fm PTm 1)} (A m D H J u : PTm 1) (a : ZT 1)
    (hj : Δ ⊢[PRAAx] le one J) (hh : Δ ⊢[PRAAx] le one H)
    (ha : Δ ⊢[PRAAx] zle (ZT.ofNat zero) a)
    (c : Δ ⊢[PRAAx] close A m D) :
    Δ ⊢[PRAAx] TerminalRateObservations.multiplier A (packet m) m D
      (radius (scale J u) H (raw u a)) := by
  have hd := scale_positive J u hj
  have hz : Δ ⊢[PRAAx] zle (ZT.ofNat zero) (raw u a) := by
    unfold raw
    ipra_zle 𝔞 (refinement u)*zsl ha
  exact multiplier A m D _ hh (paid _ _ hd).andE₁.andE₂ (ceiling _ _ hd hz) c

#print axioms automatic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceOne
