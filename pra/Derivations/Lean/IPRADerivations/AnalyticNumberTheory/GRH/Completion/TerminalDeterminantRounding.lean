import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantCorrections

/-! The one extra numerator unit covers both the signed floor and the finite-place ceiling. An integral archimedean price may therefore be verified before rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalGainRounding (floor)
open TerminalRateExactFees (ceil bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem le_floor (b a : ZT n) (D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat D*b) a) :
    Γ ⊢[PRAAx] zle b (floor a D) := by
  let X := a.pos+monus (a.neg*D) a.neg
  let q := quo X D
  have shift := eq_add_of_le (le_congr (Common.mul_one_right a.neg) (.eqRefl _)
    (mul_le_mul_left a.neg hd))
  have high : Γ ⊢[PRAAx] lt X (D*succ q) :=
    Division.lt_mul_succ_quo (Common.pos_of_one_le hd)
  have low : Γ ⊢[PRAAx] le (D*b.pos+zero*b.neg+a.neg) (a.pos+(D*b.neg+zero*b.pos)) := h
  change Γ ⊢[PRAAx] le (b.pos+a.neg) (q+b.neg)
  ipra_cases (lt_or_le (q+b.neg) (b.pos+a.neg)) as [bad,ok] with [high,low,shift]
  · refine le_lt_absurd _ ?_ high
    unfold X
    ipra_le 𝔞 D*sl bad + sl low with natEq shift
  · exact ok

theorem before_rounding (S E F room : PTm 1) (X W a : ZT 1) {Δ : List (Fm PTm 1)}
    (hF : Δ ⊢[PRAAx] le one F) (hD : Δ ⊢[PRAAx] le one (S*E*F))
    (bound : Δ ⊢[PRAAx] zle (ZT.ofNat (S*E)*(ZT.ofNat F*(a-ZT.ofNat room)+W)) X) :
    Δ ⊢[PRAAx] zle a (ZT.ofNat (room+one)+floor X (S*E*F)-ceil W (one*F)) := by
  let δ := ceil W (one*F)
  have cost := (bounds W (one*F) (Common.one_le_mul _ _ (le_refl one) hF)).andE₂
  have raw : Δ ⊢[PRAAx] zle (ZT.ofNat (S*E*F)*(a+δ-ZT.ofNat (room+one))) X := by
    unfold δ
    ipra_zle zsl bound + 𝔞 (S*E)*zsl cost
  ipra_zle zsl (le_floor _ X _ hD raw)

#print axioms le_floor
#print axioms before_rounding

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
