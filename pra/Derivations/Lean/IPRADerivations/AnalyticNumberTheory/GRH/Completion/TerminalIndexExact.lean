import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateExactFees

/-! An integral upper bound on the cleared signed fee survives the
ceiling exactly. This lets the finite index use its whole allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexExact

open_ipra
open TerminalRateExactFees (ceil)

variable {Γ : List (Fm PTm 1)}

theorem paid (a : ZT 1) (D I : PTm 1) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] zle a (ZT.ofNat (D*I))) :
    Γ ⊢[PRAAx] zle (ceil a D) (ZT.ofNat I) := by
  let A := a.neg+monus (a.pos*D) a.pos
  let q := quo A D
  have shift := eq_add_of_le (le_congr (Common.mul_one_right a.pos) (.eqRefl _)
    (mul_le_mul_left a.pos hd))
  have upper : Γ ⊢[PRAAx] lt A (D*succ q) := Division.lt_mul_succ_quo (Common.pos_of_one_le hd)
  change Γ ⊢[PRAAx] le (a.pos+zero) (I+q)
  change Γ ⊢[PRAAx] le (a.pos+zero) (D*I+a.neg) at h
  ipra_rcases lt_or_le (I+q) a.pos as short | fits with *
  · have bad : lt (I+q) a.pos :: Γ ⊢[PRAAx] le (D*succ q) A := by
      ipra_le! with [h,mul_le_mul_left D short,shift] using [A]
    exact le_lt_absurd _ bad upper
  · exact le_congr (add_zero _).eqSymm (.eqRefl _) fits

#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexExact
