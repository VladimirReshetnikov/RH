import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonAdjugateParity

/-! # The signed pair of unit indicators

The two positions are distinct for N ≥ 3. The reflection formula itself
also holds when the indicators coincide. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign sign_sq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N v : PTm n}

theorem parity_delta_one (e : PTm n) (hN : Γ ⊢[PRAAx] le (num 3) N) :
    Γ ⊢[PRAAx] ZT.eq (parityDelta N e one) (ZT.ofNat one) := by
  have hn : Γ ⊢[PRAAx] le one N := le_trans (by ipra_le 2) hN
  have gap : Γ ⊢[PRAAx] lt one (monus N one) := by
    ipra_le sl hN with -natEq (eq_add_of_le hn)
  have hit : Γ ⊢[PRAAx] eqb one one ≐ one := eqb_of_eq (.eqRefl one)
  ipra_lc [parityDelta] natEq hit - ZT.toZ Γ (sign e) * natEq (eqb_of_ne (Common.ne_of_lt gap))

theorem parity_delta_reflect (e : PTm n) (hv : Γ ⊢[PRAAx] le v N) :
    Γ ⊢[PRAAx] ZT.eq (parityDelta N e (monus N v)) (-(sign e * parityDelta N e v)) := by
  have back := Common.congrEqb (.eqRefl one) (Common.monus_monus_of_le hv)
  ipra_lc [parityDelta] -ZT.toZ Γ (sign e) * natEq back -
    𝔞 (eqb one (monus N v)) * ZT.toZ_eq (sign_sq (Γ := Γ) e)

#print axioms parity_delta_one
#print axioms parity_delta_reflect

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
