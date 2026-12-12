import IPRADerivations.Core.Division
import IPRADerivations.Core.IntCertificates
import IPRADerivations.Core.OrderTactics

/-! Rounding a signed local gain to an integer costs at most one copy of
the corresponding nonnegative logarithm. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainRounding

open_ipra
open LeanProofs.IPRA.Common (mul_one_right pos_of_one_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def translated (a : ZT n) (D : PTm n) :=
  a.pos+monus (a.neg*D) a.neg

/-- The floor of the signed rational `a/D`. Translation by the negative
numerator lets natural division handle either sign of `a`. -/
def floor (a : ZT n) (D : PTm n) : ZT n :=
  ⟨quo (translated a D) D,a.neg⟩

theorem subst_floor {m : ℕ} (σ : Fin n → PTm m) (a : ZT n) (D : PTm n) :
    (floor a D).subst σ = floor (a.subst σ) (Syn.subst σ D) := by
  simp only [floor,translated,ZT.subst,quo,subst_ap2,PTm.subst_add,PTm.subst_mul,PTm.subst_monus]

theorem floor_bounds (a : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] zle (ZT.ofNat D*floor a D) a ⋏
      zle a (ZT.ofNat D*(floor a D+ZT.ofNat one)) := by
  let A := translated a D
  let q := quo A D
  have shift := eq_add_of_le (le_congr (mul_one_right a.neg) (.eqRefl _)
    (mul_le_mul_left a.neg hD))
  have d := pos_of_one_le hD
  have lower : Γ ⊢[PRAAx] le (D*q) A := Division.mul_quo_le d
  have upper : Γ ⊢[PRAAx] le A (D*succ q) := le_of_lt (Division.lt_mul_succ_quo d)
  refine .andI (zle_of_comb (sl lower) ?_ (nn_sl lower))
    (zle_of_comb (sl upper) ?_ (nn_sl upper))
  · rw [sl_def,ZT.toZ_mul,ZT.toZ_ofNat]
    change Groth.ι (Q.mk Γ a.pos) - Groth.ι (Q.mk Γ a.neg) -
      Groth.ι (Q.mk Γ D)*(Groth.ι (Q.mk Γ q)-Groth.ι (Q.mk Γ a.neg)) =
      Groth.ι (Q.mk Γ A)-Groth.ι (Q.mk Γ (D*q))
    simp only [A,translated,Q.mk_add,Q.mk_mul,map_add,map_mul]
    have e := natEq shift
    simp only [Q.mk_add,Q.mk_mul,map_add,map_mul] at e
    linear_combination e
  · rw [sl_def,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_ofNat,ZT.toZ_ofNat]
    change Groth.ι (Q.mk Γ D)*(Groth.ι (Q.mk Γ q)-Groth.ι (Q.mk Γ a.neg)+
      Groth.ι (Q.mk Γ one)) - (Groth.ι (Q.mk Γ a.pos)-Groth.ι (Q.mk Γ a.neg)) =
      Groth.ι (Q.mk Γ (D*succ q))-Groth.ι (Q.mk Γ A)
    simp only [A,translated,Q.mk_add,Q.mk_mul,Q.mk_succ,Q.mk_zero,map_add,map_mul,map_one,map_zero]
    have e := natEq shift
    simp only [Q.mk_add,Q.mk_mul,map_add,map_mul] at e
    linear_combination -e

/-- The exact signed exponent gives a lower bound for the local gain
after one unit of rounding, with both sides weighted by the same log. -/
theorem weighted_lower (a : ZT n) (D w : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] zle ((a-ZT.ofNat D)*ZT.ofNat w) (ZT.ofNat D*floor a D*ZT.ofNat w) := by
  have bound := (floor_bounds a D hD).andE₂
  ipra_zle 𝔞 w*zsl bound

#print axioms floor_bounds
#print axioms weighted_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainRounding
