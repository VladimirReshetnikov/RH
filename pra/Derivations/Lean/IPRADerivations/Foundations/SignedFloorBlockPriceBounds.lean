import IPRADerivations.Foundations.SignedCeilingRowBounds
import IPRADerivations.Foundations.SignedFloorAllowance

/-! # Signed floor monotonicity, shift, and two-scale block-price bounds

Pure `Foundations/` algebra for `zfloor` and two-scale signed floor block prices
`signedBlockPrice e v r W Z N β`:
1. `zfloor_mono`, `zfloor_add_mul`.
2. `signedBlockPrice` and `short_floor_rate_fit`.
3. `signedBlockPrice_congr`, `signedBlockPrice_mono`, `signedBlockPrice_balanced_eq`.
4. `signedBlockPrice_upper`, `signedBlockPrice_lower_with_aux`,
   `signedBlockPrice_lower_of_aux_lower`, `signedBlockPrice_lower_balanced`, and
   `signedBlockPrice_lower_absorbed`.

Zero `Analysis/` or `AnalyticNumberTheory/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.SignedFloor

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Monotonicity of signed floor `zfloor` in the dividend for positive divisor `D`. -/
theorem zfloor_mono {a b : ZT n} {D : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] zle a b) :
    Γ ⊢[PRAAx] zle (zfloor a D) (zfloor b D) :=
  le_zfloor (zfloor a D) b D hD (by
    have hb := (zfloor_bounds a D hD).andE₁
    ipra_zle zsl hb + zsl h)

/-- Exact translation by a multiple of the divisor: `⌊(a + D·k) / D⌋ = ⌊a / D⌋ + k`. -/
theorem zfloor_add_mul (a k : ZT n) (D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] ZT.eq (zfloor (a + ZT.ofNat D * k) D) (zfloor a D + k) :=
  (zfloor_unique (zfloor a D + k) (a + ZT.ofNat D * k) D hD
    (by
      have hb := (zfloor_bounds a D hD).andE₁
      ipra_zle zsl hb)
    (by
      have hb := (zfloor_bounds a D hD).andE₂
      ipra_zle zsl hb)).eqSymm

/-- Two-scale signed block price matching `RationalGramLogBound.blockPrice`:
`e * r` short columns at floor scale `W` with reserve `Z`, plus `e * (v ∸ r)` auxiliary columns
at price `β`. -/
def signedBlockPrice (e v r W Z : PTm n) (N β : ZT n) : ZT n :=
  ZT.ofNat (e * r) * (zfloor N W + ZT.ofNat Z - ZT.ofNat one) + ZT.ofNat (e * monus v r) * β

theorem subst_signedBlockPrice {m : ℕ} (σ : Fin n → PTm m)
    (e v r W Z : PTm n) (N β : ZT n) :
    (signedBlockPrice e v r W Z N β).subst σ =
      signedBlockPrice (Syn.subst σ e) (Syn.subst σ v) (Syn.subst σ r)
        (Syn.subst σ W) (Syn.subst σ Z) (N.subst σ) (β.subst σ) := by
  simp only [signedBlockPrice, ZT.subst_add, ZT.subst_sub, ZT.subst_mul, ZT.subst_ofNat,
    subst_zfloor, PTm.subst_mul, PTm.subst_monus, one, PTm.subst_succ, PTm.subst_zero]

/-- Scale-change inequality preparing `under_scaled` from `D * (α + 2W) ≤ N + WZ`. -/
theorem short_floor_rate_fit (W D Z : PTm n) (N α : ZT n)
    (hw : Γ ⊢[PRAAx] le one W) (hd : Γ ⊢[PRAAx] le one D)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat D * (α + ZT.ofNat (two * W))) (N + ZT.ofNat (W * Z))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat D * α)
      (ZT.ofNat W * (zfloor N W + ZT.ofNat Z - ZT.ofNat one)) := by
  ipra_zle zsl fit + zsl (zfloor_bounds N W hw).andE₂ + 2 * 𝔞 W * sl hd + 1

/-- Congruence for `signedBlockPrice` in all arguments when `1 ≤ W`. -/
theorem signedBlockPrice_congr {e e' v v' r r' W W' Z Z' : PTm n} {N N' β β' : ZT n}
    (hw : Γ ⊢[PRAAx] le one W)
    (he : Γ ⊢[PRAAx] e ≐ e') (hv : Γ ⊢[PRAAx] v ≐ v') (hr : Γ ⊢[PRAAx] r ≐ r')
    (hW : Γ ⊢[PRAAx] W ≐ W') (hZ : Γ ⊢[PRAAx] Z ≐ Z')
    (hN : Γ ⊢[PRAAx] ZT.eq N N') (hβ : Γ ⊢[PRAAx] ZT.eq β β') :
    Γ ⊢[PRAAx] ZT.eq (signedBlockPrice e v r W Z N β) (signedBlockPrice e' v' r' W' Z' N' β') := by
  have hf := zfloor_congr hw hN hW
  exact ZT.derive (by
    unfold signedBlockPrice
    simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
    rw [natEq he, natEq hr, natEq hZ, ZT.toZ_eq hf, ZT.toZ_eq hβ,
      natEq (congrMonus hv hr)])

/-- Monotonicity of `signedBlockPrice` in `N`, `Z`, and `β` when `1 ≤ W`. -/
theorem signedBlockPrice_mono {e v r W Z Z' : PTm n} {N N' β β' : ZT n}
    (hw : Γ ⊢[PRAAx] le one W)
    (hN : Γ ⊢[PRAAx] zle N N') (hZ : Γ ⊢[PRAAx] le Z Z') (hβ : Γ ⊢[PRAAx] zle β β') :
    Γ ⊢[PRAAx] zle (signedBlockPrice e v r W Z N β) (signedBlockPrice e v r W Z' N' β') := by
  have hf := zfloor_mono hw hN
  ipra_zle [signedBlockPrice] 𝔞 (e * r) * (zsl hf + sl hZ) + 𝔞 (e * monus v r) * zsl hβ

/-- When `v = r`, the auxiliary term vanishes identically. -/
theorem signedBlockPrice_balanced_eq {e v r W Z : PTm n} {N β : ZT n}
    (hrv : Γ ⊢[PRAAx] v ≐ r) :
    Γ ⊢[PRAAx] ZT.eq (signedBlockPrice e v r W Z N β)
      (ZT.ofNat (e * r) * (zfloor N W + ZT.ofNat Z - ZT.ofNat one)) := by
  have hm : Γ ⊢[PRAAx] monus v r ≐ zero :=
    (congrMonus hrv (.eqRefl r)).eqTrans (monus_self r)
  exact ZT.derive (by
    unfold signedBlockPrice
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul, natEq hm,
      Q.mk_zero, map_zero]
    ring)

/-- Upper bound for `signedBlockPrice` from `W * zfloor N W ≤ N`. -/
theorem signedBlockPrice_upper (e v r W Z : PTm n) (N β : ZT n)
    (hw : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] zle (ZT.ofNat W * (signedBlockPrice e v r W Z N β + ZT.ofNat (e * r)))
      (ZT.ofNat (e * r) * N +
        ZT.ofNat W * (ZT.ofNat e * (ZT.ofNat (r * Z) + ZT.ofNat (monus v r) * β))) := by
  ipra_zle [signedBlockPrice] 𝔞 (e * r) * zsl (zfloor_bounds N W hw).andE₁

/-- Lower bound for `signedBlockPrice` retaining the auxiliary term `W * e * (v ∸ r) * β`. -/
theorem signedBlockPrice_lower_with_aux (e v r W D Z : PTm n) (N C β : ZT n)
    (he : Γ ⊢[PRAAx] le one e) (hr : Γ ⊢[PRAAx] le one r) (hw : Γ ⊢[PRAAx] le one W)
    (pad : Γ ⊢[PRAAx] le (num 3) Z) (paid : Γ ⊢[PRAAx] zle (ZT.ofNat D * C) N) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (e * r * D) * C + ZT.ofNat (W * e * monus v r) * β)
      (ZT.ofNat W * (signedBlockPrice e v r W Z N β - ZT.ofNat one)) := by
  have her := Common.one_le_mul _ _ he hr
  have floor := (zfloor_bounds N W hw).andE₂
  ipra_zle [signedBlockPrice] 𝔞 (e * r) * zsl paid + 𝔞 (e * r) * zsl floor +
    𝔞 (e * r * W) * sl pad + 𝔞 W * sl her + 𝔞 (e * r)

/-- Lower bound for `signedBlockPrice` given a lower bound `β_lo ≤ β` on the auxiliary price. -/
theorem signedBlockPrice_lower_of_aux_lower (e v r W D Z : PTm n) (N C β_lo β : ZT n)
    (he : Γ ⊢[PRAAx] le one e) (hr : Γ ⊢[PRAAx] le one r) (hw : Γ ⊢[PRAAx] le one W)
    (pad : Γ ⊢[PRAAx] le (num 3) Z) (paid : Γ ⊢[PRAAx] zle (ZT.ofNat D * C) N)
    (hβ : Γ ⊢[PRAAx] zle β_lo β) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (e * r * D) * C + ZT.ofNat (W * e * monus v r) * β_lo)
      (ZT.ofNat W * (signedBlockPrice e v r W Z N β - ZT.ofNat one)) := by
  have hlo := signedBlockPrice_lower_with_aux e v r W D Z N C β he hr hw pad paid
  ipra_zle zsl hlo + 𝔞 (W * e * monus v r) * zsl hβ

/-- Balanced lower bound for `signedBlockPrice` when `v ≤ r` (so `monus v r = 0`). -/
theorem signedBlockPrice_lower_balanced (e v r W D Z : PTm n) (N C β : ZT n)
    (he : Γ ⊢[PRAAx] le one e) (hr : Γ ⊢[PRAAx] le one r) (hw : Γ ⊢[PRAAx] le one W)
    (pad : Γ ⊢[PRAAx] le (num 3) Z) (hvr : Γ ⊢[PRAAx] le v r)
    (paid : Γ ⊢[PRAAx] zle (ZT.ofNat D * C) N) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (e * r * D) * C)
      (ZT.ofNat W * (signedBlockPrice e v r W Z N β - ZT.ofNat one)) := by
  have hlo := signedBlockPrice_lower_with_aux e v r W D Z N C β he hr hw pad paid
  ipra_zle zsl hlo with 𝔞 (W * e) * ZT.toZ Γ β * natEq hvr

/-- Lower bound for `signedBlockPrice` absorbing a bounded negative auxiliary price into `Z`. -/
theorem signedBlockPrice_lower_absorbed (e v r W D Z B_aux : PTm n) (N C β : ZT n)
    (he : Γ ⊢[PRAAx] le one e) (hr : Γ ⊢[PRAAx] le one r) (hw : Γ ⊢[PRAAx] le one W)
    (hβ : Γ ⊢[PRAAx] zle (-ZT.ofNat B_aux) β)
    (hres : Γ ⊢[PRAAx] le (num 3 * r + monus v r * B_aux) (r * Z))
    (paid : Γ ⊢[PRAAx] zle (ZT.ofNat D * C) N) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (e * r * D) * C)
      (ZT.ofNat W * (signedBlockPrice e v r W Z N β - ZT.ofNat one)) := by
  have her := Common.one_le_mul _ _ he hr
  have floor := (zfloor_bounds N W hw).andE₂
  ipra_zle [signedBlockPrice] 𝔞 (e * r) * zsl paid + 𝔞 (e * r) * zsl floor +
    𝔞 (e * W) * sl hres + 𝔞 (W * e * monus v r) * zsl hβ + 𝔞 W * sl her + 𝔞 (e * r)

#print axioms zfloor_mono
#print axioms zfloor_add_mul
#print axioms short_floor_rate_fit
#print axioms signedBlockPrice_congr
#print axioms signedBlockPrice_mono
#print axioms signedBlockPrice_balanced_eq
#print axioms signedBlockPrice_upper
#print axioms signedBlockPrice_lower_with_aux
#print axioms signedBlockPrice_lower_of_aux_lower
#print axioms signedBlockPrice_lower_balanced
#print axioms signedBlockPrice_lower_absorbed

end LeanProofs.IPRA.Foundations.SignedFloor
