import IPRADerivations.Core.Division
import IPRADerivations.Core.IntCertificates
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.IntOrder
import IPRADerivations.Core.IntCancel

/-!
# Signed Euclidean Division, Floor/Ceil Universal Properties, Split Gap, and Cancellation

General iPRA infrastructure (outside `GRH/`) for exact signed integer floor
and ceiling `zfloor a D = ⌊a / D⌋` and `zceil a D = ⌈a / D⌉` (`1 ≤ D`),
including:

- `zfloor_div_mod`: exact signed division with remainder `a = D · zfloor a D + zrem a D`
  and `0 ≤ zrem a D < D`;
- `zfloor_bounds`, `le_zfloor`, `zfloor_le_of_lt_succ`, `zfloor_unique`: universal
  characterization of `zfloor`;
- `zceil_bounds`, `zceil_le`, `zceil_eq_zfloor_of_rem_zero`,
  `zceil_eq_zfloor_add_one_of_rem_pos`: universal characterization of `zceil`;
- `zfloor_sub_split_gap_one`, `zfloor_sub_split_gap_zero_of_rem_zero`,
  `zfloor_sub_split_gap_zero_of_rem_lt`, and `zfloor_sub_split_gap`:
  iPRA formalization of Proposition `fr:prop:split` (`Frontier.split_gap` in `rh_price.tex`);
- `signed_cancellation_le`: exact signed cancellation (`rh_price.tex` §3.1).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedFloor

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Common (mul_one_right pos_of_one_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Translated nonnegative dividend `(a⁺ + (a⁻ · D ∸ a⁻))` used for signed floor. -/
def zfloorShift (a : ZT n) (D : PTm n) : PTm n :=
  a.pos + monus (a.neg * D) a.neg

theorem subst_zfloorShift {m : ℕ} (σ : Fin n → PTm m) (a : ZT n) (D : PTm n) :
    Syn.subst σ (zfloorShift a D) = zfloorShift (a.subst σ) (Syn.subst σ D) := by
  simp only [zfloorShift, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, ZT.subst]

/-- Signed floor `⌊a / D⌋` (`D ≥ 1`), definitionally equal to `TerminalGainRounding.floor`. -/
def zfloor (a : ZT n) (D : PTm n) : ZT n :=
  ⟨quo (zfloorShift a D) D, a.neg⟩

theorem subst_zfloor {m : ℕ} (σ : Fin n → PTm m) (a : ZT n) (D : PTm n) :
    (zfloor a D).subst σ = zfloor (a.subst σ) (Syn.subst σ D) := by
  simp only [zfloor, ZT.subst, quo, subst_ap2, subst_zfloorShift]

/-- Signed Euclidean remainder `a - D · ⌊a / D⌋ ∈ [0, D)` (`D ≥ 1`). -/
def zrem (a : ZT n) (D : PTm n) : PTm n :=
  rem (zfloorShift a D) D

theorem subst_zrem {m : ℕ} (σ : Fin n → PTm m) (a : ZT n) (D : PTm n) :
    Syn.subst σ (zrem a D) = zrem (a.subst σ) (Syn.subst σ D) := by
  simp only [zrem, rem, subst_ap2, subst_zfloorShift]

/-- Signed ceiling `⌈a / D⌉ = -⌊(-a) / D⌋`, definitionally equal to `TerminalRateExactFees.ceil`. -/
def zceil (a : ZT n) (D : PTm n) : ZT n :=
  -zfloor (-a) D

theorem subst_zceil {m : ℕ} (σ : Fin n → PTm m) (a : ZT n) (D : PTm n) :
    (zceil a D).subst σ = zceil (a.subst σ) (Syn.subst σ D) := by
  simp only [zceil, ZT.subst_neg, subst_zfloor]

/-- Signed Euclidean division with remainder: for `1 ≤ D`,
`a = D · zfloor a D + zrem a D` and `zrem a D < D`. -/
theorem zfloor_div_mod (a : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat D * zfloor a D + ZT.ofNat (zrem a D)) ⋏
      lt (zrem a D) D := by
  have hd : Γ ⊢[PRAAx] D ≐ succ (pred D) := pos_of_one_le hD
  have dm := div_mod_at (x := zfloorShift a D) hd
  have hshift := eq_add_of_le (le_congr (mul_one_right a.neg) (.eqRefl _)
    (mul_le_mul_left a.neg hD))
  refine .andI (ZT.derive ?_) dm.andE₂
  have e1 := natEq dm.andE₁
  have e2 := natEq hshift
  dsimp only [zfloorShift] at e1
  simp only [Q.mk_add, Q.mk_mul, map_add, map_mul] at e1 e2
  dsimp only [zfloor, zrem, zfloorShift]
  zsimp
  simp only [ZT.toZ]
  linear_combination e1 + e2

/-- Fundamental bounds of `zfloor a D`:
`D · zfloor a D ≤ a` and `a + 1 ≤ D · (zfloor a D + 1)`. -/
theorem zfloor_bounds (a : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] zle (ZT.ofNat D * zfloor a D) a ⋏
      zle (a + ZT.ofNat one) (ZT.ofNat D * (zfloor a D + ZT.ofNat one)) := by
  have dm := zfloor_div_mod a D hD
  have eqZ := ZT.toZ_eq dm.andE₁
  have hlt := dm.andE₂
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat] at eqZ
  refine .andI ?_ ?_
  · refine zle_of_comb (Groth.ι (Q.mk Γ (zrem a D))) ?_ (nn_term _)
    zsimp
    linear_combination eqZ
  · refine zle_of_comb (sl hlt) ?_ (nn_sl hlt)
    zsimp
    simp only [one, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]
    linear_combination -eqZ

/-- Universal property of `zfloor` (lower direction): `D · b ≤ a → b ≤ ⌊a / D⌋`. -/
theorem le_zfloor (b a : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat D * b) a) :
    Γ ⊢[PRAAx] zle b (zfloor a D) := by
  let F := zfloor a D
  have hhi := (zfloor_bounds a D hD).andE₂
  refine .orE (lt_or_le (F.pos + b.neg) (b.pos + F.neg)) ?_ Prf.hyp0
  have hbad : (lt (F.pos + b.neg) (b.pos + F.neg) :: Γ) ⊢[PRAAx] le (succ (F.pos + b.neg)) (b.pos + F.neg) :=
    Prf.hyp0
  refine false_of_comb
    ((sl hD.wk + 1) * sl hbad + zsl h.wk + zsl hhi.wk) ?_ (by znn) _
  zsimp
  simp only [ZT.toZ, one, Q.mk_succ, Q.mk_zero, Q.mk_add, map_add, map_one, map_zero]
  ring

/-- Universal property of `zfloor` (upper direction): `a + 1 ≤ D · (b + 1) → ⌊a / D⌋ ≤ b`. -/
theorem zfloor_le_of_lt_succ (a b : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] zle (a + ZT.ofNat one) (ZT.ofNat D * (b + ZT.ofNat one))) :
    Γ ⊢[PRAAx] zle (zfloor a D) b := by
  let F := zfloor a D
  have hlo := (zfloor_bounds a D hD).andE₁
  refine .orE (lt_or_le (b.pos + F.neg) (F.pos + b.neg)) ?_ Prf.hyp0
  have hbad : (lt (b.pos + F.neg) (F.pos + b.neg) :: Γ) ⊢[PRAAx] le (succ (b.pos + F.neg)) (F.pos + b.neg) :=
    Prf.hyp0
  refine false_of_comb
    ((sl hD.wk + 1) * sl hbad + zsl hlo.wk + zsl h.wk) ?_ (by znn) _
  zsimp
  simp only [ZT.toZ, one, Q.mk_succ, Q.mk_zero, Q.mk_add, map_add, map_one, map_zero]
  ring

/-- Uniqueness of `zfloor`: `D · q ≤ a` and `a + 1 ≤ D · (q + 1)` imply `q = ⌊a / D⌋`. -/
theorem zfloor_unique (q a : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hlo : Γ ⊢[PRAAx] zle (ZT.ofNat D * q) a)
    (hhi : Γ ⊢[PRAAx] zle (a + ZT.ofNat one) (ZT.ofNat D * (q + ZT.ofNat one))) :
    Γ ⊢[PRAAx] ZT.eq q (zfloor a D) :=
  le_antisymm (le_zfloor q a D hD hlo) (zfloor_le_of_lt_succ a q D hD hhi)

/-- Fundamental bounds of `zceil a D`:
`a ≤ D · zceil a D` and `D · zceil a D + 1 ≤ a + D`. -/
theorem zceil_bounds (a : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] zle a (ZT.ofNat D * zceil a D) ⋏
      zle (ZT.ofNat D * zceil a D + ZT.ofNat one) (a + ZT.ofNat D) := by
  have hb := zfloor_bounds (-a) D hD
  unfold zceil
  exact .andI (by ipra_zle zsl hb.andE₁) (by ipra_zle zsl hb.andE₂)

/-- Universal property of `zceil`: `a ≤ D · b → ⌈a / D⌉ ≤ b`. -/
theorem zceil_le (a b : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] zle a (ZT.ofNat D * b)) :
    Γ ⊢[PRAAx] zle (zceil a D) b := by
  have hf := le_zfloor (-b) (-a) D hD (by ipra_zle zsl h)
  unfold zceil
  ipra_zle zsl hf

/-- Exact divisibility case: `zrem a D = 0` implies `⌈a / D⌉ = ⌊a / D⌋`. -/
theorem zceil_eq_zfloor_of_rem_zero (a : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] zrem a D ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq (zceil a D) (zfloor a D) := by
  have dm := zfloor_div_mod a D hD
  have eqZ := ZT.toZ_eq dm.andE₁
  have er := natEq hr
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat] at eqZ
  simp only [Q.mk_zero, map_zero] at er
  have hlo : Γ ⊢[PRAAx] zle (ZT.ofNat D * (-zfloor a D)) (-a) := by
    refine zle_of_comb (0 : Groth (Q Γ)) ?_ nn_zero
    zsimp
    linear_combination -eqZ - er
  have hhi : Γ ⊢[PRAAx] zle (-a + ZT.ofNat one) (ZT.ofNat D * (-zfloor a D + ZT.ofNat one)) := by
    refine zle_of_comb (sl hD) ?_ (nn_sl hD)
    zsimp
    simp only [one, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]
    linear_combination eqZ + er
  have hu := zfloor_unique (-zfloor a D) (-a) D hD hlo hhi
  refine ZT.derive ?_
  have e := ZT.toZ_eq hu
  unfold zceil
  zsimp
  simp only [ZT.toZ_neg] at e
  linear_combination e

/-- Nonzero remainder case: `0 < zrem a D` implies `⌈a / D⌉ = ⌊a / D⌋ + 1`. -/
theorem zceil_eq_zfloor_add_one_of_rem_pos (a : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] lt zero (zrem a D)) :
    Γ ⊢[PRAAx] ZT.eq (zceil a D) (zfloor a D + ZT.ofNat one) := by
  have dm := zfloor_div_mod a D hD
  have eqZ := ZT.toZ_eq dm.andE₁
  have hlt := dm.andE₂
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat] at eqZ
  have hlo : Γ ⊢[PRAAx] zle (ZT.ofNat D * (-(zfloor a D + ZT.ofNat one))) (-a) := by
    refine zle_of_comb (sl hlt + 1) ?_ (by znn)
    zsimp
    simp only [one, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]
    linear_combination -eqZ
  have hhi : Γ ⊢[PRAAx] zle (-a + ZT.ofNat one)
      (ZT.ofNat D * (-(zfloor a D + ZT.ofNat one) + ZT.ofNat one)) := by
    refine zle_of_comb (sl hr) ?_ (nn_sl hr)
    zsimp
    simp only [one, Q.mk_zero, Q.mk_succ, map_zero, map_add, map_one]
    linear_combination eqZ
  have hu := zfloor_unique (-(zfloor a D + ZT.ofNat one)) (-a) D hD hlo hhi
  refine ZT.derive ?_
  have e := ZT.toZ_eq hu
  unfold zceil
  zsimp
  simp only [ZT.toZ_neg, ZT.toZ_add, ZT.toZ_ofNat] at e
  linear_combination e

/-- `Frontier.split_gap` (`1`-unit gap case): when `0 < zrem b D ≤ zrem a D`,
`⌊(a - b) / D⌋ - (⌊a / D⌋ - ⌈b / D⌉) = 1`. -/
theorem zfloor_sub_split_gap_one (a b : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hspos : Γ ⊢[PRAAx] lt zero (zrem b D))
    (hsle : Γ ⊢[PRAAx] le (zrem b D) (zrem a D)) :
    Γ ⊢[PRAAx] ZT.eq (zfloor (a - b) D - (zfloor a D - zceil b D)) (ZT.ofNat one) := by
  have dmA := zfloor_div_mod a D hD
  have dmB := zfloor_div_mod b D hD
  have eA := ZT.toZ_eq dmA.andE₁
  have eB := ZT.toZ_eq dmB.andE₁
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat] at eA eB
  have hlo : Γ ⊢[PRAAx] zle (ZT.ofNat D * (zfloor a D - zfloor b D)) (a - b) := by
    refine zle_of_comb (sl hsle) ?_ (nn_sl hsle)
    zsimp
    linear_combination eA - eB
  have hhi : Γ ⊢[PRAAx] zle ((a - b) + ZT.ofNat one)
      (ZT.ofNat D * ((zfloor a D - zfloor b D) + ZT.ofNat one)) := by
    refine zle_of_comb (sl dmA.andE₂ + Groth.ι (Q.mk Γ (zrem b D))) ?_ (by znn)
    zsimp
    simp only [one, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]
    linear_combination eB - eA
  have hSub := zfloor_unique (zfloor a D - zfloor b D) (a - b) D hD hlo hhi
  have hCeil := zceil_eq_zfloor_add_one_of_rem_pos b D hD hspos
  refine ZT.derive ?_
  have es := ZT.toZ_eq hSub
  have ec := ZT.toZ_eq hCeil
  zsimp
  simp only [ZT.toZ_sub, ZT.toZ_add, ZT.toZ_ofNat] at es ec
  linear_combination -es + ec

/-- `Frontier.split_gap` (`0`-gap case, `zrem b D = 0`):
`⌊(a - b) / D⌋ - (⌊a / D⌋ - ⌈b / D⌉) = 0`. -/
theorem zfloor_sub_split_gap_zero_of_rem_zero (a b : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hs0 : Γ ⊢[PRAAx] zrem b D ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq (zfloor (a - b) D - (zfloor a D - zceil b D)) (ZT.ofNat zero) := by
  have dmA := zfloor_div_mod a D hD
  have dmB := zfloor_div_mod b D hD
  have eA := ZT.toZ_eq dmA.andE₁
  have eB := ZT.toZ_eq dmB.andE₁
  have es0 := natEq hs0
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat] at eA eB
  simp only [Q.mk_zero, map_zero] at es0
  have hlo : Γ ⊢[PRAAx] zle (ZT.ofNat D * (zfloor a D - zfloor b D)) (a - b) := by
    refine zle_of_comb (Groth.ι (Q.mk Γ (zrem a D))) ?_ (nn_term _)
    zsimp
    linear_combination eA - eB - es0
  have hhi : Γ ⊢[PRAAx] zle ((a - b) + ZT.ofNat one)
      (ZT.ofNat D * ((zfloor a D - zfloor b D) + ZT.ofNat one)) := by
    refine zle_of_comb (sl dmA.andE₂) ?_ (nn_sl dmA.andE₂)
    zsimp
    simp only [one, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]
    linear_combination eB - eA + es0
  have hSub := zfloor_unique (zfloor a D - zfloor b D) (a - b) D hD hlo hhi
  have hCeil := zceil_eq_zfloor_of_rem_zero b D hD hs0
  refine ZT.derive ?_
  have es := ZT.toZ_eq hSub
  have ec := ZT.toZ_eq hCeil
  zsimp
  simp only [ZT.toZ_sub] at es ec
  simp only [Q.mk_zero, map_zero]
  linear_combination -es + ec

/-- `Frontier.split_gap` (`0`-gap case, `zrem a D < zrem b D`):
`⌊(a - b) / D⌋ - (⌊a / D⌋ - ⌈b / D⌉) = 0`. -/
theorem zfloor_sub_split_gap_zero_of_rem_lt (a b : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hlt : Γ ⊢[PRAAx] lt (zrem a D) (zrem b D)) :
    Γ ⊢[PRAAx] ZT.eq (zfloor (a - b) D - (zfloor a D - zceil b D)) (ZT.ofNat zero) := by
  have dmA := zfloor_div_mod a D hD
  have dmB := zfloor_div_mod b D hD
  have eA := ZT.toZ_eq dmA.andE₁
  have eB := ZT.toZ_eq dmB.andE₁
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat] at eA eB
  have hspos : Γ ⊢[PRAAx] lt zero (zrem b D) :=
    lt_of_le_of_lt (zero_le (zrem a D)) hlt
  have hlo : Γ ⊢[PRAAx] zle (ZT.ofNat D * (zfloor a D - zfloor b D - ZT.ofNat one)) (a - b) := by
    refine zle_of_comb (sl dmB.andE₂ + Groth.ι (Q.mk Γ (zrem a D)) + 1) ?_ (by znn)
    zsimp
    simp only [one, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]
    linear_combination eA - eB
  have hhi : Γ ⊢[PRAAx] zle ((a - b) + ZT.ofNat one)
      (ZT.ofNat D * ((zfloor a D - zfloor b D - ZT.ofNat one) + ZT.ofNat one)) := by
    refine zle_of_comb (sl hlt) ?_ (nn_sl hlt)
    zsimp
    simp only [one, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]
    linear_combination eB - eA
  have hSub := zfloor_unique (zfloor a D - zfloor b D - ZT.ofNat one) (a - b) D hD hlo hhi
  have hCeil := zceil_eq_zfloor_add_one_of_rem_pos b D hD hspos
  refine ZT.derive ?_
  have es := ZT.toZ_eq hSub
  have ec := ZT.toZ_eq hCeil
  zsimp
  simp only [ZT.toZ_sub, ZT.toZ_add, ZT.toZ_ofNat] at es ec
  simp only [Q.mk_zero, map_zero]
  linear_combination -es + ec

/-- **Proposition `fr:prop:split` (`Frontier.split_gap` in `rh_price.tex`)**:
For arbitrary integer terms `a, b` and denominator `D ≥ 1`, splitting `⌊(a - b) / D⌋`
as `⌊a / D⌋ - ⌈b / D⌉` loses at most `1` unit and never overestimates:
`⌊a / D⌋ - ⌈b / D⌉ ≤ ⌊(a - b) / D⌋ ≤ ⌊a / D⌋ - ⌈b / D⌉ + 1`. -/
theorem zfloor_sub_split_gap (a b : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] zle (zfloor a D - zceil b D) (zfloor (a - b) D) ⋏
      zle (zfloor (a - b) D) (zfloor a D - zceil b D + ZT.ofNat one) := by
  refine .orE (eq_or_ne (zrem b D) zero) ?_ ?_
  · have hz := zfloor_sub_split_gap_zero_of_rem_zero (Γ := ((zrem b D ≐ zero) :: Γ)) a b D hD.wk Prf.hyp0
    have ez := ZT.toZ_eq hz
    simp only [ZT.toZ_sub, ZT.toZ_ofNat, Q.mk_zero, map_zero] at ez
    refine .andI
      (zle_of_comb (0 : Groth (Q _)) (by zsimp; linear_combination ez) nn_zero)
      (zle_of_comb (1 : Groth (Q _)) (by zsimp; simp only [one, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]; linear_combination -ez) nn_one)
  · have hspos : (neg (zrem b D ≐ zero) :: Γ) ⊢[PRAAx] lt zero (zrem b D) :=
      OrderTactics.one_le_of_ne_zero Prf.hyp0
    refine .orE (lt_or_le (zrem a D) (zrem b D)) ?_ ?_
    · have hz := zfloor_sub_split_gap_zero_of_rem_lt
        (Γ := (lt (zrem a D) (zrem b D) :: neg (zrem b D ≐ zero) :: Γ)) a b D hD.wk.wk Prf.hyp0
      have ez := ZT.toZ_eq hz
      simp only [ZT.toZ_sub, ZT.toZ_ofNat, Q.mk_zero, map_zero] at ez
      refine .andI
        (zle_of_comb (0 : Groth (Q _)) (by zsimp; linear_combination ez) nn_zero)
        (zle_of_comb (1 : Groth (Q _)) (by zsimp; simp only [one, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]; linear_combination -ez) nn_one)
    · have ho := zfloor_sub_split_gap_one
        (Γ := (le (zrem b D) (zrem a D) :: neg (zrem b D ≐ zero) :: Γ))
        a b D hD.wk.wk hspos.wk Prf.hyp0
      have eo := ZT.toZ_eq ho
      simp only [ZT.toZ_sub, ZT.toZ_ofNat, one, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero] at eo
      refine .andI
        (zle_of_comb (1 : Groth (Q _)) (by zsimp; linear_combination eo) nn_one)
        (zle_of_comb (0 : Groth (Q _)) (by zsimp; simp only [one, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]; linear_combination -eo) nn_zero)

/-- **Exact signed cancellation (`rh_price.tex` §3.1)**:
for any signed offset `G` (including negative `G`), `X - G ≤ E_A`, `Y + G ≤ E_P`,
and `E_A + E_P ≤ T` yield `X + Y ≤ T`. -/
theorem signed_cancellation_le (X Y G EA EP T : ZT n)
    (hA : Γ ⊢[PRAAx] zle (X - G) EA)
    (hP : Γ ⊢[PRAAx] zle (Y + G) EP)
    (hT : Γ ⊢[PRAAx] zle (EA + EP) T) :
    Γ ⊢[PRAAx] zle (X + Y) T := by
  ipra_zle zsl hA + zsl hP + zsl hT

#print axioms subst_zfloorShift
#print axioms subst_zfloor
#print axioms subst_zrem
#print axioms subst_zceil
#print axioms zfloor_div_mod
#print axioms zfloor_bounds
#print axioms le_zfloor
#print axioms zfloor_le_of_lt_succ
#print axioms zfloor_unique
#print axioms zceil_bounds
#print axioms zceil_le
#print axioms zceil_eq_zfloor_of_rem_zero
#print axioms zceil_eq_zfloor_add_one_of_rem_pos
#print axioms zfloor_sub_split_gap_one
#print axioms zfloor_sub_split_gap_zero_of_rem_zero
#print axioms zfloor_sub_split_gap_zero_of_rem_lt
#print axioms zfloor_sub_split_gap
#print axioms signed_cancellation_le

end LeanProofs.IPRA.Foundations.SignedFloor
