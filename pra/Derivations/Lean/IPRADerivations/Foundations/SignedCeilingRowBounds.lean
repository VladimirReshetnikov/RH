import IPRADerivations.Foundations.SignedCeilingRow

/-! # Congruence, monotonicity, shift, and scaling algebra for `zfloor`, `zceil`, and `leastRow`

General signed Euclidean ceiling/row-bound infrastructure:
1. `zfloor_congr`, `zceil_congr`, `zceil_mono`, `zceil_add_mul`.
2. `leastRow_upper`, `leastRow_upper_monus`, `leastRow_sandwich`, `leastRow_congr`,
   `leastRow_mono`, `leastRow_add_multiple_X`, `leastRow_add_multiple_Y`,
   `leastRow_scaled_row_bound`.
3. `repeated_negative_credit_general`: arbitrary-`(r, v, e)` generalization of
   `SignedCeilingDiscount.repeated_negative_credit`.

Pure `Foundations/` module with zero `Analysis/` or `AnalyticNumberTheory/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.SignedFloor

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Congruence for signed floor `zfloor a D` under equality of dividend and positive divisor. -/
theorem zfloor_congr {a a' : ZT n} {D D' : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] ZT.eq a a') (hd : Γ ⊢[PRAAx] D ≐ D') :
    Γ ⊢[PRAAx] ZT.eq (zfloor a D) (zfloor a' D') := by
  have hD' : Γ ⊢[PRAAx] le one D' := le_congr (.eqRefl one) hd hD
  have hb := zfloor_bounds a D hD
  have hlo : Γ ⊢[PRAAx] zle (ZT.ofNat D' * zfloor a D) a' :=
    IntOrder.zle_congr (by simp only [ZT.toZ_mul, ZT.toZ_ofNat, natEq hd]) (ZT.toZ_eq ha) hb.andE₁
  have hhi : Γ ⊢[PRAAx] zle (a' + ZT.ofNat one) (ZT.ofNat D' * (zfloor a D + ZT.ofNat one)) :=
    IntOrder.zle_congr (by simp only [ZT.toZ_add, ZT.toZ_eq ha])
      (by simp only [ZT.toZ_mul, ZT.toZ_ofNat, natEq hd]) hb.andE₂
  exact zfloor_unique (zfloor a D) a' D' hD' hlo hhi

/-- Congruence for signed ceiling `zceil a D` under equality of dividend and positive divisor. -/
theorem zceil_congr {a a' : ZT n} {D D' : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] ZT.eq a a') (hd : Γ ⊢[PRAAx] D ≐ D') :
    Γ ⊢[PRAAx] ZT.eq (zceil a D) (zceil a' D') := by
  have hneg : Γ ⊢[PRAAx] ZT.eq (-a) (-a') := ZT.derive (by
    rw [ZT.toZ_neg, ZT.toZ_neg, ZT.toZ_eq ha])
  have hf := zfloor_congr hD hneg hd
  exact ZT.derive (by
    unfold zceil
    rw [ZT.toZ_neg, ZT.toZ_neg, ZT.toZ_eq hf])

/-- Monotonicity of signed ceiling `zceil` in the dividend for positive divisor `D`. -/
theorem zceil_mono {a b : ZT n} {D : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] zle a b) :
    Γ ⊢[PRAAx] zle (zceil a D) (zceil b D) :=
  zceil_le a (zceil b D) D hD (by
    have hb := (zceil_bounds b D hD).andE₁
    ipra_zle zsl h + zsl hb)

/-- Exact translation by a multiple of the divisor: `⌈(a + D·k) / D⌉ = ⌈a / D⌉ + k`. -/
theorem zceil_add_mul {a k : ZT n} {D : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] ZT.eq (zceil (a + ZT.ofNat D * k) D) (zceil a D + k) := by
  have hfwd : Γ ⊢[PRAAx] zle (zceil (a + ZT.ofNat D * k) D) (zceil a D + k) :=
    zceil_le (a + ZT.ofNat D * k) (zceil a D + k) D hD (by
      have hb := (zceil_bounds a D hD).andE₁
      ipra_zle zsl hb)
  have hrev_sub : Γ ⊢[PRAAx] zle (zceil a D) (zceil (a + ZT.ofNat D * k) D - k) :=
    zceil_le a (zceil (a + ZT.ofNat D * k) D - k) D hD (by
      have hb := (zceil_bounds (a + ZT.ofNat D * k) D hD).andE₁
      ipra_zle zsl hb)
  have hrev : Γ ⊢[PRAAx] zle (zceil a D + k) (zceil (a + ZT.ofNat D * k) D) := by
    ipra_zle zsl hrev_sub
  exact le_antisymm hfwd hrev

/-- Strict upper bound on `leastRow` from `zceil_bounds`. -/
theorem leastRow_upper (D m : PTm n) (X Y E C : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (D * m) * leastRow D m X Y E C + ZT.ofNat one)
      (ZT.ofNat D * (X - Y - E) - C + ZT.ofNat (D * m)) :=
  (zceil_bounds (ZT.ofNat D * (X - Y - E) - C) (D * m) (Common.one_le_mul _ _ hd hm)).andE₂

/-- Upper bound on `leastRow` with exact `D·m - 1` slack via truncated subtraction `monus`. -/
theorem leastRow_upper_monus (D m : PTm n) (X Y E C : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (D * m) * leastRow D m X Y E C)
      (ZT.ofNat D * (X - Y - E) - C + ZT.ofNat (monus (D * m) one)) := by
  have hup := leastRow_upper D m X Y E C hd hm
  have hsub := eq_add_of_le (Common.one_le_mul _ _ hd hm)
  ipra_zle zsl hup with - natEq hsub

/-- Two-sided sandwich for `leastRow`: both `leastRow_fits` and `leastRow_upper_monus`. -/
theorem leastRow_sandwich (D m : PTm n) (X Y E C : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] zle (ZT.ofNat D * (X - Y - ZT.ofNat m * leastRow D m X Y E C - E)) C ⋏
      zle (ZT.ofNat (D * m) * leastRow D m X Y E C)
        (ZT.ofNat D * (X - Y - E) - C + ZT.ofNat (monus (D * m) one)) :=
  .andI (leastRow_fits D m X Y E C hd hm) (leastRow_upper_monus D m X Y E C hd hm)

/-- Congruence for `leastRow` in all arguments when `1 ≤ D` and `1 ≤ m`. -/
theorem leastRow_congr {D D' m m' : PTm n} {X X' Y Y' E E' C C' : ZT n}
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m)
    (hD : Γ ⊢[PRAAx] D ≐ D') (hM : Γ ⊢[PRAAx] m ≐ m')
    (hX : Γ ⊢[PRAAx] ZT.eq X X') (hY : Γ ⊢[PRAAx] ZT.eq Y Y')
    (hE : Γ ⊢[PRAAx] ZT.eq E E') (hC : Γ ⊢[PRAAx] ZT.eq C C') :
    Γ ⊢[PRAAx] ZT.eq (leastRow D m X Y E C) (leastRow D' m' X' Y' E' C') := by
  have hnum : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat D * (X - Y - E) - C)
      (ZT.ofNat D' * (X' - Y' - E') - C') := ZT.derive (by
    simp only [ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat]
    rw [natEq hD, ZT.toZ_eq hX, ZT.toZ_eq hY, ZT.toZ_eq hE, ZT.toZ_eq hC])
  exact zceil_congr (Common.one_le_mul _ _ hd hm) hnum (congrMul hD hM)

/-- Monotonicity of `leastRow`: increasing `X` or decreasing `Y, E, C` can only increase `leastRow`. -/
theorem leastRow_mono {D m : PTm n} {X X' Y Y' E E' C C' : ZT n}
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m)
    (hX : Γ ⊢[PRAAx] zle X X') (hY : Γ ⊢[PRAAx] zle Y' Y)
    (hE : Γ ⊢[PRAAx] zle E' E) (hC : Γ ⊢[PRAAx] zle C' C) :
    Γ ⊢[PRAAx] zle (leastRow D m X Y E C) (leastRow D m X' Y' E' C') :=
  zceil_mono (Common.one_le_mul _ _ hd hm) (by
    ipra_zle 𝔞 D * (zsl hX + zsl hY + zsl hE) + zsl hC)

/-- Exact translation in `X` by a multiple of `m`. -/
theorem leastRow_add_multiple_X (D m : PTm n) (X Y E C k : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] ZT.eq (leastRow D m (X + ZT.ofNat m * k) Y E C)
      (leastRow D m X Y E C + k) := by
  have hnum : Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat D * ((X + ZT.ofNat m * k) - Y - E) - C)
      ((ZT.ofNat D * (X - Y - E) - C) + ZT.ofNat (D * m) * k) := ZT.derive (by
    simp only [ZT.toZ_sub, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
    ring)
  have hc := zceil_congr (Common.one_le_mul _ _ hd hm) hnum (.eqRefl (D * m))
  exact ZT.derive (by
    unfold leastRow
    rw [ZT.toZ_eq hc, ZT.toZ_eq (zceil_add_mul (a := ZT.ofNat D * (X - Y - E) - C)
      (k := k) (Common.one_le_mul _ _ hd hm))])

/-- Exact translation in `Y` by a multiple of `m`. -/
theorem leastRow_add_multiple_Y (D m : PTm n) (X Y E C k : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] ZT.eq (leastRow D m X (Y + ZT.ofNat m * k) E C)
      (leastRow D m X Y E C - k) := by
  have hnum : Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat D * (X - (Y + ZT.ofNat m * k) - E) - C)
      ((ZT.ofNat D * (X - Y - E) - C) + ZT.ofNat (D * m) * (-k)) := ZT.derive (by
    simp only [ZT.toZ_sub, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat, Q.mk_mul, map_mul]
    ring)
  have hc := zceil_congr (Common.one_le_mul _ _ hd hm) hnum (.eqRefl (D * m))
  have ha := zceil_add_mul (a := ZT.ofNat D * (X - Y - E) - C) (k := -k)
    (Common.one_le_mul _ _ hd hm)
  exact ZT.derive (by
    unfold leastRow
    rw [ZT.toZ_eq hc, ZT.toZ_eq ha]
    simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_neg]
    ring)

/-- Scaled row upper bound for summing `leastRow` over primes against a natural weight `S`. -/
theorem leastRow_scaled_row_bound {S D m A B : PTm n} {X Y E C : ZT n}
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m)
    (hX : Γ ⊢[PRAAx] zle (ZT.ofNat (S * D) * X) (ZT.ofNat A))
    (hY : Γ ⊢[PRAAx] zle (ZT.ofNat B) (ZT.ofNat (S * D) * (Y + E) + ZT.ofNat S * C)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (S * (D * m)) * leastRow D m X Y E C + ZT.ofNat B)
      (ZT.ofNat (A + S * monus (D * m) one)) := by
  have hu := leastRow_upper_monus D m X Y E C hd hm
  ipra_zle 𝔞 S * zsl hu + zsl hX + zsl hY

/-- Arbitrary-`(r, v, e)` generalization of `SignedCeilingDiscount.repeated_negative_credit`. -/
theorem repeated_negative_credit_general {L P D : PTm n}
    (r v e k i E C s J R S : PTm n) {T U : ZT n}
    (hL : Γ ⊢[PRAAx] le one L) (hP : Γ ⊢[PRAAx] le one P) (hD : Γ ⊢[PRAAx] le one D)
    (hU : Γ ⊢[PRAAx] zle (ZT.ofNat zero) U)
    (hT : Γ ⊢[PRAAx] ZT.eq T (-ZT.ofNat J)) (hs : Γ ⊢[PRAAx] S ≐ P * s) :
    let X := ZT.ofNat two * (ZT.ofNat (P * L * P * r) * T) - ZT.ofNat two * ZT.ofNat (P * L * i)
    let B := ZT.ofNat L * (ZT.ofNat (v * R) * ZT.ofNat S + ZT.ofNat (v * k * (e * L * k)) * U)
    let o := leastRow D (L * P) X B (ZT.ofNat E) (ZT.ofNat C)
    Γ ⊢[PRAAx] zle (o + ZT.ofNat (two * i + v * R * s + two * P * r * J)) (ZT.ofNat zero) := by
  intro X B o
  have cap := leastRow_le D (L * P) X B (ZT.ofNat E) (ZT.ofNat C)
    (-ZT.ofNat (two * i + v * R * s + two * P * r * J)) hD (Common.one_le_mul _ _ hL hP) (by
      ipra_zle [X, B] 𝔞 (C + D * E) + 𝔞 (D * L * v * k * (e * L * k)) * zsl hU
        with 𝔞 (D * L * v * R) * natEq hs - 𝔞 (D * two * P * L * P * r) * ZT.toZ_eq hT)
  ipra_zle [o] zsl cap

#print axioms zfloor_congr
#print axioms zceil_congr
#print axioms zceil_mono
#print axioms zceil_add_mul
#print axioms leastRow_upper
#print axioms leastRow_upper_monus
#print axioms leastRow_sandwich
#print axioms leastRow_congr
#print axioms leastRow_mono
#print axioms leastRow_add_multiple_X
#print axioms leastRow_add_multiple_Y
#print axioms leastRow_scaled_row_bound
#print axioms repeated_negative_credit_general

end LeanProofs.IPRA.Foundations.SignedFloor
