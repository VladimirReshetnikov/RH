import IPRADerivations.Foundations.SignedSumLemmas

/-! # Embedded Signed Determinant-Price Accounting, Fee Invariance, and Tariff Selection in iPRA

Embedded iPRA (`Γ ⊢[PRAAx] ...`) formalization of the signed integer order, determinant-price
accounting, basis-change fee invariance, and filtered tariff selection laws from the standalone
blueprint verification files `lean/Euler.lean`, `lean/Accounting.lean`, and `lean/Selection.lean`
(`sections/rh_global.tex` §2.3, `sections/rh_carry.tex`):

1. **General Signed Integer Order & Cancellation (`zlt`, `zle_or_zlt`, `zle_cancel_pos_left`,
   `zle_cancel_pos_right`)**:
   - Decidable trichotomy split `zle u v ⋎ zlt v u` (`u ≤ v ∨ v + 1 ≤ u`) in `Prf PRAAx`.
   - Cancellation of a strictly positive signed multiplier `0 < r` (`1 ≤ r`) from `r * u ≤ r * v`
     via an algebraic `Nonneg` contradiction certificate (`false_of_comb`), requiring no division.
2. **Fee Invariance & Determinant-Stack Price Accounting (`Euler.fee_invariance` &
   `lean/Accounting.lean`)**:
   - `fee_invariance`, `change_of_basis`, `stack_fee_invariance`,
     `principal_accounting_fee_invariance`: exact cancellation of determinant basis-change shifts
     `(t, g) ↦ (t + j, g + 2 j)` in `2 (e + t) - g`, `stackFeeSigned`, and `principalAccounting`.
   - `principal_of_stack`, `bound_of_minor`, `fee_mono`, `optimal_stack`: embedded iPRA derivations
     of the stack-fee principal accounting inequalities.
   - `scalar_eleven`: embedded iPRA derivation of `amount ≤ 11 * loss` from `10 * v ≤ 11 * r`,
     `0 < r ≤ v`, `0 ≤ main + loss`, `0 ≤ loss`, and the two-gain inequality.
   - `net_of_split`: embedded iPRA derivation of the finite mesh assembly inequality
     `E * (P * F * (A - L) + D * W) ≤ D * P * r * (m * c * J - E * a * c * l)`.
3. **Filtered Determinant & Tariff Selection (`lean/Selection.lean`)**:
   - `filtered_mono`, `filtered_quotient`, `defect_nonneg`, and `tariff_le`
     (`0 < a`, `a * ((k - 1) + w) + b < c ≤ a * (v + w) + b ⟹ k ≤ v`).

All declarations live in `Foundations/` outside `GRH/` with zero `GRH` imports.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Foundations.SignedPriceAccounting

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Section 1: Strict Signed Order, Total Split, and Positive Multiplier Cancellation -/

@[simp] theorem subst_zle {l : ℕ} (σ : Fin n → PTm l) (u v : ZT n) :
    Fm.subst (zle u v) σ = zle (u.subst σ) (v.subst σ) := by
  simp only [zle, ZT.subst, subst_le, PTm.subst_add]

@[simp] theorem subst_ofNat_zt {l : ℕ} (σ : Fin n → PTm l) (x : PTm n) :
    (ZT.ofNat x).subst σ = ZT.ofNat (Syn.subst σ x) := by
  simp only [ZT.ofNat, ZT.subst, ConciseIPRA.PTm.subst_zero]

/-- Strict signed inequality `u < v` (`u + 1 ≤ v`) on `ZT n`. -/
def zlt (u v : ZT n) : Fm PTm n := zle (u + ZT.ofNat one) v

@[simp] theorem subst_zlt {l : ℕ} (σ : Fin n → PTm l) (u v : ZT n) :
    Fm.subst (zlt u v) σ = zlt (u.subst σ) (v.subst σ) := by
  simp only [zlt, subst_zle, ZT.subst_add, subst_ofNat_zt, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- Constructive linear-order split on `ZT n`: `u ≤ v ∨ v < u` (`u ≤ v ∨ v + 1 ≤ u`). -/
theorem zle_or_zlt (u v : ZT n) : Γ ⊢[PRAAx] zle u v ⋎ zlt v u := by
  refine .orE (lt_or_le (v.pos + u.neg) (u.pos + v.neg)) ?_ (.orI₁ Prf.hyp0)
  have e := natEq (eq_add_of_le (Prf.hyp0 (Ax := PRAAx) (Γ := Γ)
    (φ := lt (v.pos + u.neg) (u.pos + v.neg))))
  refine .orI₂ (zle_of_toZ (monus (u.pos + v.neg) (succ (v.pos + u.neg))) ?_)
  rw [ZT.toZ_add, ZT.toZ_ofNat, toZ_def, toZ_def]
  simp only [Q.mk_add, Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero] at e ⊢
  linear_combination -e

/-- Cancel a strictly positive signed factor `0 < r` (`1 ≤ r`) on the left of `zle`:
`0 < r` and `r * u ≤ r * v` derive `u ≤ v` in `Prf PRAAx`. -/
theorem zle_cancel_pos_left {r u v : ZT n}
    (hr : Γ ⊢[PRAAx] zlt (ZT.ofNat zero) r)
    (hmul : Γ ⊢[PRAAx] zle (r * u) (r * v)) :
    Γ ⊢[PRAAx] zle u v := by
  refine .orE (zle_or_zlt u v) Prf.hyp0 ?_
  let Δ := zlt v u :: Γ
  have hgt : Δ ⊢[PRAAx] zle (v + ZT.ofNat one) u := Prf.hyp0
  have hr' : Δ ⊢[PRAAx] zle (ZT.ofNat zero + ZT.ofNat one) r := hr.wk
  have hmul' : Δ ⊢[PRAAx] zle (r * u) (r * v) := hmul.wk
  let z : Groth (Q Δ) := zsl hmul' + zsl hr' * zsl hgt + zsl hgt + zsl hr'
  have hnn : Nonneg Δ z :=
    nn_add (nn_add (nn_add (nn_zsl hmul') (nn_mul (nn_zsl hr') (nn_zsl hgt))) (nn_zsl hgt))
      (nn_zsl hr')
  refine false_of_comb z ?_ hnn _
  simp only [z, zsl_def, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat,
    Q.mk_zero, Q.mk_one, map_zero, map_one]
  ring

/-- Cancel a strictly positive signed factor `0 < r` (`1 ≤ r`) on the right of `zle`:
`0 < r` and `u * r ≤ v * r` derive `u ≤ v` in `Prf PRAAx`. -/
theorem zle_cancel_pos_right {r u v : ZT n}
    (hr : Γ ⊢[PRAAx] zlt (ZT.ofNat zero) r)
    (hmul : Γ ⊢[PRAAx] zle (u * r) (v * r)) :
    Γ ⊢[PRAAx] zle u v := by
  refine zle_cancel_pos_left hr ?_
  refine zle_of_comb (zsl hmul) ?_ (nn_zsl hmul)
  simp only [zsl_def, ZT.toZ_mul]
  ring

/-- Congruence of `zle` under `ZT.eq` on both sides. -/
theorem zle_congr {u₁ u₂ v₁ v₂ : ZT n}
    (hu : Γ ⊢[PRAAx] ZT.eq u₁ u₂) (hv : Γ ⊢[PRAAx] ZT.eq v₁ v₂)
    (h : Γ ⊢[PRAAx] zle u₁ v₁) :
    Γ ⊢[PRAAx] zle u₂ v₂ := by
  refine zle_of_comb (zsl h) ?_ (nn_zsl h)
  rw [zsl_def, ← ZT.toZ_eq hu, ← ZT.toZ_eq hv]

/-! ## Section 2: Embedded `Euler.fee_invariance` and `lean/Accounting.lean` -/

/-- Embedded `principal` relation (`lean/Accounting.lean` line 9):
`h * (A * r * (m * X * H - L) - H * R) ≤ H * (S * A) * valuation`. -/
def principalAccounting (A r m X H L S h valuation R : ZT n) : Fm PTm n :=
  zle (h * (A * r * (m * X * H - L) - H * R)) (H * (S * A) * valuation)

/-- Embedded `fee` / `stackFee` term (`lean/Accounting.lean` line 12):
`h * r * (m * X * H - L - 2 * S * H * k) + H * S * (2 * (e + t) - g)`. -/
def stackFeeSigned (H S h r m X L k e t g : ZT n) : ZT n :=
  h * r * (m * X * H - L - ZT.ofNat two * S * H * k) +
    H * S * (ZT.ofNat two * (e + t) - g)

@[simp] theorem subst_stackFeeSigned {l : ℕ} (σ : Fin n → PTm l)
    (H S h r m X L k e t g : ZT n) :
    (stackFeeSigned H S h r m X L k e t g).subst σ =
      stackFeeSigned (H.subst σ) (S.subst σ) (h.subst σ) (r.subst σ) (m.subst σ)
        (X.subst σ) (L.subst σ) (k.subst σ) (e.subst σ) (t.subst σ) (g.subst σ) := by
  simp only [stackFeeSigned, ZT.subst_add, ZT.subst_sub, ZT.subst_mul, subst_ofNat_zt,
    two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

@[simp] theorem subst_principalAccounting {l : ℕ} (σ : Fin n → PTm l)
    (A r m X H L S h valuation R : ZT n) :
    Fm.subst (principalAccounting A r m X H L S h valuation R) σ =
      principalAccounting (A.subst σ) (r.subst σ) (m.subst σ) (X.subst σ) (H.subst σ)
        (L.subst σ) (S.subst σ) (h.subst σ) (valuation.subst σ) (R.subst σ) := by
  simp only [principalAccounting, subst_zle, ZT.subst_sub, ZT.subst_mul]

/-- **Embedded `Euler.fee_invariance` (`lean/Euler.lean` line 31, `sections/rh_global.tex`
line 331)**:
`2 * (e + (t + j)) - (g + 2 * j) = 2 * (e + t) - g`. -/
theorem fee_invariance (e t g j : ZT n) :
    Γ ⊢[PRAAx]
      ZT.eq (ZT.ofNat two * (e + (t + j)) - (g + ZT.ofNat two * j))
        (ZT.ofNat two * (e + t) - g) :=
  ZT.derive (by simp only [ZT.toZ_sub, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]; ring)

/-- **Embedded `Accounting.change_of_basis` (`lean/Accounting.lean` line 29)**:
`2 * (mu + change + beta) - (g + 2 * change) = 2 * (mu + beta) - g`. -/
theorem change_of_basis (mu beta g change : ZT n) :
    Γ ⊢[PRAAx]
      ZT.eq (ZT.ofNat two * (mu + change + beta) - (g + ZT.ofNat two * change))
        (ZT.ofNat two * (mu + beta) - g) :=
  ZT.derive (by simp only [ZT.toZ_sub, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]; ring)

/-- **Stack-Fee Basis-Change Invariance (`sections/rh_global.tex` Proposition line 326)**:
Replacing `t` by `t + j` and `g` by `g + 2 * j` leaves `stackFeeSigned` unchanged. -/
theorem stack_fee_invariance (H S h r m X L k e t g j : ZT n) :
    Γ ⊢[PRAAx]
      ZT.eq (stackFeeSigned H S h r m X L k e (t + j) (g + ZT.ofNat two * j))
        (stackFeeSigned H S h r m X L k e t g) :=
  ZT.derive (by
    unfold stackFeeSigned
    simp only [ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat]
    ring)

/-- Equivalence of `principalAccounting` under `(t, g) ↦ (t + j, g + 2 * j)` in `stackFeeSigned`. -/
theorem principal_accounting_fee_invariance (A r m X H L S h q k e t g j : ZT n) :
    Γ ⊢[PRAAx]
      Fm.iff
        (principalAccounting A r m X H L S h q
          (stackFeeSigned H S h r m X L k e (t + j) (g + ZT.ofNat two * j)))
        (principalAccounting A r m X H L S h q
          (stackFeeSigned H S h r m X L k e t g)) := by
  refine .andI (.impI ?_) (.impI ?_)
  · have hp : principalAccounting A r m X H L S h q
        (stackFeeSigned H S h r m X L k e (t + j) (g + ZT.ofNat two * j)) :: Γ ⊢[PRAAx]
      zle (h * (A * r * (m * X * H - L) -
        H * stackFeeSigned H S h r m X L k e (t + j) (g + ZT.ofNat two * j)))
        (H * (S * A) * q) := Prf.hyp0
    have hfee' := ZT.toZ_eq (stack_fee_invariance
      (Γ := principalAccounting A r m X H L S h q
        (stackFeeSigned H S h r m X L k e (t + j) (g + ZT.ofNat two * j)) :: Γ)
      H S h r m X L k e t g j)
    refine zle_of_comb (zsl hp) ?_ (nn_zsl hp)
    rw [zsl_def]
    simp only [ZT.toZ_mul, ZT.toZ_sub]
    rw [hfee']
  · have hp : principalAccounting A r m X H L S h q
        (stackFeeSigned H S h r m X L k e t g) :: Γ ⊢[PRAAx]
      zle (h * (A * r * (m * X * H - L) - H * stackFeeSigned H S h r m X L k e t g))
        (H * (S * A) * q) := Prf.hyp0
    have hfee' := ZT.toZ_eq (stack_fee_invariance
      (Γ := principalAccounting A r m X H L S h q
        (stackFeeSigned H S h r m X L k e t g) :: Γ)
      H S h r m X L k e t g j)
    refine zle_of_comb (zsl hp) ?_ (nn_zsl hp)
    rw [zsl_def]
    simp only [ZT.toZ_mul, ZT.toZ_sub]
    rw [hfee']

/-- **Embedded `Accounting.principal_of_stack` (`lean/Accounting.lean` lines 15–22)**:
For `0 ≤ h`, `0 ≤ H`, `0 ≤ S`, and `g + 2 * (h * r * k - e - t) ≤ q`,
`principalAccounting (h * H) r m X H L S h q (stackFeeSigned H S h r m X L k e t g)` holds. -/
theorem principal_of_stack (H S h r m X L k e t g q : ZT n)
    (hh : Γ ⊢[PRAAx] zle (ZT.ofNat zero) h)
    (hH : Γ ⊢[PRAAx] zle (ZT.ofNat zero) H)
    (hS : Γ ⊢[PRAAx] zle (ZT.ofNat zero) S)
    (hb : Γ ⊢[PRAAx] zle (g + ZT.ofNat two * (h * r * k - e - t)) q) :
    Γ ⊢[PRAAx] principalAccounting (h * H) r m X H L S h q
      (stackFeeSigned H S h r m X L k e t g) := by
  unfold principalAccounting stackFeeSigned
  let z : Groth (Q Γ) := zsl hH * (zsl hS * (zsl hh * (zsl hH * zsl hb)))
  have hnn : Nonneg Γ z :=
    nn_mul (nn_zsl hH) (nn_mul (nn_zsl hS) (nn_mul (nn_zsl hh) (nn_mul (nn_zsl hH) (nn_zsl hb))))
  refine zle_of_comb z ?_ hnn
  simp only [z, zsl_def, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_ofNat,
    Q.mk_zero, map_zero]
  ring

/-- **Embedded `Accounting.bound_of_minor` (`lean/Accounting.lean` lines 24–27)**:
From `u * k ≤ mu + detB + e + beta` and `q = g + 2 * detB`, derives
`g + 2 * (u * k - e - (mu + beta)) ≤ q`. -/
theorem bound_of_minor (u k e mu beta g detB q : ZT n)
    (carried : Γ ⊢[PRAAx] zle (u * k) (mu + detB + e + beta))
    (gram : Γ ⊢[PRAAx] ZT.eq q (g + ZT.ofNat two * detB)) :
    Γ ⊢[PRAAx] zle (g + ZT.ofNat two * (u * k - e - (mu + beta))) q := by
  have hgram := ZT.toZ_eq gram
  let z : Groth (Q Γ) := zsl carried + zsl carried
  refine zle_of_comb z ?_ (nn_add (nn_zsl carried) (nn_zsl carried))
  rw [hgram]
  simp only [z, zsl_def, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat,
    Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]
  ring

/-- **Embedded `Accounting.fee_mono` (`lean/Accounting.lean` lines 32–36)**:
For `0 ≤ H`, `0 ≤ S`, and `t ≤ t'`, `stackFeeSigned` is monotone in `t`. -/
theorem fee_mono (H S h r m X L k e t t' g : ZT n)
    (hH : Γ ⊢[PRAAx] zle (ZT.ofNat zero) H)
    (hS : Γ ⊢[PRAAx] zle (ZT.ofNat zero) S)
    (hle : Γ ⊢[PRAAx] zle t t') :
    Γ ⊢[PRAAx] zle (stackFeeSigned H S h r m X L k e t g)
      (stackFeeSigned H S h r m X L k e t' g) := by
  unfold stackFeeSigned
  let step : Groth (Q Γ) := zsl hH * (zsl hS * zsl hle)
  have hnn_step : Nonneg Γ step := nn_mul (nn_zsl hH) (nn_mul (nn_zsl hS) (nn_zsl hle))
  refine zle_of_comb (step + step) ?_ (nn_add hnn_step hnn_step)
  simp only [step, zsl_def, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat,
    Q.mk_succ, Q.mk_zero, map_add, map_one, map_zero]
  ring

/-- **Embedded `Accounting.optimal_stack` (`lean/Accounting.lean` lines 38–40)**:
From `mu = mu' + enlargement` and `beta' ≤ beta + enlargement`, derives
`mu' + beta' ≤ mu + beta`. -/
theorem optimal_stack (mu mu' beta beta' enlargement : ZT n)
    (incl : Γ ⊢[PRAAx] ZT.eq mu (mu' + enlargement))
    (cost : Γ ⊢[PRAAx] zle beta' (beta + enlargement)) :
    Γ ⊢[PRAAx] zle (mu' + beta') (mu + beta) := by
  have hincl := ZT.toZ_eq incl
  refine zle_of_comb (zsl cost) ?_ (nn_zsl cost)
  simp only [zsl_def, ZT.toZ_add] at hincl ⊢
  linear_combination hincl

/-- **Embedded `Accounting.scalar_eleven` (`lean/Accounting.lean` lines 42–56)**:
From `0 < r`, `10 * v ≤ 11 * r`, `r ≤ v`, `0 ≤ main + loss`, `0 ≤ loss`, and
`v * (main - 3 * loss) + 2 * r * gains ≤ r * (main - amount + loss + 2 * gains) + 2 * (v * (3 * loss))`,
derives `amount ≤ 11 * loss` in `Prf PRAAx`. -/
theorem scalar_eleven (v r main loss gains amount : ZT n)
    (rp : Γ ⊢[PRAAx] zlt (ZT.ofNat zero) r)
    (cover : Γ ⊢[PRAAx] zle (ZT.ofNat (num 10) * v) (ZT.ofNat (num 11) * r))
    (rv : Γ ⊢[PRAAx] zle r v)
    (positive : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (main + loss))
    (hl : Γ ⊢[PRAAx] zle (ZT.ofNat zero) loss)
    (long : Γ ⊢[PRAAx] zle
      (v * (main - ZT.ofNat (num 3) * loss) + ZT.ofNat two * r * gains)
      (r * (main - amount + loss + ZT.ofNat two * gains) +
        ZT.ofNat two * (v * (ZT.ofNat (num 3) * loss)))) :
    Γ ⊢[PRAAx] zle amount (ZT.ofNat (num 11) * loss) := by
  refine zle_cancel_pos_left rp ?_
  let z : Groth (Q Γ) := zsl long + zsl rv * zsl positive + zsl cover * zsl hl
  have hnn : Nonneg Γ z :=
    nn_add (nn_add (nn_zsl long) (nn_mul (nn_zsl rv) (nn_zsl positive)))
      (nn_mul (nn_zsl cover) (nn_zsl hl))
  refine zle_of_comb z ?_ hnn
  simp only [z, zsl_def, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_ofNat]
  ipra_simps
  ring

/-- **Embedded `Accounting.net_of_split` (`lean/Accounting.lean` lines 60–71)**:
Finite mesh assembly of the final price inequality:
from `0 ≤ E`, `0 ≤ F`, `0 ≤ P`, `A ≤ U`, `D * W ≤ P * F * B`, `E * (U + B - L) ≤ G`, and
`F * G ≤ D * r * (m * c * J - E * a * c * l)`, derives
`E * (P * F * (A - L) + D * W) ≤ D * P * r * (m * c * J - E * a * c * l)`. -/
theorem net_of_split (E F D P r m c J a l A W L U B G : ZT n)
    (hE : Γ ⊢[PRAAx] zle (ZT.ofNat zero) E)
    (hF : Γ ⊢[PRAAx] zle (ZT.ofNat zero) F)
    (hP : Γ ⊢[PRAAx] zle (ZT.ofNat zero) P)
    (arch : Γ ⊢[PRAAx] zle A U)
    (prices : Γ ⊢[PRAAx] zle (D * W) (P * F * B))
    (room : Γ ⊢[PRAAx] zle (E * (U + B - L)) G)
    (target : Γ ⊢[PRAAx] zle (F * G) (D * r * (m * c * J - E * a * c * l))) :
    Γ ⊢[PRAAx] zle (E * (P * F * (A - L) + D * W))
      (D * P * r * (m * c * J - E * a * c * l)) := by
  let z : Groth (Q Γ) :=
    zsl hP * zsl target +
    zsl hP * (zsl hF * zsl room) +
    zsl hE * zsl prices +
    zsl hE * (zsl hP * (zsl hF * zsl arch))
  have hnn : Nonneg Γ z :=
    nn_add
      (nn_add
        (nn_add (nn_mul (nn_zsl hP) (nn_zsl target))
          (nn_mul (nn_zsl hP) (nn_mul (nn_zsl hF) (nn_zsl room))))
        (nn_mul (nn_zsl hE) (nn_zsl prices)))
      (nn_mul (nn_zsl hE) (nn_mul (nn_zsl hP) (nn_mul (nn_zsl hF) (nn_zsl arch))))
  refine zle_of_comb z ?_ hnn
  simp only [z, zsl_def, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_ofNat,
    Q.mk_zero, map_zero]
  ring

/-! ## Section 3: Embedded Filtered Determinant & Tariff Selection (`lean/Selection.lean`) -/

/-- **Embedded `Selection.filtered_mono` (`lean/Selection.lean` lines 9–10)**:
`e' - e ≤ t - t' ⟹ e' + t' ≤ e + t`. -/
theorem filtered_mono (e e' t t' : ZT n)
    (image : Γ ⊢[PRAAx] zle (e' - e) (t - t')) :
    Γ ⊢[PRAAx] zle (e' + t') (e + t) := by
  refine zle_of_comb (zsl image) ?_ (nn_zsl image)
  simp only [zsl_def, ZT.toZ_add, ZT.toZ_sub]
  ring

/-- **Embedded `Selection.filtered_quotient` (`lean/Selection.lean` lines 12–14)**:
`ordJ = ordDY + ordS` and `t = ordT - ordS` give `ordDY - t = ordJ - ordT`. -/
theorem filtered_quotient (ordJ ordT ordDY ordS t : ZT n)
    (proj : Γ ⊢[PRAAx] ZT.eq ordJ (ordDY + ordS))
    (cost : Γ ⊢[PRAAx] ZT.eq t (ordT - ordS)) :
    Γ ⊢[PRAAx] ZT.eq (ordDY - t) (ordJ - ordT) := by
  have hp := ZT.toZ_eq proj
  have hc := ZT.toZ_eq cost
  refine ZT.derive ?_
  simp only [ZT.toZ_sub, ZT.toZ_add] at hp hc ⊢
  linear_combination -hp - hc

/-- **Embedded `Selection.defect_nonneg` (`lean/Selection.lean` lines 16–18)**:
`ordT + ordB = ordTY + ordN` and `ordS ≤ ordN` give `ordTY - (ordT - ordS) ≤ ordB`. -/
theorem defect_nonneg (ordB ordT ordTY ordN ordS : ZT n)
    (proj : Γ ⊢[PRAAx] ZT.eq (ordT + ordB) (ordTY + ordN))
    (incl : Γ ⊢[PRAAx] zle ordS ordN) :
    Γ ⊢[PRAAx] zle (ordTY - (ordT - ordS)) ordB := by
  have hp := ZT.toZ_eq proj
  refine zle_of_comb (zsl incl) ?_ (nn_zsl incl)
  simp only [zsl_def, ZT.toZ_add, ZT.toZ_sub] at hp ⊢
  linear_combination hp

/-- **Embedded `Selection.tariff` (`lean/Selection.lean` lines 20–27)**:
For `0 < a`, `a * ((k - 1) + w) + b < c`, and `c ≤ a * (v + w) + b`, derives `k ≤ v` in `Prf PRAAx`. -/
theorem tariff_le (a b c w k v : ZT n)
    (ha : Γ ⊢[PRAAx] zlt (ZT.ofNat zero) a)
    (lhs : Γ ⊢[PRAAx] zlt (a * ((k - ZT.ofNat one) + w) + b) c)
    (est : Γ ⊢[PRAAx] zle c (a * (v + w) + b)) :
    Γ ⊢[PRAAx] zle k v := by
  refine .orE (zle_or_zlt k v) Prf.hyp0 ?_
  let Δ := zlt v k :: Γ
  have hgt : Δ ⊢[PRAAx] zle (v + ZT.ofNat one) k := Prf.hyp0
  have ha' : Δ ⊢[PRAAx] zle (ZT.ofNat zero + ZT.ofNat one) a := ha.wk
  have hlhs' : Δ ⊢[PRAAx] zle ((a * ((k - ZT.ofNat one) + w) + b) + ZT.ofNat one) c := lhs.wk
  have hest' : Δ ⊢[PRAAx] zle c (a * (v + w) + b) := est.wk
  let z : Groth (Q Δ) := zsl hlhs' + zsl hest' + zsl ha' * zsl hgt + zsl hgt
  have hnn : Nonneg Δ z :=
    nn_add
      (nn_add (nn_add (nn_zsl hlhs') (nn_zsl hest'))
        (nn_mul (nn_zsl ha') (nn_zsl hgt)))
      (nn_zsl hgt)
  refine false_of_comb z ?_ hnn _
  simp only [z, zsl_def, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_ofNat,
    Q.mk_zero, Q.mk_one, map_zero, map_one]
  ring

end LeanProofs.IPRA.Foundations.SignedPriceAccounting
