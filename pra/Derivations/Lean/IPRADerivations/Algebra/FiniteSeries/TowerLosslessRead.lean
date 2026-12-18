import IPRADerivations.Foundations.CeilingDivision
import IPRADerivations.Algebra.FiniteSeries.TowerRingIso
import IPRADerivations.Algebra.FiniteSeries.WordIndex

/-! # Lossless Top-Slot Read (`fr:prop:top`), Root-Weight Power Reduction, and `word_read` Regression

Embedded iPRA (`Γ ⊢[PRAAx] ...`) formalization of:
1. **`Frontier.top_slot` and Root-Weight Power Reduction (`sections/rh_words.tex` lines 171–188,
   `lean/Frontier.lean` lines 50–57)**:
   - `top_slot_div_mod`: `H + pred D = D * ceilDiv H D + topSlotRem H D` with `topSlotRem H D < D`.
   - `coeff_power_scale_nat`, `coeff_power_period_multiple`, `coeff_power_top_slot`:
     whenever `X^D = p • U` in `[Coefficients]`,
     `X^(H + pred D) = p^k • (U^k * X^r)` with `k = ceilDiv H D` and `r = topSlotRem H D < D`.
2. **General `X^m`-Shift Formula and Proposition `fr:prop:top` ("A lossless read",
   `sections/rh_words.tex` lines 189–196)**:
   - `tower_e_digits_mul_X_pow`: for any `m < D` and `c ∈ 𝒜'` (`U₀ = ι(u_E) ∈ E`), multiplying by
     `X^m` shifts `E`-digits `0 .. D - 1 - m` losslessly into `m .. D - 1` and wraps digits
     `D - m .. D - 1` into `0 .. m - 1` multiplied by `p • u_E`.
   - `tower_lossless_top_slot` (Proposition `fr:prop:top`, general case with higher `X`-slots):
     at `m = pred D`, the top `X^(D-1)` slot of `X^(D-1) · c` equals the constant `E`-slot
     `entry (towerEDigits ... c) zero` without `p`-adic valuation loss, while every higher slot
     `1 ≤ j < D` lands in slot `j - 1 < D - 1` scaled by `p • u_E`.
   - `tower_e_digits_base` and `tower_lossless_base_read` (Proposition `fr:prop:top`, `c = ι(e₀) ∈ E`):
     all `a` base coordinates of `e₀ ∈ E` are recovered losslessly in the top `X^(D-1)` slot while
     all lower slots `j < pred D` vanish.
   - `tower_full_vector_one_unit_loss`: for any unit `(U₀, V)` (`U₀ · V = 1`, even when `U₀ ∉ E`),
     `(X · V) · X^(D-1) = p • 1`, so multiplying `X^(D-1) · c` by `X · V` scales every `E`-digit of
     `c` by at most one valuation unit `p`.
3. **Two-Variable `p = 3, X^8 = 3, d = 4` Address-`112` Regression (`tests/word_read.py`
   `test_worked_example` lines 111–118, `sections/rh_words.tex` line 144)**:
   - `word_read_address_112_regression`: verifies `wordIndex 4 2 12 4 = 112`,
     `quo 112 25 = 4 ∧ rem 112 25 = 12`, `raw = 54 · 1` normalized by `X^28` yields `1458 · X^4`
     with scalar slot `0` vanishing (`entry normalized 0 = 0`, `entry normalized 4 = 1458`),
     twisting by `X^7` yields `4374 · X^3` (`quo 4374 (3^4) = 54`, `rem 4374 (3^4) = 0`), and
     direct `X^7` top-slot multiplication reads `54` in slot `7` with zero `3`-adic loss.

All declarations live in `Algebra/FiniteSeries` outside `GRH/` with zero `GRH` imports.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.CeilingDivision (ceilDiv subst_ceilDiv)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (entry_congr sequence_congr_bounded packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis
  (basis subst_basis generatorRelation subst_generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector scalar_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSelectedDeterminant (residue_word_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicUnitReading (power_digit)
open MonicCoefficients (monic_unit_action generator_power)

open private all_scale_at all_scale_eq_at all_scale_shift all_scale_eq_shift
  tower_shift_x_zero tower_shift_x_succ from IPRADerivations.Algebra.FiniteSeries.TowerRingIso

/-! ## Section 1: Embedded `Frontier.top_slot` and Root-Weight Power Reduction -/

section TopSlotPowerReduction

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Remainder `r = (H + (D - 1)) mod D` accompanying `k = ceilDiv H D = ⌊(H + (D - 1)) / D⌋`. -/
def topSlotRem (H D : PTm n) : PTm n := rem (H + pred D) D
ipra_subst topSlotRem

/-- **Embedded `Frontier.top_slot` (`lean/Frontier.lean` lines 50–57, `sections/rh_words.tex`
line 187)**:
For `D ≥ 1`, `H + pred D = D * ceilDiv H D + topSlotRem H D` with `topSlotRem H D < D`. -/
theorem top_slot_div_mod (H D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx]
      (H + pred D ≐ D * ceilDiv H D + topSlotRem H D) ⋏
      lt (topSlotRem H D) D ⋏
      (topSlotRem H D ≐ monus (H + pred D) (D * ceilDiv H D)) := by
  have hDp : Γ ⊢[PRAAx] D ≐ succ (pred D) := Common.pos_of_one_le hD
  have hdm := div_mod_at (x := H + pred D) hDp
  have heq : Γ ⊢[PRAAx] H + pred D ≐ D * ceilDiv H D + topSlotRem H D := hdm.andE₁
  have hlt : Γ ⊢[PRAAx] lt (topSlotRem H D) D := hdm.andE₂
  have hmon : Γ ⊢[PRAAx] topSlotRem H D ≐ monus (H + pred D) (D * ceilDiv H D) :=
    (add_monus' (topSlotRem H D) (D * ceilDiv H D)).eqSymm.eqTrans
      (congrMonus heq.eqSymm (.eqRefl _))
  exact .andI heq (.andI hlt hmon)

/-- Specialized tag exponent `H_i = (D - 1) * d + (p + 1) * i` (`sections/rh_words.tex` line 172):
`H_i + (D - 1) = D * ceilDiv H_i D + topSlotRem H_i D` with `topSlotRem H_i D < D`. -/
theorem top_slot_tag_decomposition (D d p i : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    let H := pred D * d + (p + one) * i
    let k := ceilDiv H D
    let r := topSlotRem H D
    Γ ⊢[PRAAx] (H + pred D ≐ D * k + r) ⋏ lt r D := by
  intro H k r
  have h := top_slot_div_mod H D hD
  exact .andI h.andE₁ h.andE₂.andE₁

section CoeffPowerTopSlot

variable [Coefficients]

/-- Natural scalar powers commute with `coeffPower`: `(s • U)^k = s^k • U^k`. -/
theorem coeff_power_scale_nat (q F R S s U k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffScale q F s U) k ≐
      coeffScale q F (pw s k) (coeffPower q F R S U k) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct k using [subst_coeffPower, subst_coeffScale, pw]
  · refine (coeff_power_zero q F R S _).eqTrans ?_
    have h0 : Γ ⊢[PRAAx] coeffScale q F (pw s zero) (coeffPower q F R S U zero) ≐
        coeffUnit q F R S := by
      ipra_rw [pw_zero s, coeff_power_zero q F R S U] using [subst_coeffScale]
      exact (scalar_right_congr q F one (unit_square q F R S hq hF hR).eqSymm).eqTrans
        ((one_product q F R S _ _ pos).eqTrans (unit_square q F R S hq hF hR))
    exact h0.eqSymm
  · ipra_step [ih] with [pos, hF] using [subst_coeffPower, subst_coeffScale, pw]
    ipra_scope m sh Δ shifting [q, F, R, S, s, U]
    refine (coeff_power_succ q' F' R' S' _ m).eqTrans ?_
    refine (mul_pair_congr q' F' R' S' ih (.eqRefl _)).eqTrans ?_
    refine (coeff_scalar_left q' F' R' S' (pw s' m) _ _ pos).eqTrans ?_
    refine (scalar_right_congr q' F' (pw s' m)
      (coeff_scalar_right q' F' R' S' s' _ U' pos hF)).eqTrans ?_
    refine (scale_mul q' F' (pw s' m) s' _ pos).eqTrans ?_
    have hpw : Δ ⊢[PRAAx] pw s' m * s' ≐ pw s' (succ m) := (pw_succ s' m).eqSymm
    have hsc : Δ ⊢[PRAAx] coeffScale q' F' (pw s' m * s')
        (coeffMul q' F' R' S' (coeffPower q' F' R' S' U' m) U') ≐
        coeffScale q' F' (pw s' (succ m)) (coeffPower q' F' R' S' U' (succ m)) := by
      ipra_congr (coeffScale (var 0) (var 1) (var 2) (var 3) : PTm 4) with
        [.eqRefl q', .eqRefl F', hpw, (coeff_power_succ q' F' R' S' U' m).eqSymm]
    exact hsc

/-- Whenever `X^D = p • U`, `X^(D * k) = p^k • U^k` for every `k`. -/
theorem coeff_power_period_multiple (q F R S X U D p k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U) :
    Γ ⊢[PRAAx] coeffPower q F R S X (D * k) ≐
      coeffScale q F (pw p k) (coeffPower q F R S U k) :=
  (coeff_power_mul q F R S X D k hq hF hR).eqTrans
    ((coeff_power_congr q F R S root (.eqRefl k)).eqTrans
      (coeff_power_scale_nat q F R S p U k hq hF hR))

/-- **Root-Weight Power Identity (`sections/rh_words.tex` eq. (177))**:
For `D ≥ 1` and `X^D = p • U`, setting `k = ceilDiv H D` and `r = topSlotRem H D < D` gives
`X^(H + pred D) = p^k • (U^k * X^r)`. -/
theorem coeff_power_top_slot (q F R S X U D p H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D)
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U) :
    let k := ceilDiv H D
    let r := topSlotRem H D
    Γ ⊢[PRAAx]
      (coeffPower q F R S X (H + pred D) ≐
        coeffScale q F (pw p k)
          (coeffMul q F R S (coeffPower q F R S U k) (coeffPower q F R S X r))) ⋏
      lt r D := by
  intro k r
  have pos := le_trans Common.one_le_two hq
  have hts := top_slot_div_mod H D hD
  have hpow : Γ ⊢[PRAAx] coeffPower q F R S X (H + pred D) ≐
      coeffScale q F (pw p k)
        (coeffMul q F R S (coeffPower q F R S U k) (coeffPower q F R S X r)) :=
    (coeff_power_congr q F R S (.eqRefl X) hts.andE₁).eqTrans
      ((coeff_power_add q F R S X (D * k) r hq hF hR).eqTrans
        ((mul_pair_congr q F R S
          (coeff_power_period_multiple q F R S X U D p k hq hF hR root) (.eqRefl _)).eqTrans
          (coeff_scalar_left q F R S (pw p k) _ _ pos)))
  exact .andI hpow hts.andE₂.andE₁

end CoeffPowerTopSlot

end TopSlotPowerReduction

/-! ## Section 2: General `X^m`-Shift Formula and Proposition `fr:prop:top` ("A Lossless Read") -/

section LosslessTowerRead

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Parameter code `⟨⟨⟨q, a⟩, ⟨R0, S0⟩⟩, ⟨⟨p, D⟩, ⟨uE, ⟨m, B⟩⟩⟩⟩` for `towerShiftXPow`. -/
def towerShiftXPowData (q a R0 S0 p D uE m B : PTm n) : PTm n :=
  pairT (pairT (pairT q a) (pairT R0 S0)) (pairT (pairT p D) (pairT uE (pairT m B)))
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
ipra_subst towerShiftXPowData

/-- `PTm 2` body for `towerShiftXPow`:
if `j < m` (`sg (monus m j) = 1`), returns `p • (uE * B_{D + j - m})`;
if `m ≤ j` (`sg (monus m j) = 0`), returns `1 • B_{j - m}`. -/
def towerShiftXPowBody : PTm 2 :=
  let b1 := fstT (var 1)
  let qa := fstT b1
  let q := fstT qa
  let a := sndT qa
  let r0s0 := sndT b1
  let b2 := sndT (var 1)
  let pD := fstT b2
  let p := fstT pD
  let D := sndT pD
  let uEmB := sndT b2
  let uE := fstT uEmB
  let mB := sndT uEmB
  let m := fstT mB
  let B := sndT mB
  let low := coeffScale q a p
    (coeffMul q a (fstT r0s0) (sndT r0s0) uE (entry B (monus (D + var 0) m)))
  let high := coeffScale q a one (entry B (monus (var 0) m))
  select (sg (monus m (var 0))) high low

/-- Closed-form `E`-digit sequence obtained by multiplying `B ∈ E^D` by `X^m` (`m < D`). -/
def towerShiftXPow (q a R0 S0 p D uE m B : PTm n) : PTm n :=
  sequence towerShiftXPowBody D (towerShiftXPowData q a R0 S0 p D uE m B)
omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
ipra_subst towerShiftXPow [subst_sequence, subst_towerShiftXPowData]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem towerShiftXPowBody_at (q a R0 S0 p D uE m B j : PTm n) :
    Γ ⊢[PRAAx] inst2 towerShiftXPowBody j (towerShiftXPowData q a R0 S0 p D uE m B) ≐
      select (sg (monus m j))
        (coeffScale q a one (entry B (monus j m)))
        (coeffScale q a p (coeffMul q a R0 S0 uE (entry B (monus (D + j) m)))) := by
  ipra_eval [towerShiftXPowBody, towerShiftXPowData, subst_select, subst_coeffScale,
    subst_coeffMul, subst_entry]

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
theorem tower_shift_x_pow_low (q a R0 S0 p D uE m B j : PTm n)
    (hjD : Γ ⊢[PRAAx] lt j D) (hjm : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (towerShiftXPow q a R0 S0 p D uE m B) j ≐
      coeffScale q a p (coeffMul q a R0 S0 uE (entry B (monus (D + j) m))) := by
  have hsg1 : Γ ⊢[PRAAx] sg (monus m j) ≐ one :=
    Common.sg_of_one_le (Common.one_le_monus_of_lt j m hjm)
  exact (sequence_decode towerShiftXPowBody hjD).eqTrans
    ((towerShiftXPowBody_at q a R0 S0 p D uE m B j).eqTrans (select_one _ _ _ hsg1))

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
theorem tower_shift_x_pow_high (q a R0 S0 p D uE m B j : PTm n)
    (hjD : Γ ⊢[PRAAx] lt j D) (hmj : Γ ⊢[PRAAx] le m j) :
    Γ ⊢[PRAAx] entry (towerShiftXPow q a R0 S0 p D uE m B) j ≐
      coeffScale q a one (entry B (monus j m)) := by
  have hsg0 : Γ ⊢[PRAAx] sg (monus m j) ≐ zero := (Common.congrSg hmj).eqTrans sg_zero
  exact (sequence_decode towerShiftXPowBody hjD).eqTrans
    ((towerShiftXPowBody_at q a R0 S0 p D uE m B j).eqTrans (select_zero _ _ _ hsg0))

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem tower_shift_x_pow_entry_red (q a R0 S0 p D uE m B j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hjD : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] coeffScale q a one (entry (towerShiftXPow q a R0 S0 p D uE m B) j) ≐
      entry (towerShiftXPow q a R0 S0 p D uE m B) j := by
  have h1s (s : PTm n) (X : PTm n) :
      Γ ⊢[PRAAx] coeffScale q a one (coeffScale q a s X) ≐ coeffScale q a s X :=
    (scale_mul q a one s X hq).eqTrans
      (by ipra_congr (coeffScale (var 0) (var 1) (var 2) (var 3) : PTm 4)
            with [.eqRefl q, .eqRefl a, one_mul s, .eqRefl X])
  ipra_cases (lt_or_le j m) as [hlt, hge] with [hq, hjD]
  · have he := tower_shift_x_pow_low q a R0 S0 p D uE m B j hjD hlt
    exact (scalar_right_congr q a one he).eqTrans ((h1s p _).wk.eqTrans he.eqSymm)
  · have he := tower_shift_x_pow_high q a R0 S0 p D uE m B j hjD hge
    exact (scalar_right_congr q a one he).eqTrans ((h1s one _).wk.eqTrans he.eqSymm)

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem tower_shift_x_pow_zero_eq (q a R0 S0 p D uE B : PTm n) :
    Γ ⊢[PRAAx] towerShiftXPow q a R0 S0 p D uE zero B ≐ jetScale q a D one B := by
  refine sequence_congr_bounded towerShiftXPowBody jetScaleBody D _ _ ?_
  ipra_enter [hj] using [subst_towerShiftXPowData, subst_jetScaleData]
  ipra_scope j sh Δ shifting [q, a, R0, S0, p, D, uE, B]
  have h0j : Δ ⊢[PRAAx] le zero j := zero_le j
  have hsg0 : Δ ⊢[PRAAx] sg (monus zero j) ≐ zero := (Common.congrSg h0j).eqTrans sg_zero
  refine (towerShiftXPowBody_at q' a' R0' S0' p' D' uE' zero B' j).eqTrans ?_
  refine (select_zero _ _ _ hsg0).eqTrans ?_
  have hB : Δ ⊢[PRAAx] coeffScale q' a' one (entry B' (monus j zero)) ≐
      coeffScale q' a' one (entry B' j) :=
    scalar_right_congr q' a' one (entry_congr (.eqRefl B') (monus_zero j))
  exact hB.eqTrans (jet_scale_body q' a' one B' j).eqSymm

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem tower_shift_x_pow_succ_eq (q a R0 S0 p D uE m B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] le one a) (hmD : Γ ⊢[PRAAx] lt (succ m) D) :
    Γ ⊢[PRAAx] towerShiftXPow q a R0 S0 p D uE (succ m) B ≐
      towerShiftX q a R0 S0 p D uE (towerShiftXPow q a R0 S0 p D uE m B) := by
  let prev := towerShiftXPow q a R0 S0 p D uE m B
  have hD1 : Γ ⊢[PRAAx] le one D := le_trans (Common.one_le_succ m) (le_of_lt hmD)
  have hDp : Γ ⊢[PRAAx] D ≐ succ (pred D) := Common.pos_of_one_le hD1
  have hm_le_pD : Γ ⊢[PRAAx] le m (pred D) := by ipra_le! with [hmD, hDp]
  have hpD_lt_D : Γ ⊢[PRAAx] lt (pred D) D := by ipra_le! with [hDp]
  have hprev_top : Γ ⊢[PRAAx] entry prev (pred D) ≐
      coeffScale q a one (entry B (monus (pred D) m)) :=
    tower_shift_x_pow_high q a R0 S0 p D uE m B (pred D) hpD_lt_D hm_le_pD
  have hmon0 : Γ ⊢[PRAAx] monus (D + zero) (succ m) ≐ monus (pred D) m :=
    (congrMonus ((add_zero D).eqTrans hDp) (.eqRefl (succ m))).eqTrans
      (succ_monus_succ (pred D) m)
  have hrow0 : Γ ⊢[PRAAx]
      coeffScale q a p (coeffMul q a R0 S0 uE (entry B (monus (D + zero) (succ m)))) ≐
      coeffScale q a p (coeffMul q a R0 S0 uE (entry prev (pred D))) := by
    refine (scalar_right_congr q a p
      (mul_pair_congr q a R0 S0 (.eqRefl uE) (entry_congr (.eqRefl B) hmon0))).eqTrans ?_
    have hrhs : Γ ⊢[PRAAx] coeffScale q a p (coeffMul q a R0 S0 uE (entry prev (pred D))) ≐
        coeffScale q a p (coeffMul q a R0 S0 uE (entry B (monus (pred D) m))) :=
      (scalar_right_congr q a p
        ((mul_pair_congr q a R0 S0 (.eqRefl uE) hprev_top).eqTrans
          ((coeff_scalar_right q a R0 S0 one uE _ hq ha).eqTrans
            (one_product q a R0 S0 uE _ hq))))
    exact hrhs.eqSymm
  dsimp only [prev] at hrow0 ⊢
  refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [hj] with [hq, hD1, hmD, hrow0] using
    [subst_entry, subst_towerShiftXPow, subst_towerShiftX, subst_coeffScale, subst_coeffMul]
  ipra_scope j sh Δ shifting [q, a, R0, S0, p, D, uE, m, B]
  let prev' := towerShiftXPow q' a' R0' S0' p' D' uE' m' B'
  have h0D' : Δ ⊢[PRAAx] lt zero D' := lt_of_lt_of_le (le_refl one) hD1
  ipra_cases (zero_or_succ j) as [hz, hs] with [hq, h0D', hj, hrow0]
  · have h0sm : (j ≐ zero) :: Δ ⊢[PRAAx] lt zero (succ m') := Common.one_le_succ m'
    have hL : (j ≐ zero) :: Δ ⊢[PRAAx]
        entry (towerShiftXPow q' a' R0' S0' p' D' uE' (succ m') B') j ≐
        coeffScale q' a' p' (coeffMul q' a' R0' S0' uE' (entry B' (monus (D' + zero) (succ m')))) :=
      (entry_congr (.eqRefl _) hz).eqTrans
        (tower_shift_x_pow_low q' a' R0' S0' p' D' uE' (succ m') B' zero h0D' h0sm)
    have hR0 : (j ≐ zero) :: Δ ⊢[PRAAx]
        entry (towerShiftX q' a' R0' S0' p' D' uE' prev') j ≐
        coeffScale q' a' p' (coeffMul q' a' R0' S0' uE' (entry prev' (pred D'))) :=
      (entry_congr (.eqRefl _) hz).eqTrans
        (tower_shift_x_zero q' a' R0' S0' p' D' uE' prev' h0D')
    exact hL.eqTrans (hrow0.eqTrans hR0.eqSymm)
  · have hsj_lt_D : (j ≐ succ (pred j)) :: Δ ⊢[PRAAx] lt (succ (pred j)) D' :=
      lt_congr hs (.eqRefl D') hj
    have hpj_lt_D : (j ≐ succ (pred j)) :: Δ ⊢[PRAAx] lt (pred j) D' :=
      lt_of_lt_of_le (Common.lt_succ_of_le (le_refl (pred j))) (le_of_lt hsj_lt_D)
    have hR_step : (j ≐ succ (pred j)) :: Δ ⊢[PRAAx]
        entry (towerShiftX q' a' R0' S0' p' D' uE' prev') j ≐ entry prev' (pred j) :=
      (entry_congr (.eqRefl _) hs).eqTrans
        ((tower_shift_x_succ q' a' R0' S0' p' D' uE' prev' (pred j) hsj_lt_D).eqTrans
          (tower_shift_x_pow_entry_red q' a' R0' S0' p' D' uE' m' B' (pred j) hq hpj_lt_D))
    ipra_cases (lt_or_le (pred j) m') as [hlt_pm, hge_pm] with [hs, hj, hsj_lt_D, hpj_lt_D, hR_step]
    · have hlt_jm : lt (pred j) m' :: (j ≐ succ (pred j)) :: Δ ⊢[PRAAx] lt j (succ m') :=
        lt_congr hs.eqSymm (.eqRefl (succ m')) (Common.succ_le_succ hlt_pm)
      have hmon_low : lt (pred j) m' :: (j ≐ succ (pred j)) :: Δ ⊢[PRAAx]
          monus (D' + j) (succ m') ≐ monus (D' + pred j) m' :=
        (congrMonus ((congrAdd (.eqRefl D') hs).eqTrans (add_succ D' (pred j)))
          (.eqRefl (succ m'))).eqTrans (succ_monus_succ (D' + pred j) m')
      have hL := tower_shift_x_pow_low q' a' R0' S0' p' D' uE' (succ m') B' j hj hlt_jm
      have hP := tower_shift_x_pow_low q' a' R0' S0' p' D' uE' m' B' (pred j) hpj_lt_D hlt_pm
      exact hL.eqTrans
        ((scalar_right_congr q' a' p'
          (mul_pair_congr q' a' R0' S0' (.eqRefl uE') (entry_congr (.eqRefl B') hmon_low))).eqTrans
          (hP.eqSymm.eqTrans hR_step.eqSymm))
    · have hge_jm : le m' (pred j) :: (j ≐ succ (pred j)) :: Δ ⊢[PRAAx] le (succ m') j :=
        le_congr (.eqRefl (succ m')) hs.eqSymm (Common.succ_le_succ hge_pm)
      have hmon_high : le m' (pred j) :: (j ≐ succ (pred j)) :: Δ ⊢[PRAAx]
          monus j (succ m') ≐ monus (pred j) m' :=
        (congrMonus hs (.eqRefl (succ m'))).eqTrans (succ_monus_succ (pred j) m')
      have hL := tower_shift_x_pow_high q' a' R0' S0' p' D' uE' (succ m') B' j hj hge_jm
      have hP := tower_shift_x_pow_high q' a' R0' S0' p' D' uE' m' B' (pred j) hpj_lt_D hge_pm
      exact hL.eqTrans
        ((scalar_right_congr q' a' one (entry_congr (.eqRefl B') hmon_high)).eqTrans
          (hP.eqSymm.eqTrans hR_step.eqSymm))

omit [PackedMonicCoefficients] in
/-- Action of `towerShiftXPow` (`m < D`) evaluates under `towerEEval` to multiplication by `X^m`. -/
theorem tower_e_eval_shift_X_pow (q F R S R0 S0 W X p a D U0 uE m B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a) (hm : Γ ⊢[PRAAx] lt m D)
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S W a))
    (hu : Γ ⊢[PRAAx] packedEval q F R S W a uE ≐ U0)
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0) :
    Γ ⊢[PRAAx] towerEEval q F R S W X a D (towerShiftXPow q a R0 S0 p D uE m B) ≐
      coeffMul q F R S (coeffPower q F R S X m) (towerEEval q F R S W X a D B) := by
  have pos := le_trans Common.one_le_two hq
  have hbase0 : Γ ⊢[PRAAx]
      towerEEval q F R S W X a D (towerShiftXPow q a R0 S0 p D uE zero B) ≐
      coeffMul q F R S (coeffPower q F R S X zero) (towerEEval q F R S W X a D B) := by
    have h0 := (tower_e_eval_congr q F R S (.eqRefl W) (.eqRefl X) (.eqRefl D)
      (tower_shift_x_pow_zero_eq q a R0 S0 p D uE B)).eqTrans
      ((tower_e_eval_scale q F R S W X a D one B pos hF).eqTrans
        (tower_e_eval_reduced q F R S W X a D B pos))
    have h1 : Γ ⊢[PRAAx]
        coeffMul q F R S (coeffPower q F R S X zero) (towerEEval q F R S W X a D B) ≐
        towerEEval q F R S W X a D B :=
      (mul_pair_congr q F R S (coeff_power_zero q F R S X) (.eqRefl _)).eqTrans
        ((monic_unit_action q F R S _ hq hF hR).eqTrans
          (tower_e_eval_reduced q F R S W X a D B pos))
    exact h0.eqTrans h1.eqSymm
  have hind : Γ ⊢[PRAAx] lt m D ⟶
      towerEEval q F R S W X a D (towerShiftXPow q a R0 S0 p D uE m B) ≐
      coeffMul q F R S (coeffPower q F R S X m) (towerEEval q F R S W X a D B) := by
    ipra_induct m using [subst_towerEEval, subst_towerShiftXPow, subst_coeffMul, subst_coeffPower]
    · exact .impI hbase0.wk
    · ipra_step [ih] with [hq, hF, hR, pos, hD, ha, hom, hu, root] using
        [subst_towerEEval, subst_towerShiftXPow, subst_coeffMul, subst_coeffPower,
         subst_coeffHom, subst_packedEvalData, subst_packedEval, subst_coeffScale, pw]
      ipra_scope i sh Δ shifting [q, F, R, S, R0, S0, W, X, p, a, D, U0, uE, B]
      refine .impI ?_
      let Δs := lt (succ i) D' :: Δ
      have hi_lt : Δs ⊢[PRAAx] lt i D' :=
        lt_of_lt_of_le (Common.lt_succ_of_le (le_refl i)) (le_of_lt Prf.hyp0)
      have ih_i : Δs ⊢[PRAAx]
          towerEEval q' F' R' S' W' X' a' D' (towerShiftXPow q' a' R0' S0' p' D' uE' i B') ≐
          coeffMul q' F' R' S' (coeffPower q' F' R' S' X' i) (towerEEval q' F' R' S' W' X' a' D' B') :=
        ih.wk.impE hi_lt
      have hstep := (tower_e_eval_congr q' F' R' S' (.eqRefl W') (.eqRefl X') (.eqRefl D')
        (tower_shift_x_pow_succ_eq q' a' R0' S0' p' D' uE' i B' pos.wk ha.wk Prf.hyp0)).eqTrans
        ((tower_e_eval_shift_X q' F' R' S' R0' S0' W' X' p' a' D' U0' uE' _
          hq.wk hF.wk hR.wk hD.wk hom.wk hu.wk root.wk).eqTrans
          (mul_pair_congr q' F' R' S' (.eqRefl X') ih_i))
      have hassoc : Δs ⊢[PRAAx]
          coeffMul q' F' R' S' X'
            (coeffMul q' F' R' S' (coeffPower q' F' R' S' X' i)
              (towerEEval q' F' R' S' W' X' a' D' B')) ≐
          coeffMul q' F' R' S' (coeffPower q' F' R' S' X' (succ i))
            (towerEEval q' F' R' S' W' X' a' D' B') :=
        (coeff_mul_assoc q' F' R' S' X' _ _ hq.wk hF.wk hR.wk).eqSymm.eqTrans
          (mul_pair_congr q' F' R' S'
            ((coeff_mul_comm q' F' R' S' X' _ pos.wk hF.wk).eqTrans
              (coeff_power_succ q' F' R' S' X' i).eqSymm)
            (.eqRefl _))
      exact hstep.eqTrans hassoc
  exact hind.impE hm

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] in
private theorem all_high_at (D m A B t : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶ le (Syn.shift m) (var 0) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (monus (var 0) (Syn.shift m))))
    (htD : Γ ⊢[PRAAx] lt t D) (hmt : Γ ⊢[PRAAx] le m t) :
    Γ ⊢[PRAAx] entry A t ≐ entry B (monus t m) := by
  have h' := Prf.allE t h
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_le, subst_entry,
    PTm.subst_monus, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h'
  exact (h'.impE htD).impE hmt

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem all_low_shift (q a p R0 S0 D m uE A B : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift A) (var 0) ≐
        coeffScale (Syn.shift q) (Syn.shift a) (Syn.shift p)
          (coeffMul (Syn.shift q) (Syn.shift a) (Syn.shift R0) (Syn.shift S0)
            (Syn.shift uE) (entry (Syn.shift B) (monus (Syn.shift D + var 0) (Syn.shift m)))))) :
    Γ.map Fm.shift ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
      entry (Syn.shift (Syn.shift A)) (var 0) ≐
        coeffScale (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift a)) (Syn.shift (Syn.shift p))
          (coeffMul (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift a))
            (Syn.shift (Syn.shift R0)) (Syn.shift (Syn.shift S0))
            (Syn.shift (Syn.shift uE))
            (entry (Syn.shift (Syn.shift B))
              (monus (Syn.shift (Syn.shift D) + var 0) (Syn.shift (Syn.shift m)))))) := by
  simpa [Fm.shift, Syn.shift, Syn.subst_subst, Syn.subst_var, Syn.up,
    subst_entry, subst_coeffScale, subst_coeffMul, subst_lt,
    PTm.subst_monus, PTm.subst_add] using h.shift

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem all_low_at (q a p R0 S0 D m uE A B t : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift A) (var 0) ≐
        coeffScale (Syn.shift q) (Syn.shift a) (Syn.shift p)
          (coeffMul (Syn.shift q) (Syn.shift a) (Syn.shift R0) (Syn.shift S0)
            (Syn.shift uE) (entry (Syn.shift B) (monus (Syn.shift D + var 0) (Syn.shift m))))))
    (htm : Γ ⊢[PRAAx] lt t m) :
    Γ ⊢[PRAAx] entry A t ≐
      coeffScale q a p (coeffMul q a R0 S0 uE (entry B (monus (D + t) m))) := by
  have h' := Prf.allE t h
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_coeffScale, subst_coeffMul,
    PTm.subst_monus, PTm.subst_add,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h'
  exact h'.impE htm

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem all_top_low_shift (q a p R0 S0 M uE A B : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      entry (Syn.shift A) (var 0) ≐
        coeffScale (Syn.shift q) (Syn.shift a) (Syn.shift p)
          (coeffMul (Syn.shift q) (Syn.shift a) (Syn.shift R0) (Syn.shift S0)
            (Syn.shift uE) (entry (Syn.shift B) (succ (var 0)))))) :
    Γ.map Fm.shift ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift M)) ⟶
      entry (Syn.shift (Syn.shift A)) (var 0) ≐
        coeffScale (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift a)) (Syn.shift (Syn.shift p))
          (coeffMul (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift a))
            (Syn.shift (Syn.shift R0)) (Syn.shift (Syn.shift S0))
            (Syn.shift (Syn.shift uE))
            (entry (Syn.shift (Syn.shift B)) (succ (var 0))))) := by
  simpa [Fm.shift, Syn.shift, Syn.subst_subst, Syn.subst_var, Syn.up,
    subst_entry, subst_coeffScale, subst_coeffMul, subst_lt] using h.shift

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem all_top_low_at (q a p R0 S0 M uE A B t : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      entry (Syn.shift A) (var 0) ≐
        coeffScale (Syn.shift q) (Syn.shift a) (Syn.shift p)
          (coeffMul (Syn.shift q) (Syn.shift a) (Syn.shift R0) (Syn.shift S0)
            (Syn.shift uE) (entry (Syn.shift B) (succ (var 0))))))
    (ht : Γ ⊢[PRAAx] lt t M) :
    Γ ⊢[PRAAx] entry A t ≐
      coeffScale q a p (coeffMul q a R0 S0 uE (entry B (succ t))) := by
  have h' := Prf.allE t h
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_coeffScale, subst_coeffMul,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h'
  exact h'.impE ht

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem all_succ_zero_shift (q a M A : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      entry (Syn.shift A) (succ (var 0)) ≐ coeffZero (Syn.shift q) (Syn.shift a))) :
    Γ.map Fm.shift ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift M)) ⟶
      entry (Syn.shift (Syn.shift A)) (succ (var 0)) ≐
        coeffZero (Syn.shift (Syn.shift q)) (Syn.shift (Syn.shift a))) := by
  simpa [Fm.shift, Syn.shift, Syn.subst_subst, Syn.subst_var, Syn.up,
    subst_entry, subst_coeffZero, subst_lt] using h.shift

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients] in
private theorem all_succ_zero_at (q a M A t : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      entry (Syn.shift A) (succ (var 0)) ≐ coeffZero (Syn.shift q) (Syn.shift a)))
    (ht : Γ ⊢[PRAAx] lt t M) :
    Γ ⊢[PRAAx] entry A (succ t) ≐ coeffZero q a := by
  have h' := Prf.allE t h
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_coeffZero,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h'
  exact h'.impE ht

/-- **General `X^m`-Shift Formula on `towerEDigits` (`m < D`)**:
For any `c ∈ 𝒜'` (`U₀ = ι(u_E) ∈ E`) and `m < D`, multiplying `c` by `X^m` shifts slots
`0 .. D - 1 - m` losslessly into `m .. D - 1` and wraps slots `D - m .. D - 1` into `0 .. m - 1`
scaled by `p • u_E`. -/
theorem tower_e_digits_mul_X_pow (p k F N A D a R S R0 S0 S₂ T U0 uE Y X W C m c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hG : Γ ⊢[PRAAx] polyMonic (pw p k) two (weightedRoot (pw p k) zero zero) S₂ N
      (scalarImage (pw p k) two N A) a)
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p k) F
      (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F R S (basis (pw p k) F one) (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis (pw p k) F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F (basis (pw p k) F one) (coeffMul (pw p k) F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody (pw p k) a R0 S0 (pw p k) F R S
      (packedEvalData (pw p k) F R S W a))
    (huE : Γ ⊢[PRAAx] packedEval (pw p k) F R S W a uE ≐ U0)
    (hm : Γ ⊢[PRAAx] lt m D) :
    let q := pw p k
    let d := towerEDigits q F R S Y X C N A D a S₂ U0 p c k
    let dXm := towerEDigits q F R S Y X C N A D a S₂ U0 p
      (coeffMul q F R S (coeffPower q F R S X m) c) k
    Γ ⊢[PRAAx]
      Fm.all (lt (var 0) (Syn.shift D) ⟶ le (Syn.shift m) (var 0) ⟶
        entry (Syn.shift dXm) (var 0) ≐ entry (Syn.shift d) (monus (var 0) (Syn.shift m))) ⋏
      Fm.all (lt (var 0) (Syn.shift m) ⟶
        entry (Syn.shift dXm) (var 0) ≐
          coeffScale (Syn.shift q) (Syn.shift a) (Syn.shift p)
            (coeffMul (Syn.shift q) (Syn.shift a) (Syn.shift R0) (Syn.shift S0)
              (Syn.shift uE) (entry (Syn.shift d) (monus (Syn.shift D + var 0) (Syn.shift m))))) := by
  intro q d dXm
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR₀ := generator_relation_lt q F (substitutionVector q F N A D (coeffScale q F p U0)) posq
  have hR' : Γ ⊢[PRAAx] lt R (pw q F) := lt_congr hR.eqSymm (.eqRefl _) hR₀
  have hX' : Γ ⊢[PRAAx] X ≐ packedEval q F R S Y (succ a) A :=
    hX.eqTrans (packed_eval_point_congr q F R S (succ a) A hY.eqSymm)
  have hW' : Γ ⊢[PRAAx] W ≐ coeffAdd q F Y (coeffMul q F R S X C) :=
    hW.eqTrans (sum_congr q F hY.eqSymm (.eqRefl _))
  have ed := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C c hq hF hR' hD hFD size hG hX' hY hW' root
  have eXm := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C
    (coeffMul q F R S (coeffPower q F R S X m) c) hq hF hR' hD hFD size hG hX' hY hW' root
  let shP := towerShiftXPow q a R0 S0 p D uE m d
  have hmul_c : Γ ⊢[PRAAx] coeffScale q F one (coeffMul q F R S (coeffPower q F R S X m) c) ≐
      coeffMul q F R S (coeffPower q F R S X m) (coeffScale q F one c) :=
    (coeff_scalar_right q F R S one (coeffPower q F R S X m) c posq hF1).eqSymm
  have heq : Γ ⊢[PRAAx] towerEEval q F R S W X a D dXm ≐ towerEEval q F R S W X a D shP :=
    eXm.eqTrans ((hmul_c.eqTrans (mul_pair_congr q F R S (.eqRefl _) ed.eqSymm)).eqTrans
      (tower_e_eval_shift_X_pow q F R S R0 S0 W X p a D U0 uE m d
        hq hF1 hR' hD ha hm hom huE root).eqSymm)
  have hu : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift dXm) (var 0)) ≐
        coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift shP) (var 0))) :=
    tower_e_unique p k F N A D a R S T U0 X W C dXm shP
      hp hk hF hD ha hFD size haN lead high hR hX hW heq
  have hrd : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift d) (var 0)) ≐
        entry (Syn.shift d) (var 0)) :=
    tower_e_digits_reduced q F R S Y X C N A D a S₂ U0 p c k posq
  have hrdXm : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift dXm) (var 0)) ≐
        entry (Syn.shift dXm) (var 0)) :=
    tower_e_digits_reduced q F R S Y X C N A D a S₂ U0 p
      (coeffMul q F R S (coeffPower q F R S X m) c) k posq
  have hhigh : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶ le (Syn.shift m) (var 0) ⟶
      entry (Syn.shift dXm) (var 0) ≐ entry (Syn.shift d) (monus (var 0) (Syn.shift m))) := by
    ipra_enter [hjD, hmj] using [subst_entry]
    ipra_scope j sh1 Δ1 shifting [p, q, a, R0, S0, D, uE, m, d, dXm, shP]
    have hjm_lt_D : Δ1 ⊢[PRAAx] lt (monus j m') D' :=
      lt_of_le_of_lt (Common.monus_le_self j m') hjD
    have hrXm := all_scale_at q' a' D' dXm' j (all_scale_shift q a D dXm hrdXm).wk.wk hjD
    have hu_j := all_scale_eq_at q' a' D' dXm' shP' j (all_scale_eq_shift q a D dXm shP hu).wk.wk hjD
    have hr_jm := all_scale_at q' a' D' d' (monus j m') (all_scale_shift q a D d hrd).wk.wk hjm_lt_D
    dsimp only [shP', shP] at hu_j
    rw [Syn.shift, subst_towerShiftXPow] at hu_j
    have hsh_hi := tower_shift_x_pow_high q' a' R0' S0' p' D' uE' m' d' j hjD hmj
    have posq' : Δ1 ⊢[PRAAx] le one q' := (Order.shift_one_le posq).wk.wk
    exact hrXm.eqSymm.eqTrans
      (hu_j.eqTrans
        ((scalar_right_congr q' a' one hsh_hi).eqTrans
          ((coeff_scale_one_scale q' a' one (entry d' (monus j m')) posq').eqTrans hr_jm)))
  have hlow : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift dXm) (var 0) ≐
        coeffScale (Syn.shift q) (Syn.shift a) (Syn.shift p)
          (coeffMul (Syn.shift q) (Syn.shift a) (Syn.shift R0) (Syn.shift S0)
            (Syn.shift uE) (entry (Syn.shift d) (monus (Syn.shift D + var 0) (Syn.shift m))))) := by
    ipra_enter [hjm] with [hm] using [subst_entry, subst_coeffScale, subst_coeffMul]
    ipra_scope j sh1 Δ1 shifting [p, q, a, R0, S0, D, uE, m, d, dXm, shP]
    have hjD : Δ1 ⊢[PRAAx] lt j D' := lt_of_lt_of_le hjm (le_of_lt hm)
    have hrXm := all_scale_at q' a' D' dXm' j (all_scale_shift q a D dXm hrdXm).wk hjD
    have hu_j := all_scale_eq_at q' a' D' dXm' shP' j (all_scale_eq_shift q a D dXm shP hu).wk hjD
    dsimp only [shP', shP] at hu_j
    rw [Syn.shift, subst_towerShiftXPow] at hu_j
    have hsh_lo := tower_shift_x_pow_low q' a' R0' S0' p' D' uE' m' d' j hjD hjm
    have posq' : Δ1 ⊢[PRAAx] le one q' := (Order.shift_one_le posq).wk
    exact hrXm.eqSymm.eqTrans
      (hu_j.eqTrans
        ((scalar_right_congr q' a' one hsh_lo).eqTrans
          (coeff_scale_one_scale q' a' p' _ posq')))
  exact .andI hhigh hlow

/-- **Proposition `fr:prop:top` ("A Lossless Read", General Case with Higher `X`-Slots,
`sections/rh_words.tex` lines 189–194)**:
Multiplying any `c ∈ 𝒜'` (`U₀ = ι(u_E) ∈ E`) by `X^(D - 1)` places its constant `E`-slot
`entry (towerEDigits ... c) zero` directly into the top `X^(D - 1)` slot without valuation loss,
while every higher `E`-slot `1 ≤ j + 1 < D` is pushed down into slot `j < D - 1` scaled by `p • u_E`. -/
theorem tower_lossless_top_slot (p k F N A D a R S R0 S0 S₂ T U0 uE Y X W C c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hG : Γ ⊢[PRAAx] polyMonic (pw p k) two (weightedRoot (pw p k) zero zero) S₂ N
      (scalarImage (pw p k) two N A) a)
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p k) F
      (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F R S (basis (pw p k) F one) (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis (pw p k) F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F (basis (pw p k) F one) (coeffMul (pw p k) F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody (pw p k) a R0 S0 (pw p k) F R S
      (packedEvalData (pw p k) F R S W a))
    (huE : Γ ⊢[PRAAx] packedEval (pw p k) F R S W a uE ≐ U0) :
    let q := pw p k
    let d := towerEDigits q F R S Y X C N A D a S₂ U0 p c k
    let dTop := towerEDigits q F R S Y X C N A D a S₂ U0 p
      (coeffMul q F R S (coeffPower q F R S X (pred D)) c) k
    Γ ⊢[PRAAx]
      (entry dTop (pred D) ≐ entry d zero) ⋏
      Fm.all (lt (var 0) (Syn.shift (pred D)) ⟶
        entry (Syn.shift dTop) (var 0) ≐
          coeffScale (Syn.shift q) (Syn.shift a) (Syn.shift p)
            (coeffMul (Syn.shift q) (Syn.shift a) (Syn.shift R0) (Syn.shift S0)
              (Syn.shift uE) (entry (Syn.shift d) (succ (var 0))))) := by
  intro q d dTop
  let M := pred D
  have hDp : Γ ⊢[PRAAx] D ≐ succ M := Common.pos_of_one_le hD
  have hpD_lt : Γ ⊢[PRAAx] lt M D := by ipra_le! with [hDp]
  have hpow := tower_e_digits_mul_X_pow p k F N A D a R S R0 S0 S₂ T U0 uE Y X W C M c
    hp hk hF hD ha hFD size haN lead high hG hR hX hY hW root hom huE hpD_lt
  have htop : Γ ⊢[PRAAx] entry dTop M ≐ entry d zero :=
    (all_high_at D M dTop d M hpow.andE₁ hpD_lt (le_refl M)).eqTrans
      (entry_congr (.eqRefl d) (monus_self M))
  have hlow_sh := all_low_shift q a p R0 S0 D M uE dTop d hpow.andE₂
  have hlow : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      entry (Syn.shift dTop) (var 0) ≐
        coeffScale (Syn.shift q) (Syn.shift a) (Syn.shift p)
          (coeffMul (Syn.shift q) (Syn.shift a) (Syn.shift R0) (Syn.shift S0)
            (Syn.shift uE) (entry (Syn.shift d) (succ (var 0))))) := by
    ipra_enter [hj] with [hDp] using [subst_entry, subst_coeffScale, subst_coeffMul]
    ipra_scope j sh1 Δ1 shifting [q, a, p, R0, S0, D, M, uE, dTop, d]
    have hsum : Δ1 ⊢[PRAAx] D' + j ≐ M' + succ j :=
      (congrAdd hDp (.eqRefl j)).eqTrans (by dsimp only [M', sh1, Syn.shift]; ipra_ring)
    have hidx : Δ1 ⊢[PRAAx] monus (D' + j) M' ≐ succ j :=
      (congrMonus hsum (.eqRefl M')).eqTrans (add_monus' (succ j) M')
    have h1 := all_low_at q' a' p' R0' S0' D' M' uE' dTop' d' j hlow_sh.wk hj
    exact h1.eqTrans
      (scalar_right_congr q' a' p'
        (mul_pair_congr q' a' R0' S0' (.eqRefl uE') (entry_congr (.eqRefl d') hidx)))
  exact .andI htop hlow

/-- `E`-digits of a pure unramified base element `ι(e₀) = packedEval q F R S W a e₀`:
slot `0` is `1 • e₀` and all positive slots `1 ≤ j < D` vanish. -/
theorem tower_e_digits_base (p k F N A D a R S S₂ T U0 Y X W C e0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hG : Γ ⊢[PRAAx] polyMonic (pw p k) two (weightedRoot (pw p k) zero zero) S₂ N
      (scalarImage (pw p k) two N A) a)
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p k) F
      (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F R S (basis (pw p k) F one) (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis (pw p k) F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F (basis (pw p k) F one) (coeffMul (pw p k) F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0) :
    let q := pw p k
    let d := towerEDigits q F R S Y X C N A D a S₂ U0 p (packedEval q F R S W a e0) k
    Γ ⊢[PRAAx]
      (entry d zero ≐ coeffScale q a one e0) ⋏
      Fm.all (lt (var 0) (Syn.shift (pred D)) ⟶
        entry (Syn.shift d) (succ (var 0)) ≐ coeffZero (Syn.shift q) (Syn.shift a)) := by
  intro q d
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR₀ := generator_relation_lt q F (substitutionVector q F N A D (coeffScale q F p U0)) posq
  have hR' : Γ ⊢[PRAAx] lt R (pw q F) := lt_congr hR.eqSymm (.eqRefl _) hR₀
  have h0D : Γ ⊢[PRAAx] lt zero D := lt_of_lt_of_le (le_refl one) hD
  let M := pred D
  have hDp : Γ ⊢[PRAAx] D ≐ succ M := Common.pos_of_one_le hD
  have hD_split : Γ ⊢[PRAAx] one + M ≐ D :=
    (by ipra_ring : Γ ⊢[PRAAx] one + M ≐ succ M).eqTrans hDp.eqSymm
  let B := jetConst q a D e0
  let bRows := towerEImages q F R S W a D B
  have hB_ev : Γ ⊢[PRAAx] towerEEval q F R S W X a D B ≐
      coeffScale q F one (packedEval q F R S W a e0) := by
    have hsp : Γ ⊢[PRAAx] towerEval q F R S X D bRows ≐
        coeffAdd q F (towerEval q F R S X one bRows)
          (coeffMul q F R S (coeffPower q F R S X one) (towerTail q F R S X one M bRows)) :=
      (tower_eval_congr q F R S (.eqRefl X) hD_split.eqSymm (.eqRefl bRows)).eqTrans
        (tower_eval_split q F R S X one M bRows hq hF1 hR')
    have h0_ev : Γ ⊢[PRAAx] entry B zero ≐ e0 :=
      (sequence_decode constantBody h0D).eqTrans (constant_zero q a e0)
    have hterm0 : Γ ⊢[PRAAx] towerEval q F R S X one bRows ≐
        coeffScale q F one (packedEval q F R S W a e0) :=
      (tower_eval_succ q F R S X zero bRows).eqTrans
        ((sum_congr q F (tower_eval_zero q F R S X bRows)
          ((mul_pair_congr q F R S (coeff_power_zero q F R S X)
            ((tower_e_images_at q F R S W a D B zero h0D).eqTrans
              (monic_eval_congr q F R S W a h0_ev))).eqTrans
            (monic_unit_action q F R S _ hq hF1 hR'))).eqTrans
          (zero_scalar q F one _ posq))
    have htail0 : Γ ⊢[PRAAx] towerTail q F R S X one M bRows ≐ coeffZero q F := by
      dsimp only [bRows, B]
      unfold towerTail
      refine fold_zero towerBody q F M _ ?_
      ipra_enter [hm] with [posq, hD_split] using
        [subst_crossData, subst_towerEImages, subst_jetConst, subst_coeffZero]
      ipra_scope m sh Δ shifting [q, F, R, S, W, X, a, D, e0]
      have hsmD : Δ ⊢[PRAAx] lt (succ m) D' :=
        le_congr (by ipra_ring : Δ ⊢[PRAAx] one + succ m ≐ succ (succ m)) hD_split
          (add_le_add_left one hm)
      have hidx : Δ ⊢[PRAAx] one + m ≐ succ m := by ipra_ring
      have hBm : Δ ⊢[PRAAx] entry (jetConst q' a' D' e0') (one + m) ≐ coeffZero q' a' :=
        (entry_congr (.eqRefl _) hidx).eqTrans
          ((sequence_decode constantBody hsmD).eqTrans (constant_succ q' a' e0' m))
      have himg0 : Δ ⊢[PRAAx] entry (towerEImages q' F' R' S' W' a' D' (jetConst q' a' D' e0')) (one + m) ≐
          coeffZero q' F' :=
        (tower_e_images_at q' F' R' S' W' a' D' _ (one + m) (lt_congr hidx.eqSymm (.eqRefl D') hsmD)).eqTrans
          ((monic_eval_congr q' F' R' S' W' a' hBm).eqTrans
            ((monic_eval_at q' F' R' S' W' a' _).eqSymm.eqTrans
              (monic_eval_additive q' F' R' S' W' a' posq).andE₁))
      exact (tower_body_at q' F' R' S' X' _ one m).eqTrans
        ((mul_pair_congr q' F' R' S' (.eqRefl _) himg0).eqTrans (empty_product q' F' R' S' _))
    exact hsp.eqTrans
      ((sum_congr q F hterm0
        ((mul_pair_congr q F R S (.eqRefl _) htail0).eqTrans (empty_product q F R S _))).eqTrans
        ((add_comm_vec q F _ _).eqTrans (zero_scalar q F one _ posq)))
  have hX' : Γ ⊢[PRAAx] X ≐ packedEval q F R S Y (succ a) A :=
    hX.eqTrans (packed_eval_point_congr q F R S (succ a) A hY.eqSymm)
  have hW' : Γ ⊢[PRAAx] W ≐ coeffAdd q F Y (coeffMul q F R S X C) :=
    hW.eqTrans (sum_congr q F hY.eqSymm (.eqRefl _))
  have ed := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C (packedEval q F R S W a e0)
    hq hF hR' hD hFD size hG hX' hY hW' root
  have hu : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift d) (var 0)) ≐
        coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift B) (var 0))) :=
    tower_e_unique p k F N A D a R S T U0 X W C d B
      hp hk hF hD ha hFD size haN lead high hR hX hW (ed.eqTrans hB_ev.eqSymm)
  have hrd : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift d) (var 0)) ≐
        entry (Syn.shift d) (var 0)) :=
    tower_e_digits_reduced q F R S Y X C N A D a S₂ U0 p (packedEval q F R S W a e0) k posq
  have h0_eq : Γ ⊢[PRAAx] entry d zero ≐ coeffScale q a one e0 :=
    ((all_scale_at q a D d zero hrd h0D).eqSymm.eqTrans
      (all_scale_eq_at q a D d B zero hu h0D)).eqTrans
      (scalar_right_congr q a one ((sequence_decode constantBody h0D).eqTrans (constant_zero q a e0)))
  have hpos : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      entry (Syn.shift d) (succ (var 0)) ≐ coeffZero (Syn.shift q) (Syn.shift a)) := by
    ipra_enter [hm] with [hDp] using [subst_entry, subst_coeffZero]
    ipra_scope m sh1 Δ1 shifting [q, a, D, M, e0, d, B]
    have hsmD : Δ1 ⊢[PRAAx] lt (succ m) D' :=
      lt_congr (.eqRefl (succ m)) hDp.eqSymm (Common.succ_le_succ hm)
    have hr_sm := all_scale_at q' a' D' d' (succ m) (all_scale_shift q a D d hrd).wk hsmD
    have hu_sm := all_scale_eq_at q' a' D' d' B' (succ m) (all_scale_eq_shift q a D d B hu).wk hsmD
    dsimp only [B', B] at hu_sm
    rw [Syn.shift, subst_jetConst] at hu_sm
    exact hr_sm.eqSymm.eqTrans
      (hu_sm.eqTrans
        ((scalar_right_congr q' a' one
          ((sequence_decode constantBody hsmD).eqTrans (constant_succ q' a' e0' m))).eqTrans
          (scalar_zero_vec q' a' one)))
  exact .andI h0_eq hpos

/-- **Proposition `fr:prop:top` ("A Lossless Read", Base Case `c = ι(e₀) ∈ E`,
`sections/rh_words.tex` line 190)**:
For any base element `c = packedEval q F R S W a e₀ ∈ E`, multiplying by `X^(D - 1)` places
`coeffScale q a one e₀` in the top `X^(D - 1)` slot while all lower `E`-slots `j < D - 1` vanish. -/
theorem tower_lossless_base_read (p k F N A D a R S R0 S0 S₂ T U0 uE Y X W C e0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hG : Γ ⊢[PRAAx] polyMonic (pw p k) two (weightedRoot (pw p k) zero zero) S₂ N
      (scalarImage (pw p k) two N A) a)
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p k) F
      (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F R S (basis (pw p k) F one) (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis (pw p k) F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F (basis (pw p k) F one) (coeffMul (pw p k) F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (hom : Γ ⊢[PRAAx] coeffHom packedEvalBody (pw p k) a R0 S0 (pw p k) F R S
      (packedEvalData (pw p k) F R S W a))
    (huE : Γ ⊢[PRAAx] packedEval (pw p k) F R S W a uE ≐ U0) :
    let q := pw p k
    let c := packedEval q F R S W a e0
    let dTop := towerEDigits q F R S Y X C N A D a S₂ U0 p
      (coeffMul q F R S (coeffPower q F R S X (pred D)) c) k
    Γ ⊢[PRAAx]
      (entry dTop (pred D) ≐ coeffScale q a one e0) ⋏
      Fm.all (lt (var 0) (Syn.shift (pred D)) ⟶
        entry (Syn.shift dTop) (var 0) ≐ coeffZero (Syn.shift q) (Syn.shift a)) := by
  intro q c dTop
  let M := pred D
  let d := towerEDigits q F R S Y X C N A D a S₂ U0 p c k
  have htop := tower_lossless_top_slot p k F N A D a R S R0 S0 S₂ T U0 uE Y X W C c
    hp hk hF hD ha hFD size haN lead high hG hR hX hY hW root hom huE
  have hbase := tower_e_digits_base p k F N A D a R S S₂ T U0 Y X W C e0
    hp hk hF hD ha hFD size haN lead high hG hR hX hY hW root
  have hslot_top : Γ ⊢[PRAAx] entry dTop M ≐ coeffScale q a one e0 :=
    htop.andE₁.eqTrans hbase.andE₁
  have htop_low_sh := all_top_low_shift q a p R0 S0 M uE dTop d htop.andE₂
  have hbase_low_sh := all_succ_zero_shift q a M d hbase.andE₂
  have hslot_low : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      entry (Syn.shift dTop) (var 0) ≐ coeffZero (Syn.shift q) (Syn.shift a)) := by
    ipra_enter [hj] using [subst_entry, subst_coeffZero]
    ipra_scope j sh1 Δ1 shifting [q, a, p, R0, S0, M, uE, dTop, d]
    have h1 := all_top_low_at q' a' p' R0' S0' M' uE' dTop' d' j htop_low_sh.wk hj
    have h2 := all_succ_zero_at q' a' M' d' j hbase_low_sh.wk hj
    exact h1.eqTrans
      ((scalar_right_congr q' a' p'
        ((mul_pair_congr q' a' R0' S0' (.eqRefl uE') h2).eqTrans
          (empty_product q' a' R0' S0' uE'))).eqTrans
        (scalar_zero_vec q' a' p'))
  exact .andI hslot_top hslot_low

/-- **One-Valuation-Unit Full Vector Recovery (`sections/rh_words.tex` line 195:
`(X · V) · X^(D - 1) = p`)**:
For any unit `(U₀, V)` (`U₀ · V = 1` in `𝒜'`, without requiring `U₀ ∈ E`),
`(X · V) · X^(D - 1) = p • 1`, and multiplying `X^(D - 1) · c` by `X · V` scales every `E`-digit
of `c` by `p` (costing at most one `p`-adic valuation unit). -/
theorem tower_full_vector_one_unit_loss (p k F N A D a R S S₂ T U0 V Y X W C c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] le one a)
    (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N) (haN : Γ ⊢[PRAAx] lt a N)
    (lead : Γ ⊢[PRAAx] rem (entry A a) (pw p k) ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (hG : Γ ⊢[PRAAx] polyMonic (pw p k) two (weightedRoot (pw p k) zero zero) S₂ N
      (scalarImage (pw p k) two N A) a)
    (hR : Γ ⊢[PRAAx] R ≐ generatorRelation (pw p k) F
      (substitutionVector (pw p k) F N A D (coeffScale (pw p k) F p U0)))
    (hX : Γ ⊢[PRAAx] X ≐ packedEval (pw p k) F R S (basis (pw p k) F one) (succ a) A)
    (hY : Γ ⊢[PRAAx] Y ≐ basis (pw p k) F one)
    (hW : Γ ⊢[PRAAx] W ≐ coeffAdd (pw p k) F (basis (pw p k) F one) (coeffMul (pw p k) F R S X C))
    (root : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X D ≐ coeffScale (pw p k) F p U0)
    (inv : Γ ⊢[PRAAx] coeffMul (pw p k) F R S U0 V ≐ coeffUnit (pw p k) F R S) :
    let q := pw p k
    let XV := coeffMul q F R S X V
    let cTop := coeffMul q F R S (coeffPower q F R S X (pred D)) c
    let d := towerEDigits q F R S Y X C N A D a S₂ U0 p c k
    let dRec := towerEDigits q F R S Y X C N A D a S₂ U0 p (coeffMul q F R S XV cTop) k
    Γ ⊢[PRAAx]
      (coeffMul q F R S XV (coeffPower q F R S X (pred D)) ≐
        coeffScale q F p (coeffUnit q F R S)) ⋏
      Fm.all (lt (var 0) (Syn.shift D) ⟶
        entry (Syn.shift dRec) (var 0) ≐
          coeffScale (Syn.shift q) (Syn.shift a) (Syn.shift p) (entry (Syn.shift d) (var 0))) := by
  intro q XV cTop d dRec
  have posp := le_trans Common.one_le_two hp
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR₀ := generator_relation_lt q F (substitutionVector q F N A D (coeffScale q F p U0)) posq
  have hR' : Γ ⊢[PRAAx] lt R (pw q F) := lt_congr hR.eqSymm (.eqRefl _) hR₀
  have hXD : Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S X (pred D)) X ≐
      coeffScale q F p U0 :=
    (coeff_power_succ q F R S X (pred D)).eqSymm.eqTrans
      ((coeff_power_congr q F R S (.eqRefl X) (Common.pos_of_one_le hD).eqSymm).eqTrans root)
  have hrel : Γ ⊢[PRAAx]
      coeffMul q F R S XV (coeffPower q F R S X (pred D)) ≐
      coeffScale q F p (coeffUnit q F R S) :=
    (coeff_mul_comm q F R S XV _ posq hF1).eqTrans
      ((coeff_mul_assoc q F R S _ X V hq hF1 hR').eqSymm.eqTrans
        ((mul_pair_congr q F R S hXD (.eqRefl V)).eqTrans
          ((coeff_scalar_left q F R S p U0 V posq).eqTrans
            (scalar_right_congr q F p inv))))
  have hprod_c : Γ ⊢[PRAAx] coeffScale q F one (coeffMul q F R S XV cTop) ≐
      coeffScale q F one (coeffScale q F p c) := by
    have h1 : Γ ⊢[PRAAx] coeffMul q F R S XV cTop ≐
        coeffScale q F p (coeffScale q F one c) :=
      (coeff_mul_assoc q F R S XV _ c hq hF1 hR').eqSymm.eqTrans
        ((mul_pair_congr q F R S hrel (.eqRefl c)).eqTrans
          ((coeff_scalar_left q F R S p (coeffUnit q F R S) c posq).eqTrans
            (scalar_right_congr q F p (monic_unit_action q F R S c hq hF1 hR'))))
    have hcomm : Γ ⊢[PRAAx] coeffScale q F (p * one) c ≐ coeffScale q F (one * p) c := by
      ipra_congr (coeffScale (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl q, .eqRefl F, (Common.mul_one_right p).eqTrans (one_mul p).eqSymm, .eqRefl c]
    have h2 : Γ ⊢[PRAAx] coeffScale q F p (coeffScale q F one c) ≐
        coeffScale q F one (coeffScale q F p c) :=
      (scale_mul q F p one c posq).eqTrans (hcomm.eqTrans (scale_mul q F one p c posq).eqSymm)
    exact (one_product q F R S XV cTop posq).eqTrans (h1.eqTrans h2)
  have hX' : Γ ⊢[PRAAx] X ≐ packedEval q F R S Y (succ a) A :=
    hX.eqTrans (packed_eval_point_congr q F R S (succ a) A hY.eqSymm)
  have hW' : Γ ⊢[PRAAx] W ≐ coeffAdd q F Y (coeffMul q F R S X C) :=
    hW.eqTrans (sum_congr q F hY.eqSymm (.eqRefl _))
  have eRec := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C (coeffMul q F R S XV cTop)
    hq hF hR' hD hFD size hG hX' hY hW' root
  have eSc := tower_e_expansion p k F R S N A D a S₂ U0 Y X W C (coeffScale q F p c)
    hq hF hR' hD hFD size hG hX' hY hW' root
  let dSc := towerEDigits q F R S Y X C N A D a S₂ U0 p (coeffScale q F p c) k
  have hu : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift dRec) (var 0)) ≐
        coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift dSc) (var 0))) :=
    tower_e_unique p k F N A D a R S T U0 X W C dRec dSc
      hp hk hF hD ha hFD size haN lead high hR hX hW (eRec.eqTrans (hprod_c.eqTrans eSc.eqSymm))
  have hrRec : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift dRec) (var 0)) ≐
        entry (Syn.shift dRec) (var 0)) :=
    tower_e_digits_reduced q F R S Y X C N A D a S₂ U0 p (coeffMul q F R S XV cTop) k posq
  have hrSc : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift a) one (entry (Syn.shift dSc) (var 0)) ≐
        entry (Syn.shift dSc) (var 0)) :=
    tower_e_digits_reduced q F R S Y X C N A D a S₂ U0 p (coeffScale q F p c) k posq
  let jSc := jetScale q a D p d
  have hsc_digits : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift dSc) (var 0) ≐ entry (Syn.shift jSc) (var 0)) :=
    tower_e_digits_scale p k F N A D a R S S₂ T U0 Y X W C p c
      hp hk hF hD ha hFD size haN lead high hG hR hX hY hW root
  have hsc_sh : Γ.map Fm.shift ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift D)) ⟶
      entry (Syn.shift (Syn.shift dSc)) (var 0) ≐ entry (Syn.shift (Syn.shift jSc)) (var 0)) := by
    simpa [Fm.shift, Syn.shift, Syn.subst_subst, Syn.subst_var, Syn.up,
      subst_entry, subst_lt] using hsc_digits.shift
  have hrows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift dRec) (var 0) ≐
        coeffScale (Syn.shift q) (Syn.shift a) (Syn.shift p) (entry (Syn.shift d) (var 0))) := by
    ipra_enter [hj] using [subst_entry, subst_coeffScale]
    ipra_scope j sh1 Δ1 shifting [q, a, p, D, dRec, dSc, d, jSc]
    have hrR_j := all_scale_at q' a' D' dRec' j (all_scale_shift q a D dRec hrRec).wk hj
    have hu_j := all_scale_eq_at q' a' D' dRec' dSc' j (all_scale_eq_shift q a D dRec dSc hu).wk hj
    have hrS_j := all_scale_at q' a' D' dSc' j (all_scale_shift q a D dSc hrSc).wk hj
    have hsc_at : Δ1 ⊢[PRAAx] entry dSc' j ≐ entry jSc' j := by
      have h' := Prf.allE (Γ := Δ1) j hsc_sh.wk
      simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h'
      exact h'.impE hj
    dsimp only [jSc', jSc] at hsc_at
    rw [Syn.shift, subst_jetScale] at hsc_at
    exact hrR_j.eqSymm.eqTrans
      (hu_j.eqTrans
        (hrS_j.eqTrans
          (hsc_at.eqTrans (jet_scale_at q' a' D' p' d' j hj))))
  exact .andI hrel hrows

end LosslessTowerRead

/-! ## Section 3: Two-Variable `p = 3, X^8 = 3, d = 4` Address-`112` Regression (`tests/word_read.py`) -/

section WordReadWorkedRegression

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] [MonicCoefficients] in
private theorem scale_basis_entry (q D s j l : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (coeffScale q D s (basis q D j)) l ≐ rem (s * eqb l j) q := by
  have he : Γ ⊢[PRAAx] entry (coeffScale q D s (basis q D j)) l ≐
      entry (scalarVector q D s (basis q D j)) l := by
    rw [CoordinateCoefficients.coordinate_scale]
    exact .eqRefl _
  exact he.eqTrans
    ((scalar_vector_at q D s (basis q D j) l hl).eqTrans
      (congrAp2 remF
        (congrMul (.eqRefl s)
          ((residue_word_vector_at q D (pw q j) l hl).eqTrans (power_digit q j l hq)))
        (.eqRefl q)))

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem pw_two_eq (b : PTm n) : Γ ⊢[PRAAx] pw b two ≐ b * b :=
  (pw_succ b one).eqTrans
    (congrMul
      ((pw_succ b zero).eqTrans ((congrMul (pw_zero b) (.eqRefl b)).eqTrans (one_mul b)))
      (.eqRefl b))

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem pw_three_eq (b : PTm n) : Γ ⊢[PRAAx] pw b (num 3) ≐ (b * b) * b :=
  (pw_succ b two).eqTrans (congrMul (pw_two_eq b) (.eqRefl b))

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem pw_four_eq (b : PTm n) : Γ ⊢[PRAAx] pw b (num 4) ≐ ((b * b) * b) * b :=
  (pw_succ b (num 3)).eqTrans (congrMul (pw_three_eq b) (.eqRefl b))

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem pw_eight_eq (b : PTm n) :
    Γ ⊢[PRAAx] pw b (num 8) ≐ (((b * b) * b) * b) * (((b * b) * b) * b) := by
  have h8 : Γ ⊢[PRAAx] (num 8 : PTm n) ≐ num 4 + num 4 := by
    apply deriveNat; ipra_simps; norm_num
  exact (congrAp2 powF h8 (.eqRefl b)).eqTrans
    ((pw_add b (num 4) (num 4)).eqTrans (congrMul (pw_four_eq b) (pw_four_eq b)))

omit [ModularCoefficients] in
/-- **Two-Variable `p = 3, X^8 = 3, d = 4` Worked Word-Read Regression (`tests/word_read.py`
`test_worked_example` lines 111–118 & `sections/rh_words.tex` line 144)**:
In any `[MonicCoefficients] [CoordinateCoefficients]` packet `(q = 3^8, D = 8, R, S)` whose
generator `X = basis q 8 1` satisfies `X^8 = 3 • 1` (with compact factored numerals
`n25 = 5 * 5 = 25`, `n28 = 4 * 7 = 28`, `n54 = 6 * 9 = 54`, `n112 = 7 * (4 * 4) = 112`,
`n1458 = 54 * 3^3 = 1458`, `n4374 = 54 * 3^4 = 4374`):
1. The degree-`4` two-variable word `(2, 2)` (code `12`) has packed address
   `wordIndex 4 2 12 4 = 112` with `quo 112 25 = 4` and `rem 112 25 = 12`.
2. Starting from `raw = 54 • 1` (`54 · X^0`), multiplying by the degree factor `X^28` yields
   `normalized = 1458 • X^4`, whose **scalar slot `0` vanishes** (`entry normalized 0 = 0`) while
   slot `4` equals `1458`.
3. Multiplying `normalized` by `X^7` yields `twisted = 4374 • X^3`, whose slot `3` equals `4374`
   with exact `3^4`-division `quo 4374 (3^4) = 54` and `rem 4374 (3^4) = 0`.
4. Applying the `X^7` top-slot shift directly to `raw` reads `54` in the top `X^7` slot (`slot 7`)
   with zero `3`-adic valuation loss. -/
theorem word_read_address_112_regression (R S : PTm n)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw (num 3) (num 8)) (num 8)))
    (root :
      let q := pw (num 3) (num 8)
      let X := basis q (num 8) one
      Γ ⊢[PRAAx] coeffPower q (num 8) R S X (num 8) ≐
        coeffScale q (num 8) (num 3) (coeffUnit q (num 8) R S)) :
    let q := pw (num 3) (num 8)
    let D := (num 8 : PTm n)
    let X := basis q D one
    let n25 := (num 5 * num 5 : PTm n)
    let n28 := (num 4 * num 7 : PTm n)
    let n54 := (num 6 * num 9 : PTm n)
    let n112 := (num 7 * (num 4 * num 4) : PTm n)
    let n1458 := n54 * pw (num 3) (num 3)
    let n4374 := n54 * pw (num 3) (num 4)
    let raw := coeffScale q D n54 (coeffUnit q D R S)
    let normalized := coeffMul q D R S raw (coeffPower q D R S X n28)
    let twisted := coeffMul q D R S normalized (coeffPower q D R S X (num 7))
    let topDirect := coeffMul q D R S (coeffPower q D R S X (num 7)) raw
    Γ ⊢[PRAAx]
      (wordBlock (num 4) two ≐ n25) ⋏
      (wordIndex (num 4) two (num 12) (num 4) ≐ n112) ⋏
      (quo n112 n25 ≐ num 4) ⋏
      (rem n112 n25 ≐ num 12) ⋏
      (entry normalized zero ≐ zero) ⋏
      (entry normalized (num 4) ≐ n1458) ⋏
      (entry twisted (num 3) ≐ n4374) ⋏
      (quo (entry twisted (num 3)) (pw (num 3) (num 4)) ≐ n54) ⋏
      (rem (entry twisted (num 3)) (pw (num 3) (num 4)) ≐ zero) ⋏
      (entry topDirect (num 7) ≐ n54) := by
  intro q D X n25 n28 n54 n112 n1458 n4374 raw normalized twisted topDirect
  let n21 := (num 3 * num 7 : PTm n)
  let n27 := ((num 3 * num 3) * num 3 : PTm n)
  let n81 := (n27 * num 3 : PTm n)
  let n100 := (num 10 * num 10 : PTm n)
  let n1000 := (num 10 * n100 : PTm n)
  have hp3_3 : Γ ⊢[PRAAx] pw (num 3) (num 3) ≐ n27 := pw_three_eq (num 3)
  have hp3_4 : Γ ⊢[PRAAx] pw (num 3) (num 4) ≐ n81 := pw_four_eq (num 3)
  have hq_val : Γ ⊢[PRAAx] q ≐ n81 * n81 := pw_eight_eq (num 3)
  have hn1458_val : Γ ⊢[PRAAx] n1458 ≐ n54 * n27 := congrMul (.eqRefl n54) hp3_3
  have hn4374_val : Γ ⊢[PRAAx] n4374 ≐ n54 * n81 := congrMul (.eqRefl n54) hp3_4
  -- 1. wordBlock 4 2 = 25, wordIndex 4 2 12 4 = 112, quo 112 25 = 4, rem 112 25 = 12
  have hB : Γ ⊢[PRAAx] wordBlock (num 4) two ≐ n25 := pw_two_eq (num 5)
  have hidx : Γ ⊢[PRAAx] wordIndex (num 4) two (num 12) (num 4) ≐ n112 :=
    (congrAdd (congrMul hB (.eqRefl (num 4))) (.eqRefl (num 12))).eqTrans
      (by dsimp only [n25, n112]; apply deriveNat; ipra_simps; norm_num)
  have h25_pos : Γ ⊢[PRAAx] n25 ≐ succ (num 4 * num 6) := by
    dsimp only [n25]; apply deriveNat; ipra_simps; norm_num
  have h12_lt_25 : Γ ⊢[PRAAx] lt (num 12) n25 :=
    le_of_eq_add (by dsimp only [n25]; apply deriveNat; ipra_simps; norm_num :
      Γ ⊢[PRAAx] n25 ≐ succ (num 12) + num 12)
  have hdm112 := div_mod_unique_at h25_pos
    (by dsimp only [n112, n25]; apply deriveNat; ipra_simps; norm_num :
      Γ ⊢[PRAAx] n112 ≐ n25 * num 4 + num 12) h12_lt_25
  have hquo112 : Γ ⊢[PRAAx] quo n112 n25 ≐ num 4 := hdm112.andE₁
  have hrem112 : Γ ⊢[PRAAx] rem n112 n25 ≐ num 12 := hdm112.andE₂
  -- Positivity & small order bounds
  have hq_pos : Γ ⊢[PRAAx] q ≐ succ (num 8 * (num 8 * n100 + num 2 * num 10)) :=
    hq_val.eqTrans
      (by dsimp only [n81, n27, n100]; apply deriveNat; ipra_simps; norm_num)
  have hq : Γ ⊢[PRAAx] le two q :=
    le_congr (.eqRefl two) hq_val.eqSymm
      (le_of_eq_add (by dsimp only [n81, n27, n100, n1000]; apply deriveNat; ipra_simps; norm_num :
        Γ ⊢[PRAAx] n81 * n81 ≐ two + (num 6 * n1000 + num 5 * n100 + num 5 * num 10 + num 9)))
  have posq : Γ ⊢[PRAAx] le one q := le_trans Common.one_le_two hq
  have hD2 : Γ ⊢[PRAAx] le two D :=
    le_of_eq_add (by dsimp only [D]; apply deriveNat; ipra_simps; norm_num :
      Γ ⊢[PRAAx] D ≐ two + num 6)
  have hD1 : Γ ⊢[PRAAx] le one D := le_trans Common.one_le_two hD2
  let u := coeffUnit q D R S
  -- X^28 = 27 • basis q 8 4 via coeff_power_top_slot (28 = 21 + pred 8, 28 = 8 * 3 + 4)
  have hpred8 : Γ ⊢[PRAAx] pred D ≐ num 7 := pred_succ (num 7)
  have h28_eq : Γ ⊢[PRAAx] n28 ≐ n21 + pred D :=
    (by dsimp only [n28, n21]; apply deriveNat; ipra_simps; norm_num :
      Γ ⊢[PRAAx] n28 ≐ n21 + num 7).eqTrans (congrAdd (.eqRefl n21) hpred8.eqSymm)
  have h4lt8 : Γ ⊢[PRAAx] lt (num 4) D :=
    le_of_eq_add (by dsimp only [D]; apply deriveNat; ipra_simps; norm_num :
      Γ ⊢[PRAAx] D ≐ succ (num 4) + num 3)
  have h3lt8 : Γ ⊢[PRAAx] lt (num 3) D :=
    le_of_eq_add (by dsimp only [D]; apply deriveNat; ipra_simps; norm_num :
      Γ ⊢[PRAAx] D ≐ succ (num 3) + num 4)
  have h7lt8 : Γ ⊢[PRAAx] lt (num 7) D :=
    le_of_eq_add (by dsimp only [D]; apply deriveNat; ipra_simps; norm_num :
      Γ ⊢[PRAAx] D ≐ succ (num 7) + zero)
  have h0lt8 : Γ ⊢[PRAAx] lt zero D :=
    le_of_eq_add (by dsimp only [D]; apply deriveNat; ipra_simps; norm_num :
      Γ ⊢[PRAAx] D ≐ succ zero + num 7)
  have h0lt4 : Γ ⊢[PRAAx] lt zero (num 4) :=
    le_of_eq_add (by apply deriveNat; ipra_simps; norm_num :
      Γ ⊢[PRAAx] (num 4 : PTm n) ≐ succ zero + num 3)
  have hdm28 := div_mod_unique_at (c := num 7) (.eqRefl D)
    ((congrAdd (.eqRefl n21) hpred8).eqTrans
      (by dsimp only [n21, D]; apply deriveNat; ipra_simps; norm_num :
        Γ ⊢[PRAAx] n21 + num 7 ≐ D * num 3 + num 4))
    h4lt8
  have hk21 : Γ ⊢[PRAAx] ceilDiv n21 D ≐ num 3 := hdm28.andE₁
  have hr21 : Γ ⊢[PRAAx] topSlotRem n21 D ≐ num 4 := hdm28.andE₂
  have hu3 : Γ ⊢[PRAAx] coeffPower q D R S u (num 3) ≐ u := by
    have hu1 : Γ ⊢[PRAAx] coeffPower q D R S u one ≐ u :=
      (coeff_power_succ q D R S u zero).eqTrans
        ((mul_pair_congr q D R S (coeff_power_zero q D R S u) (.eqRefl u)).eqTrans
          (unit_square q D R S hq hD1 hR))
    have hu2 : Γ ⊢[PRAAx] coeffPower q D R S u two ≐ u :=
      (coeff_power_succ q D R S u one).eqTrans
        ((mul_pair_congr q D R S hu1 (.eqRefl u)).eqTrans (unit_square q D R S hq hD1 hR))
    exact (coeff_power_succ q D R S u two).eqTrans
      ((mul_pair_congr q D R S hu2 (.eqRefl u)).eqTrans (unit_square q D R S hq hD1 hR))
  have hX28 : Γ ⊢[PRAAx] coeffPower q D R S X n28 ≐
      coeffScale q D (pw (num 3) (num 3)) (basis q D (num 4)) := by
    have hts := (coeff_power_top_slot q D R S X u D (num 3) n21 hq hD1 hR hD1 root).andE₁
    refine (coeff_power_congr q D R S (.eqRefl X) h28_eq).eqTrans (hts.eqTrans ?_)
    have hpw_k : Γ ⊢[PRAAx] pw (num 3) (ceilDiv n21 D) ≐ pw (num 3) (num 3) :=
      congrAp2 powF hk21 (.eqRefl (num 3))
    have hUk : Γ ⊢[PRAAx] coeffPower q D R S u (ceilDiv n21 D) ≐ u :=
      (coeff_power_congr q D R S (.eqRefl u) hk21).eqTrans hu3
    have hXr : Γ ⊢[PRAAx] coeffPower q D R S X (topSlotRem n21 D) ≐ basis q D (num 4) :=
      (coeff_power_congr q D R S (.eqRefl X) hr21).eqTrans
        (generator_power q D R S (num 4) hq hD2 hR h4lt8)
    have hmul : Γ ⊢[PRAAx] coeffMul q D R S (coeffPower q D R S u (ceilDiv n21 D))
        (coeffPower q D R S X (topSlotRem n21 D)) ≐
        coeffScale q D one (basis q D (num 4)) :=
      (mul_pair_congr q D R S hUk hXr).eqTrans
        (monic_unit_action q D R S (basis q D (num 4)) hq hD1 hR)
    have hsc1 : Γ ⊢[PRAAx]
        coeffScale q D (pw (num 3) (ceilDiv n21 D))
          (coeffMul q D R S (coeffPower q D R S u (ceilDiv n21 D))
            (coeffPower q D R S X (topSlotRem n21 D))) ≐
        coeffScale q D (pw (num 3) (num 3)) (coeffScale q D one (basis q D (num 4))) := by
      ipra_congr (coeffScale (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl q, .eqRefl D, hpw_k, hmul]
    have hsc2 : Γ ⊢[PRAAx]
        coeffScale q D (pw (num 3) (num 3) * one) (basis q D (num 4)) ≐
        coeffScale q D (pw (num 3) (num 3)) (basis q D (num 4)) := by
      ipra_congr (coeffScale (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl q, .eqRefl D, Common.mul_one_right _, .eqRefl _]
    exact hsc1.eqTrans ((scale_mul q D (pw (num 3) (num 3)) one (basis q D (num 4)) posq).eqTrans hsc2)
  have hnorm_vec : Γ ⊢[PRAAx] normalized ≐ coeffScale q D n1458 (basis q D (num 4)) := by
    have h1 : Γ ⊢[PRAAx] normalized ≐
        coeffScale q D n1458 (coeffScale q D one (basis q D (num 4))) :=
      (coeff_scalar_left q D R S n54 u _ posq).eqTrans
        ((scalar_right_congr q D n54
          ((mul_pair_congr q D R S (.eqRefl u) hX28).eqTrans
            ((coeff_scalar_right q D R S (pw (num 3) (num 3)) u _ posq hD1).eqTrans
              (scalar_right_congr q D (pw (num 3) (num 3))
                (monic_unit_action q D R S (basis q D (num 4)) hq hD1 hR))))).eqTrans
          (scale_mul q D n54 (pw (num 3) (num 3)) _ posq))
    have hsc2 : Γ ⊢[PRAAx]
        coeffScale q D (n1458 * one) (basis q D (num 4)) ≐
        coeffScale q D n1458 (basis q D (num 4)) := by
      ipra_congr (coeffScale (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl q, .eqRefl D, Common.mul_one_right _, .eqRefl _]
    exact h1.eqTrans ((scale_mul q D n1458 one _ posq).eqTrans hsc2)
  -- Bounds < q = 6561 for remainder evaluations
  have h0_lt_q : Γ ⊢[PRAAx] lt zero q := lt_of_lt_of_le (le_refl one) posq
  have hn54_lt_q : Γ ⊢[PRAAx] lt n54 q :=
    lt_congr (.eqRefl n54) hq_val.eqSymm
      (le_of_eq_add (by dsimp only [n54, n81, n27, n100, n1000]; apply deriveNat; ipra_simps; norm_num :
        Γ ⊢[PRAAx] n81 * n81 ≐ succ n54 + (num 6 * n1000 + num 5 * n100 + num 6)))
  have hn1458_lt_q : Γ ⊢[PRAAx] lt n1458 q :=
    lt_congr hn1458_val.eqSymm hq_val.eqSymm
      (le_of_eq_add (by dsimp only [n54, n81, n27, n100, n1000]; apply deriveNat; ipra_simps; norm_num :
        Γ ⊢[PRAAx] n81 * n81 ≐ succ (n54 * n27) + (num 5 * n1000 + n100 + two)))
  have hn4374_lt_q : Γ ⊢[PRAAx] lt n4374 q :=
    lt_congr hn4374_val.eqSymm hq_val.eqSymm
      (le_of_eq_add (by dsimp only [n54, n81, n27, n100, n1000]; apply deriveNat; ipra_simps; norm_num :
        Γ ⊢[PRAAx] n81 * n81 ≐ succ (n54 * n81) + (two * n1000 + n100 + num 8 * num 10 + num 6)))
  have hnorm0 : Γ ⊢[PRAAx] entry normalized zero ≐ zero :=
    (entry_congr hnorm_vec (.eqRefl zero)).eqTrans
      ((scale_basis_entry q D n1458 (num 4) zero hq h0lt8).eqTrans
        ((congrAp2 remF
          ((congrMul (.eqRefl n1458) (eqb_zero_of_lt h0lt4)).eqTrans (mul_zero n1458))
          (.eqRefl q)).eqTrans
          (Division.div_mod_of_lt hq_pos h0_lt_q).andE₂))
  have hnorm4 : Γ ⊢[PRAAx] entry normalized (num 4) ≐ n1458 :=
    (entry_congr hnorm_vec (.eqRefl (num 4))).eqTrans
      ((scale_basis_entry q D n1458 (num 4) (num 4) hq h4lt8).eqTrans
        ((congrAp2 remF
          ((congrMul (.eqRefl n1458) (eqb_of_eq (.eqRefl (num 4)))).eqTrans (Common.mul_one_right n1458))
          (.eqRefl q)).eqTrans
          (Division.div_mod_of_lt hq_pos hn1458_lt_q).andE₂))
  -- twisted = normalized * X^7 = 1458 • X^11 = 4374 • basis q 8 3
  have h11_eq : Γ ⊢[PRAAx] num 4 + num 7 ≐ num 8 + num 3 := by
    apply deriveNat; ipra_simps; norm_num
  have hX11 : Γ ⊢[PRAAx]
      coeffMul q D R S (basis q D (num 4)) (coeffPower q D R S X (num 7)) ≐
      coeffScale q D (num 3) (coeffScale q D one (basis q D (num 3))) :=
    (mul_pair_congr q D R S (generator_power q D R S (num 4) hq hD2 hR h4lt8).eqSymm (.eqRefl _)).eqTrans
      ((coeff_power_add q D R S X (num 4) (num 7) hq hD1 hR).eqSymm.eqTrans
        ((coeff_power_congr q D R S (.eqRefl X) h11_eq).eqTrans
          ((coeff_power_add q D R S X (num 8) (num 3) hq hD1 hR).eqTrans
            ((mul_pair_congr q D R S root
              (generator_power q D R S (num 3) hq hD2 hR h3lt8)).eqTrans
              ((coeff_scalar_left q D R S (num 3) u _ posq).eqTrans
                (scalar_right_congr q D (num 3)
                  (monic_unit_action q D R S (basis q D (num 3)) hq hD1 hR)))))))
  have htwist_vec : Γ ⊢[PRAAx] twisted ≐ coeffScale q D n4374 (basis q D (num 3)) := by
    have h1 : Γ ⊢[PRAAx] twisted ≐
        coeffScale q D ((n1458 * num 3) * one) (basis q D (num 3)) :=
      (mul_pair_congr q D R S hnorm_vec (.eqRefl _)).eqTrans
        ((coeff_scalar_left q D R S n1458 _ _ posq).eqTrans
          ((scalar_right_congr q D n1458 hX11).eqTrans
            ((scale_mul q D n1458 (num 3) _ posq).eqTrans
              (scale_mul q D (n1458 * num 3) one _ posq))))
    have hnum : Γ ⊢[PRAAx] (n1458 * num 3) * one ≐ n4374 :=
      (Common.mul_one_right (n1458 * num 3)).eqTrans
        ((congrMul hn1458_val (.eqRefl (num 3))).eqTrans
          ((by dsimp only [n81]; ipra_ring :
            Γ ⊢[PRAAx] (n54 * n27) * num 3 ≐ n54 * n81).eqTrans hn4374_val.eqSymm))
    have hsc2 : Γ ⊢[PRAAx]
        coeffScale q D ((n1458 * num 3) * one) (basis q D (num 3)) ≐
        coeffScale q D n4374 (basis q D (num 3)) := by
      ipra_congr (coeffScale (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl q, .eqRefl D, hnum, .eqRefl _]
    exact h1.eqTrans hsc2
  have htwist3 : Γ ⊢[PRAAx] entry twisted (num 3) ≐ n4374 :=
    (entry_congr htwist_vec (.eqRefl (num 3))).eqTrans
      ((scale_basis_entry q D n4374 (num 3) (num 3) hq h3lt8).eqTrans
        ((congrAp2 remF
          ((congrMul (.eqRefl n4374) (eqb_of_eq (.eqRefl (num 3)))).eqTrans (Common.mul_one_right n4374))
          (.eqRefl q)).eqTrans
          (Division.div_mod_of_lt hq_pos hn4374_lt_q).andE₂))
  have hp3_4_pos : Γ ⊢[PRAAx] pw (num 3) (num 4) ≐ succ (num 8 * num 10) :=
    hp3_4.eqTrans (by dsimp only [n81, n27]; apply deriveNat; ipra_simps; norm_num)
  have h0_lt_81 : Γ ⊢[PRAAx] lt zero (pw (num 3) (num 4)) :=
    lt_congr (.eqRefl zero) hp3_4.eqSymm
      (le_of_eq_add (by dsimp only [n81, n27]; apply deriveNat; ipra_simps; norm_num :
        Γ ⊢[PRAAx] n81 ≐ succ zero + num 8 * num 10))
  have hdm4374 := div_mod_unique_at hp3_4_pos
    ((mul_comm n54 (pw (num 3) (num 4))).eqTrans
      (add_zero (pw (num 3) (num 4) * n54)).eqSymm)
    h0_lt_81
  have hquo4374 : Γ ⊢[PRAAx] quo (entry twisted (num 3)) (pw (num 3) (num 4)) ≐ n54 :=
    (congrAp2 quoF htwist3 (.eqRefl _)).eqTrans hdm4374.andE₁
  have hrem4374 : Γ ⊢[PRAAx] rem (entry twisted (num 3)) (pw (num 3) (num 4)) ≐ zero :=
    (congrAp2 remF htwist3 (.eqRefl _)).eqTrans hdm4374.andE₂
  -- topDirect = X^7 * raw = 54 • basis q 8 7, reading 54 directly in slot 7
  have htop_vec : Γ ⊢[PRAAx] topDirect ≐ coeffScale q D n54 (basis q D (num 7)) :=
    (coeff_scalar_right q D R S n54 (coeffPower q D R S X (num 7)) u posq hD1).eqTrans
      (scalar_right_congr q D n54
        ((coeff_mul_comm q D R S _ u posq hD1).eqTrans
          ((coeff_power_unit q D R S X (num 7) hq hD1 hR).eqTrans
            (generator_power q D R S (num 7) hq hD2 hR h7lt8))))
  have htop7 : Γ ⊢[PRAAx] entry topDirect (num 7) ≐ n54 :=
    (entry_congr htop_vec (.eqRefl (num 7))).eqTrans
      ((scale_basis_entry q D n54 (num 7) (num 7) hq h7lt8).eqTrans
        ((congrAp2 remF
          ((congrMul (.eqRefl n54) (eqb_of_eq (.eqRefl (num 7)))).eqTrans (Common.mul_one_right n54))
          (.eqRefl q)).eqTrans
          (Division.div_mod_of_lt hq_pos hn54_lt_q).andE₂))
  exact .andI hB (.andI hidx (.andI hquo112 (.andI hrem112 (.andI hnorm0
    (.andI hnorm4 (.andI htwist3 (.andI hquo4374 (.andI hrem4374 htop7))))))))

end WordReadWorkedRegression

end LeanProofs.IPRA.Algebra.FiniteSeries
