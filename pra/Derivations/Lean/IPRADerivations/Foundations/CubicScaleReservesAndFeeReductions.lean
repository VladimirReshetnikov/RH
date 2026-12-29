import IPRADerivations.Foundations.ProjectionAllowanceAndGainSettlement

/-! # Cubic scale reserves and unified fee reductions

Pure `Foundations/` module (zero `Analysis/`, `AnalyticNumberTheory/`, or `GRH/`
imports) extracting and generalizing to arbitrary arity `n`:
1. `cube_eq` and `fourth_eq` (`TerminalRateVolumeScale.{cube,fourth}`).
2. `cubic_volume_scale` (`TerminalRateVolumeScale.read`).
3. `column_reserve_of_cubic_scale` (`TerminalRateColumnReserve.reserve`, using
   `Common.mul_le_mul` instead of `PhiLower.le_mul_mono`).
4. `tight_and_round_fees_of_cubic_scale` (`TerminalRateVolumeLog.costs`).
5. `jet_fee_of_tight_fee` and `all_cubic_scale_fees_and_column_reserve`
   unifying column reserve, tight, jet, round, and loss fee bounds from one
   cubic scaling identity. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Foundations.CubicScaleReservesAndFeeReductions

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `L^3 = L * L * L`. -/
theorem cube_eq (L : PTm n) : Γ ⊢[PRAAx] pw L (num 3) ≐ L * L * L :=
  (pw_succ L two).eqTrans (congrMul (Common.pw_two L) (.eqRefl _))

/-- `L^4 = L * L * L * L`. -/
theorem fourth_eq (L : PTm n) : Γ ⊢[PRAAx] pw L (num 4) ≐ L * L * L * L :=
  (pw_succ L (num 3)).eqTrans (congrMul (cube_eq L) (.eqRefl _))

/-- Cancel `L ≥ 1` to read the terminal cubic unit at the determinant-price
denominator (`TerminalRateVolumeScale.read`). -/
theorem cubic_volume_scale (D b x X N S C q c H L Z ℓ Y : PTm n)
    (hL : Γ ⊢[PRAAx] le one L)
    (unit : Γ ⊢[PRAAx] ℓ * L ≐ Y * Z)
    (amount : Γ ⊢[PRAAx] Y ≐ C * (c * (q * q) * (x * X) * (N * S) * H * pw L (num 4)))
    (clear : Γ ⊢[PRAAx] D * b ≐ H * (q * (N * X)) * S * C * pw Z (num 4)) :
    Γ ⊢[PRAAx] D * (c * q) * (x * b) * (L * L * L) ≐ ℓ * (Z * Z * Z) := by
  ipra_rw [fourth_eq L] at amount
  ipra_rw [fourth_eq Z] at clear
  apply Common.mul_cancel_eq (Common.pos_of_one_le hL)
  ipra_lc 𝔞 (c * q * x * L * L * L * L) * natEq clear
    - 𝔞 (Z * Z * Z * Z) * natEq amount
    - 𝔞 (Z * Z * Z) * natEq unit

/-- Convert a cubic scaling identity and `100 * Z ≤ L` to a per-column integer
reserve `K * (100 * f * a) ≤ ℓ` (`TerminalRateColumnReserve.reserve`). -/
theorem column_reserve_of_cubic_scale (K ℓ f a L Z : PTm n)
    (hz : Γ ⊢[PRAAx] le one Z)
    (h : Γ ⊢[PRAAx] le (num 100 * Z) L)
    (eq : Γ ⊢[PRAAx] K * f * a * (L * L * L) ≐ ℓ * (Z * Z * Z)) :
    Γ ⊢[PRAAx] le (K * (num 100 * f * a)) ℓ := by
  have low : Γ ⊢[PRAAx] le Z L :=
    le_trans (show Γ ⊢[PRAAx] le Z (num 100 * Z) by ipra_le!) h
  have cube := Common.mul_le_mul (Common.mul_le_mul h low) low
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_mul _ _ hz hz) hz)
  exact le_congr (by ipra_ring) (eq.eqTrans (mul_comm _ _)) (mul_le_mul_left (K * f * a) cube)

/-- Bound both the tight cubic-log fee and the rounding fee from a single cubic
scaling identity (`TerminalRateVolumeLog.costs`). -/
theorem tight_and_round_fees_of_cubic_scale (D f g x b Z J F A R ℓ : PTm n)
    (mass : Γ ⊢[PRAAx] le one (g * x))
    (count : Γ ⊢[PRAAx] f ≐ g)
    (hZ : Γ ⊢[PRAAx] le one Z)
    (hJ : Γ ⊢[PRAAx] le Z J)
    (scale : Γ ⊢[PRAAx] D * g * (x * b) * (J * J * J) ≐ ℓ * (Z * Z * Z))
    (mesh : Γ ⊢[PRAAx] le (num 4 * Z * A) (num 5 * F * J))
    (round : Γ ⊢[PRAAx] le R (b * F)) :
    Γ ⊢[PRAAx] le (D * f * (x * b) * pw A (num 3)) (two * ℓ * (F * F * F)) ⋏
      le (D * R) (ℓ * F) := by
  have hz := Common.one_le_mul _ _ (Common.one_le_mul _ _ hZ hZ) hZ
  have room : Γ ⊢[PRAAx] le (D * b) ℓ := by
    have widen := mul_le_mul_left (D * b) mass
    have powers := Common.mul_le_mul (Common.mul_le_mul hJ hJ) hJ
    apply Common.mul_cancel_le hz
    exact le_congr (by ipra_ring) ((show Γ ⊢[PRAAx] D * b * (g * x) * (J * J * J) ≐
        D * g * (x * b) * (J * J * J) by ipra_ring).eqTrans (scale.eqTrans (mul_comm _ _)))
      (Common.mul_le_mul widen powers)
  refine .andI ?_ (le_trans (mul_le_mul_left D round)
    (le_congr (mul_assoc _ _ _) (.eqRefl _) (mul_le_mul_right F room)))
  apply Common.mul_cancel_le hz
  apply Common.mul_cancel_le (Common.one_le_succ (num 63))
  ipra_rw [cube_eq A, count]
  have logs := Common.mul_le_mul (Common.mul_le_mul mesh mesh) mesh
  have paid := mul_le_mul_left (D * g * (x * b)) logs
  have cap := congrMul scale (Prf.eqRefl (num 125 * (F * F * F)))
  ipra_le! with [paid, cap]

/-- Weaken a tight cubic fee (`2 * ℓ * F^3`) to the jet fee bound (`8 * ℓ * F^3`). -/
theorem jet_fee_of_tight_fee (D f a A F ℓ : PTm n)
    (tight : Γ ⊢[PRAAx] le (D * f * a * pw A (num 3)) (two * ℓ * (F * F * F))) :
    Γ ⊢[PRAAx] le (D * f * a * pw A (num 3)) (num 8 * ℓ * (F * F * F)) :=
  le_trans tight (by ipra_le!)

/-- Discharge all five cubic-scale bounds (`hcol`, `tight`, `jet`, `round`, `loss`)
from one cubic scaling identity `D * f * (x * b) * J^3 ≐ ℓ * Z^3`. -/
theorem all_cubic_scale_fees_and_column_reserve
    (D f g x b Z J F A R ℓ : PTm n)
    (mass : Γ ⊢[PRAAx] le one (g * x))
    (count : Γ ⊢[PRAAx] f ≐ g)
    (hZ : Γ ⊢[PRAAx] le one Z)
    (hJ100 : Γ ⊢[PRAAx] le (num 100 * Z) J)
    (scale : Γ ⊢[PRAAx] D * g * (x * b) * (J * J * J) ≐ ℓ * (Z * Z * Z))
    (mesh : Γ ⊢[PRAAx] le (num 4 * Z * A) (num 5 * F * J))
    (round : Γ ⊢[PRAAx] le R (b * F)) :
    Γ ⊢[PRAAx]
      le (D * (num 100 * g * (x * b))) ℓ ⋏
      le (D * f * (x * b) * pw A (num 3)) (two * ℓ * (F * F * F)) ⋏
      le (D * f * (x * b) * pw A (num 3)) (num 8 * ℓ * (F * F * F)) ⋏
      le (D * R) (ℓ * F) ⋏
      le (D * g * (x * b) * (J * J * J)) (ℓ * (Z * Z * Z)) := by
  have hcol := column_reserve_of_cubic_scale D ℓ g (x * b) J Z hZ hJ100 scale
  have hJ : Γ ⊢[PRAAx] le Z J :=
    le_trans (show Γ ⊢[PRAAx] le Z (num 100 * Z) by ipra_le!) hJ100
  have htr := tight_and_round_fees_of_cubic_scale D f g x b Z J F A R ℓ
    mass count hZ hJ scale mesh round
  have hjet := jet_fee_of_tight_fee D f (x * b) A F ℓ htr.andE₁
  have hloss : Γ ⊢[PRAAx] le (D * g * (x * b) * (J * J * J)) (ℓ * (Z * Z * Z)) :=
    le_congr (.eqRefl _) scale (le_refl _)
  exact .andI hcol (.andI htr.andE₁ (.andI hjet (.andI htr.andE₂ hloss)))

#print axioms cube_eq
#print axioms fourth_eq
#print axioms cubic_volume_scale
#print axioms column_reserve_of_cubic_scale
#print axioms tight_and_round_fees_of_cubic_scale
#print axioms jet_fee_of_tight_fee
#print axioms all_cubic_scale_fees_and_column_reserve

end LeanProofs.IPRA.Foundations.CubicScaleReservesAndFeeReductions
