import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLargeValueSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.PrincipalCanonicalCostBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedAxisReportPrecision
import IPRADerivations.Foundations.PowerTactics

/-!
# The budget of a tower of levels against the stage of the modulus one

Notation. `cost q J` is the numerator of the accuracy of the stored principal table of the level
`q` (`PrincipalPrescribedCofinalComparison.cost`), `k_q = prescribedStage q J L` its stage,
`D_q = denominator q J (H+4) (rate q J)` the denominator of the floor at the line one and
`E₀(q) = D_q + 12 q` (`RHLargeValueSearch.marginDen`). `B = majorantBits 1 J` is the bit length of
`size 1 J = 1024·(J+16)^2`, and `g = binaryLength (128 L)`, so that `k_1 = B·(13 + 11 g) + 4`.

For a top level `Q ≥ 1` put `V = commonBase Q J = 32·size Q J` and

    costCap Q J = 2^56·V^4.

All bounds are relative to the stage of the modulus one:

* `cost_cap`: `cost q J + 1 ≤ costCap Q J` for every `q ≤ Q`
  (`PrincipalReportCostBound.prescribed` at the common base `V`).
* `margin_cap`: `E₀(Q) ≤ 2^416·V^63` for `H ≤ J + 8`
  (`PrincipalCanonicalCostBound.principal_shift_bound`).
* `base_cap`: `V ≤ 2^(19 + B)` when `Q + 1 ≤ 2^15`.
* `stage_mono`: `2^(k_1) ≤ 2^(k_q)` for `q ≥ 1`; `stage_le_mesh`: `2^(k_1) ≤ 2^(μ_1 + 2)`.
* `master`: if `8 ≤ L`, `H ≤ J + 8`, `Q + 1 ≤ 2^15` and

      5τ + 1753 ≤ 56·B,

  then `2^12 · costCap Q J · E₀(Q) · 2^(5τ) ≤ 2^(k_1)`. The exponent count is
  `12 + (56 + 416) + 67·(19 + B) + 5τ = 1757 + 67 B + 5τ ≤ 123 B + 4 ≤ k_1` (`g ≥ 10`).
* `drop_factors`, `fit_arith`, `start_arith`: the consequences of `master` used at the top level
  (the stage payment, the fit of the accumulated error under `3/(E₀·2^(5τ) + 1)`, the start).
* `report_room`: at `J = reportJT 1 y` the bound `B ≥ 61` gives the hypothesis for `τ = 332`.

Not proved here: nothing is assumed beyond the displayed hypotheses. The inequality
`5τ + 1753 ≤ 56·B` is a hypothesis of `master`; it fails for small `J` (`B ≥ 18` only gives
`56·B ≥ 1008`), so the bound is not uniform in `J`: it needs `B ≥ 32` already for `τ = 1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLevelTowerBudget

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalOrdinateBand (rate)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binary_length_correct)
open OneSidedReportScaleTerms (reportJT)
open PrincipalCanonicalCostBound (commonBase principal_shift_bound)
open PrincipalPrescribedCofinalComparison (cost)
open PrincipalPrescribedOrdinateCenter (denominator numerator)
open PrincipalReportCostBound (Fits)
open PrincipalTaylorPrescribedBudget (majorantBits majorant_caps prescribedStage prescribed_stage_eq)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedAxisReportPrecision (size size_lower anchor_bounds)
open RetainedReportRadiusBudget (binary_length_le_of_unit binary_length_ge_of_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The common base -/

/-- The common cap `2^56·V^4`, `V = commonBase Q J`, of `cost q J + 1` over the levels `q ≤ Q`. -/
def costCap (Q J : PTm n) : PTm n := unit (num 56)*pw (commonBase Q J) (num 4)

/-- The base `V = commonBase Q J` bounds `1`, `Q`, the anchor `A_J` and `2A_J - 1`. -/
theorem base_inputs (Q J : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le one (commonBase Q J) ⋏ (le Q (commonBase Q J) ⋏
      (le (anchor J) (commonBase Q J) ⋏ le (monus (anchor J) one+anchor J) (commonBase Q J))) := by
  have links := anchor_bounds Q J hQ
  have ha := QuarticTaylorBudgets.anchor_positive (Γ := Γ) J
  exact .andI (by ipra_le! with [ha, links.andE₁] using [commonBase])
    (.andI (by ipra_le! with [ha, links.andE₂] using [commonBase])
      (.andI (by ipra_le! with [links.andE₁] using [commonBase])
        (by ipra_le! with [Common.monus_le_self (anchor J) one, links.andE₁] using [commonBase])))

/-- `2^c·P + 1 ≤ 2^(c+1)·P` for `2^c·P ≥ 1`. -/
theorem succ_double (c P : PTm n) (h : Γ ⊢[PRAAx] le one (unit c*P)) :
    Γ ⊢[PRAAx] le (succ (unit c*P)) (unit (succ c)*P) := by
  ipra_le! with [h, pw_succ (Γ := Γ) two c] using [unit]

/-- **The costs of the levels below `Q`**: `cost q J + 1 ≤ 2^56·V^4`. -/
theorem cost_cap (Q J q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) (hq : Γ ⊢[PRAAx] le q Q) :
    Γ ⊢[PRAAx] le (succ (cost q J)) (costCap Q J) :=
  let i := base_inputs Q J hQ
  le_trans (Order.succ_le_succ (PrincipalReportCostBound.prescribed q J (commonBase Q J)
      i.andE₁ (le_trans hq i.andE₂.andE₁) i.andE₂.andE₂.andE₁ i.andE₂.andE₂.andE₂))
    (succ_double (num 55) (pw (commonBase Q J) (num 4)) (by ipra_pos with [i.andE₁] using [unit]))

/-- The cap is positive. -/
theorem cost_cap_positive (Q J : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le one (costCap Q J) :=
  le_trans (Common.one_le_succ _) (cost_cap Q J Q hQ (le_refl Q))

/-- **The denominator of the margin floor of the level `Q`**: `E₀(Q) ≤ 2^416·V^63`. -/
theorem margin_cap (Q J H : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] le (denominator Q J (H+num 4) (rate Q J)+num 12*Q)
      (unit (num 416)*pw (commonBase Q J) (num 63)) :=
  let i := base_inputs Q J hQ
  let e : Fits Γ (commonBase Q J) (denominator Q J (H+num 4) (rate Q J)) 415 63 :=
    principal_shift_bound Q J (H+num 4) (rate Q J) (numerator Q J (rate Q J)) hQ
      (by ipra_le! with [hH]) (le_of_eq_add (d := zero) (by dsimp only [rate]; ipra_ring))
      (le_refl _)
  PrincipalReportCostBound.raise i.andE₁ (by decide) (by decide)
    (PrincipalReportCostBound.sum i.andE₁ e
      (PrincipalReportCostBound.product (PrincipalReportCostBound.digit _ 12 4 (by decide))
        (PrincipalReportCostBound.base i.andE₂.andE₁)))

/-- `size Q J ≤ 2^14·size 1 J` for `Q + 1 ≤ 2^15`. -/
theorem size_cap (Q J : PTm n) (hcap : Γ ⊢[PRAAx] le (succ Q) (unit (num 15))) :
    Γ ⊢[PRAAx] le (size Q J) (unit (num 14)*size one J) := by
  have h15 : Γ ⊢[PRAAx] unit (num 15) ≐ unit (num 14)*two := pw_succ two (num 14)
  ipra_le! with [hcap, h15] using [size, CountedGridResolutionTerm.majorantT]

/-- **The common base against the bits of the modulus one**: `V ≤ 2^(19 + B)`. -/
theorem base_cap (Q J : PTm n) (hcap : Γ ⊢[PRAAx] le (succ Q) (unit (num 15))) :
    Γ ⊢[PRAAx] le (commonBase Q J) (unit (num 19+majorantBits one J)) := by
  have h5 : Γ ⊢[PRAAx] unit (num 5) ≐ num 32 := pw_numeral 2 5
  have heq : Γ ⊢[PRAAx] unit (num 5)*unit (num 14)*unit (majorantBits one J) ≐
      unit (num 19+majorantBits one J) := by ipra_pow_eq
  have hbl : Γ ⊢[PRAAx] le (size one J) (unit (majorantBits one J)) :=
    (binary_length_correct (size one J)).andE₁
  ipra_le! with [size_cap Q J hcap, hbl, h5, heq] using [commonBase]

/-! ### The stages -/

/-- The stage of the modulus one is the smallest: `2^(k_1) ≤ 2^(k_q)`. -/
theorem stage_mono (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (unit (prescribedStage one J L)) (unit (prescribedStage q J L)) := by
  have hqbl : Γ ⊢[PRAAx] le (size q J) (unit (majorantBits q J)) :=
    (binary_length_correct (size q J)).andE₁
  have hbits : Γ ⊢[PRAAx] le (majorantBits one J) (majorantBits q J) :=
    binary_length_le_of_unit (size one J) (majorantBits q J) (by
      ipra_le! with [hq, hqbl] using [size, CountedGridResolutionTerm.majorantT, unit])
  exact GaussianExponentialReference.unit_monotone (by
    ipra_le! with [prescribed_stage_eq (Γ := Γ) one J L, prescribed_stage_eq (Γ := Γ) q J L, hbits])

/-- The stage of the modulus one is below its floor exponent: `2^(k_1) ≤ 2^(μ_1 + 2)`. -/
theorem stage_le_mesh (J L : PTm n) :
    Γ ⊢[PRAAx] le (unit (prescribedStage one J L)) (unit (meshExponent one J L+two)) :=
  GaussianExponentialReference.unit_monotone
    (le_congr (prescribed_stage_eq one J L).eqSymm (.eqRefl _)
      (by ipra_le! with [(majorant_caps one J (le_refl one)).andE₁] using [meshExponent]))

/-! ### The master inequality -/

/-- **The budget of the level `Q` against the stage of the modulus one.** If `8 ≤ L`,
`H ≤ J + 8`, `Q + 1 ≤ 2^15` and `5τ + 1753 ≤ 56·majorantBits 1 J`, then
`2^12·costCap Q J·E₀(Q)·2^(5τ) ≤ 2^(k_1)`. -/
theorem master (Q J L H τ : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hcap : Γ ⊢[PRAAx] le (succ Q) (unit (num 15)))
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hτ : Γ ⊢[PRAAx] le (num 5*τ+num 1753) (num 56*majorantBits one J)) :
    Γ ⊢[PRAAx] le (unit (num 12)*
        ((costCap Q J*(denominator Q J (H+num 4) (rate Q J)+num 12*Q))*unit (num 5*τ)))
      (unit (prescribedStage one J L)) := by
  have ce : Γ ⊢[PRAAx] le (costCap Q J*(denominator Q J (H+num 4) (rate Q J)+num 12*Q))
      (unit (num 472)*pw (commonBase Q J) (num 67)) :=
    PrincipalReportCostBound.raise (base_inputs Q J hQ).andE₁ (by decide) (by decide)
      (PrincipalReportCostBound.product (le_refl _ : Fits Γ (commonBase Q J) (costCap Q J) 56 4)
        (margin_cap Q J H hQ hH))
  have h10 : Γ ⊢[PRAAx] unit (num 10) ≐ num 1024 := pw_numeral 2 10
  have hg := binary_length_ge_of_unit (num 128*L) (num 10) (by ipra_le! with [hL, h10])
  have ex : Γ ⊢[PRAAx] le (num 12+((num 472+(num 19+majorantBits one J)*num 67)+num 5*τ))
      (prescribedStage one J L) := by
    ipra_le! with [hτ, mul_le_mul_left (majorantBits one J) hg, prescribed_stage_eq (Γ := Γ) one J L]
  have heq : Γ ⊢[PRAAx] unit (num 12)*((unit (num 472)*pw (unit (num 19+majorantBits one J)) (num 67))*unit (num 5*τ)) ≐
      unit (num 12+((num 472+(num 19+majorantBits one J)*num 67)+num 5*τ)) := by ipra_pow_eq
  exact le_trans (by ipra_le! with [ce, pw_le_pw (num 67) (base_cap Q J hcap), heq])
    (GaussianExponentialReference.unit_monotone ex)

/-! ### The consequences used at the top level -/

/-- `X ≤ W` from `K·(X·G) ≤ W` with `K, G ≥ 1`. -/
theorem drop_factors (K X G W : PTm n) (hK : Γ ⊢[PRAAx] le one K) (hG : Γ ⊢[PRAAx] le one G)
    (h : Γ ⊢[PRAAx] le (K*(X*G)) W) : Γ ⊢[PRAAx] le X W := by
  ipra_le! with [hK, hG, h]

/-- `4779·C/W ≤ 3/(E·G + 1)` from `4096·C·E·G ≤ W` and `E·G ≥ 1`. -/
theorem fit_arith (C E G W : PTm n) (hEG : Γ ⊢[PRAAx] le one (E*G))
    (h : Γ ⊢[PRAAx] le (num 4096*((C*E)*G)) W) :
    Γ ⊢[PRAAx] le ((num 4779*C)*succ (E*G)) (num 3*W) := by
  ipra_le! with [h, mul_le_mul_left C hEG]

/-- `3/M ≤ 3C/W` from `W ≤ M` and `C ≥ 1`. -/
theorem start_arith (C W M : PTm n) (hC : Γ ⊢[PRAAx] le one C) (hWM : Γ ⊢[PRAAx] le W M) :
    Γ ⊢[PRAAx] le (num 3*W) ((num 3*C)*M) := by
  ipra_le! with [hC, hWM]

/-- **The room at the report height of the modulus one** for the threshold `τ = 332`:
`5·332 + 1753 ≤ 56·61 ≤ 56·majorantBits 1 (reportJT 1 y)`. -/
theorem report_room (y : PTm n) :
    Γ ⊢[PRAAx] le (num 5*num 332+num 1753) (num 56*majorantBits one (reportJT one y)) := by
  have hb : Γ ⊢[PRAAx] le (num 61) (majorantBits one (reportJT one y)) :=
    binary_length_ge_of_unit _ _ (size_lower one y)
  ipra_le! with [hb]

#print axioms cost_cap
#print axioms margin_cap
#print axioms stage_mono
#print axioms master
#print axioms report_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLevelTowerBudget
