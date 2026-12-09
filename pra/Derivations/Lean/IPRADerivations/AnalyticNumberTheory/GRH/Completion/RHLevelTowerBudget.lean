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
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRootSchedule (binaryLength binary_length_correct)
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
  have uV : Γ ⊢[PRAAx] le (size Q J) (commonBase Q J) := by
    unfold commonBase
    ipra_le 31*sl (zero_le (size Q J))
  have dV : Γ ⊢[PRAAx] le (two*size Q J) (commonBase Q J) := by
    unfold commonBase
    ipra_le 30*sl (zero_le (size Q J))
  have aV := le_trans links.andE₁ uV
  have qV : Γ ⊢[PRAAx] le Q (commonBase Q J) := le_trans (le_succ_self Q) (le_trans
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (succ Q) ha))
    (le_trans links.andE₂ dV))
  have cV : Γ ⊢[PRAAx] le (monus (anchor J) one+anchor J) (commonBase Q J) := by
    unfold commonBase
    ipra_le sl (Common.monus_le_self (anchor J) one) + 2*sl links.andE₁ + 30*sl (zero_le (size Q J))
  exact .andI (le_trans ha aV) (.andI qV (.andI aV cV))

/-- `2^c·P + 1 ≤ 2^(c+1)·P` for `2^c·P ≥ 1`. -/
theorem succ_double (c P : PTm n) (h : Γ ⊢[PRAAx] le one (unit c*P)) :
    Γ ⊢[PRAAx] le (succ (unit c*P)) (unit (succ c)*P) := by
  have e : Γ ⊢[PRAAx] unit (succ c)*P ≐ unit c*P+unit c*P :=
    (congrMul (pw_succ two c) (.eqRefl P)).eqTrans (by unfold unit; ipra_ring)
  exact le_congr (succ_eq_add_one _).eqSymm e.eqSymm (add_le_add_left (unit c*P) h)

/-- **The costs of the levels below `Q`**: `cost q J + 1 ≤ 2^56·V^4`. -/
theorem cost_cap (Q J q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) (hq : Γ ⊢[PRAAx] le q Q) :
    Γ ⊢[PRAAx] le (succ (cost q J)) (costCap Q J) := by
  have i := base_inputs Q J hQ
  have f : Γ ⊢[PRAAx] le (cost q J) (unit (num 55)*pw (commonBase Q J) (num 4)) :=
    PrincipalReportCostBound.prescribed q J (commonBase Q J) i.andE₁ (le_trans hq i.andE₂.andE₁)
      i.andE₂.andE₂.andE₁ i.andE₂.andE₂.andE₂
  have hX : Γ ⊢[PRAAx] le one (unit (num 55)*pw (commonBase Q J) (num 4)) :=
    positive_product _ _ (unit_positive _) (pw_one_le i.andE₁ _)
  exact le_trans (Order.succ_le_succ f) (succ_double (num 55) (pw (commonBase Q J) (num 4)) hX)

/-- The cap is positive. -/
theorem cost_cap_positive (Q J : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le one (costCap Q J) :=
  le_trans (Common.one_le_succ _) (cost_cap Q J Q hQ (le_refl Q))

/-- **The denominator of the margin floor of the level `Q`**: `E₀(Q) ≤ 2^416·V^63`. -/
theorem margin_cap (Q J H : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] le (denominator Q J (H+num 4) (rate Q J)+num 12*Q)
      (unit (num 416)*pw (commonBase Q J) (num 63)) := by
  have i := base_inputs Q J hQ
  have large : Γ ⊢[PRAAx] le (H+num 4) (J+num 12) := by ipra_le sl hH
  have rates : Γ ⊢[PRAAx] le (rate Q J)
      (num 16*Q*(one+PrincipalRightUniformDerivative.valueCap Q J)) :=
    le_of_eq_add (d := zero) (by dsimp only [rate]; ipra_ring)
  have e : Fits Γ (commonBase Q J) (denominator Q J (H+num 4) (rate Q J)) 415 63 :=
    principal_shift_bound Q J (H+num 4) (rate Q J) (numerator Q J (rate Q J)) hQ large rates
      (le_refl _)
  exact PrincipalReportCostBound.raise i.andE₁ (by decide) (by decide)
    (PrincipalReportCostBound.sum i.andE₁ e
      (PrincipalReportCostBound.product (PrincipalReportCostBound.digit _ 12 4 (by decide))
        (PrincipalReportCostBound.base i.andE₂.andE₁)))

/-- `size Q J ≤ 2^14·size 1 J` for `Q + 1 ≤ 2^15`. -/
theorem size_cap (Q J : PTm n) (hcap : Γ ⊢[PRAAx] le (succ Q) (unit (num 15))) :
    Γ ⊢[PRAAx] le (size Q J) (unit (num 14)*size one J) := by
  have s := mul_le_mul_left two
    (mul_le_mul_right (pw (J+num 8+num 8) two) (mul_le_mul_left (num 256) hcap))
  have e : Γ ⊢[PRAAx] two*(num 256*unit (num 15)*pw (J+num 8+num 8) two) ≐
      unit (num 14)*(two*(num 256*succ one*pw (J+num 8+num 8) two)) :=
    (congrMul (.eqRefl two) (congrMul (congrMul (.eqRefl (num 256)) (pw_succ two (num 14)))
      (.eqRefl _))).eqTrans (by unfold unit; ipra_ring)
  exact le_congr (.eqRefl _) e s

/-- **The common base against the bits of the modulus one**: `V ≤ 2^(19 + B)`. -/
theorem base_cap (Q J : PTm n) (hcap : Γ ⊢[PRAAx] le (succ Q) (unit (num 15))) :
    Γ ⊢[PRAAx] le (commonBase Q J) (unit (num 19+majorantBits one J)) := by
  have rv : Γ ⊢[PRAAx] le (size one J) (unit (majorantBits one J)) :=
    (binary_length_correct (size one J)).andE₁
  have s := le_trans (size_cap Q J hcap) (mul_le_mul_left (unit (num 14)) rv)
  have s' : Γ ⊢[PRAAx] le (commonBase Q J) (num 32*(unit (num 14)*unit (majorantBits one J))) :=
    mul_le_mul_left (num 32) s
  have e : Γ ⊢[PRAAx] num 32*(unit (num 14)*unit (majorantBits one J)) ≐
      unit (num 19+majorantBits one J) :=
    (congrMul (pw_numeral 2 5).eqSymm (pw_add two (num 14) (majorantBits one J)).eqSymm).eqTrans
      ((pw_add two (num 5) (num 14+majorantBits one J)).eqSymm.eqTrans
        (congrAp2 powF (by ipra_ring) (.eqRefl two)))
  exact le_congr (.eqRefl _) e s'

/-! ### The stages -/

/-- The stage of the modulus one is the smallest: `2^(k_1) ≤ 2^(k_q)`. -/
theorem stage_mono (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (unit (prescribedStage one J L)) (unit (prescribedStage q J L)) := by
  have sz : Γ ⊢[PRAAx] le (size one J) (size q J) :=
    mul_le_mul_left two (mul_le_mul_right _ (mul_le_mul_left (num 256) (Order.succ_le_succ hq)))
  have hB : Γ ⊢[PRAAx] le (majorantBits one J) (majorantBits q J) :=
    binary_length_le_of_unit (size one J) (majorantBits q J)
      (le_trans sz (binary_length_correct (size q J)).andE₁)
  exact GaussianExponentialReference.unit_monotone
    (le_congr (prescribed_stage_eq one J L).eqSymm (prescribed_stage_eq q J L).eqSymm
      (add_le_add_right (num 4) (mul_le_mul_right _ hB)))

/-- The stage of the modulus one is below its floor exponent: `2^(k_1) ≤ 2^(μ_1 + 2)`. -/
theorem stage_le_mesh (J L : PTm n) :
    Γ ⊢[PRAAx] le (unit (prescribedStage one J L)) (unit (meshExponent one J L+two)) := by
  have hB : Γ ⊢[PRAAx] le (num 18) (majorantBits one J) :=
    (majorant_caps one J (le_refl one)).andE₁
  have ex : Γ ⊢[PRAAx] le (majorantBits one J*(num 13+num 11*binaryLength (num 128*L))+num 4)
      (majorantBits one J*(num 13+num 11*(binaryLength (num 128*L)+num 5))+two) := by
    ipra_le 55*sl hB + 988
  exact GaussianExponentialReference.unit_monotone
    (le_congr (prescribed_stage_eq one J L).eqSymm (.eqRefl _) ex)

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
  have i := base_inputs Q J hQ
  have md := margin_cap Q J H hQ hH
  have cf : Fits Γ (commonBase Q J) (costCap Q J) 56 4 := le_refl _
  have ce : Γ ⊢[PRAAx] le (costCap Q J*(denominator Q J (H+num 4) (rate Q J)+num 12*Q))
      (unit (num 472)*pw (commonBase Q J) (num 67)) :=
    PrincipalReportCostBound.raise i.andE₁ (by decide) (by decide)
      (PrincipalReportCostBound.product cf md)
  have pV : Γ ⊢[PRAAx] le (pw (commonBase Q J) (num 67))
      (unit ((num 19+majorantBits one J)*num 67)) :=
    le_congr (.eqRefl _) (pw_pow two _ _) (pw_le_pw (num 67) (base_cap Q J hcap))
  have a1 : Γ ⊢[PRAAx] le (costCap Q J*(denominator Q J (H+num 4) (rate Q J)+num 12*Q))
      (unit (num 472+(num 19+majorantBits one J)*num 67)) :=
    le_congr (.eqRefl _) (pw_add two _ _).eqSymm
      (le_trans ce (mul_le_mul_left (unit (num 472)) pV))
  have a3 := mul_le_mul_left (unit (num 12)) (mul_le_mul_right (unit (num 5*τ)) a1)
  have eq : Γ ⊢[PRAAx]
      unit (num 12)*(unit (num 472+(num 19+majorantBits one J)*num 67)*unit (num 5*τ)) ≐
        unit (num 12+((num 472+(num 19+majorantBits one J)*num 67)+num 5*τ)) :=
    (congrMul (.eqRefl _) (pw_add two _ _).eqSymm).eqTrans (pw_add two _ _).eqSymm
  have hg : Γ ⊢[PRAAx] le (num 10) (binaryLength (num 128*L)) := binary_length_ge_of_unit _ _
    (le_congr ((by ipra_ring : Γ ⊢[PRAAx] num 128*num 8 ≐ num 1024).eqTrans
      (pw_numeral 2 10).eqSymm) (.eqRefl _) (mul_le_mul_left (num 128) hL))
  have prod := mul_le_mul_left (majorantBits one J) hg
  have ex : Γ ⊢[PRAAx] le (num 12+((num 472+(num 19+majorantBits one J)*num 67)+num 5*τ))
      (majorantBits one J*(num 13+num 11*binaryLength (num 128*L))+num 4) := by
    ipra_le sl hτ + 11*sl prod
  exact le_trans (le_congr (.eqRefl _) eq a3)
    (GaussianExponentialReference.unit_monotone
      (le_congr (.eqRefl _) (prescribed_stage_eq one J L).eqSymm ex))

/-! ### The consequences used at the top level -/

/-- `X ≤ W` from `K·(X·G) ≤ W` with `K, G ≥ 1`. -/
theorem drop_factors (K X G W : PTm n) (hK : Γ ⊢[PRAAx] le one K) (hG : Γ ⊢[PRAAx] le one G)
    (h : Γ ⊢[PRAAx] le (K*(X*G)) W) : Γ ⊢[PRAAx] le X W :=
  le_trans (le_congr (Common.mul_one_right X) (.eqRefl _) (mul_le_mul_left X hG))
    (le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (X*G) hK)) h)

/-- `4779·C/W ≤ 3/(E·G + 1)` from `4096·C·E·G ≤ W` and `E·G ≥ 1`. -/
theorem fit_arith (C E G W : PTm n) (hEG : Γ ⊢[PRAAx] le one (E*G))
    (h : Γ ⊢[PRAAx] le (num 4096*((C*E)*G)) W) :
    Γ ⊢[PRAAx] le ((num 4779*C)*succ (E*G)) (num 3*W) := by
  have h2 := mul_le_mul_left C hEG
  ipra_le 3*sl h + 4779*sl h2 + 2730*sl (zero_le ((C*E)*G))

/-- `3/M ≤ 3C/W` from `W ≤ M` and `C ≥ 1`. -/
theorem start_arith (C W M : PTm n) (hC : Γ ⊢[PRAAx] le one C) (hWM : Γ ⊢[PRAAx] le W M) :
    Γ ⊢[PRAAx] le (num 3*W) ((num 3*C)*M) := by
  have g := Common.mul_le_mul hC hWM
  ipra_le 3*sl g

/-- **The room at the report height of the modulus one** for the threshold `τ = 332`:
`5·332 + 1753 ≤ 56·61 ≤ 56·majorantBits 1 (reportJT 1 y)`. -/
theorem report_room (y : PTm n) :
    Γ ⊢[PRAAx] le (num 5*num 332+num 1753) (num 56*majorantBits one (reportJT one y)) :=
  le_trans (le_of_eq_add (d := num 3) (by ipra_ring))
    (mul_le_mul_left (num 56) (binary_length_ge_of_unit _ _ (size_lower one y)))

#print axioms cost_cap
#print axioms margin_cap
#print axioms stage_mono
#print axioms master
#print axioms report_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLevelTowerBudget
