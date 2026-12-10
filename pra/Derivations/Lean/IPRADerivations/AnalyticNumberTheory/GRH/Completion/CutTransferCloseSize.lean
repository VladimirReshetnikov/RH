import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StageClosenessLater
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalReportMargin
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder

/-!
# The size inequality of the cut transfer

`CutTransferCut.SizeRoom Γ n₀ y q e F m D` is the inequality `e/F + 1/2^(2(k+1)) < m/D` of the cut
transfer (`CutTransferCut.cut_transfer`), `k = pinnedStage n₀ y q` the stage the endpoint is pinned
to. This module derives it for the closeness of `CutTransferCloseRoot.tables_close_at_root` and the
margin of `CutTransferCounted.counted_table_lower`, with explicit constants.

Notation. `J = reportJT q y`, `T = reportLT n₀` (`T ≥ 8` for `n₀ ≥ 100`), `A = anchor J`,
`β = majorantBits q J`, `C = StageClosenessLater.stageCost q J`, `k' ≥ k` a stage, and

* `g = gapExponent T = separationPrecision T − 1` (`binaryLength (128·T) = g + 2`): the separation
  exponent of the lower bound;
* `E = marginExponent q J T = β·(13 + 11·(g+1))`: the exponent of the counted margin at the chart
  separation `2^(−g)`;
* `marginNumerator q J T k' = 2^(2(k'+1)) − 2^E`, `marginDenominator q J T k' = 2^E·2^(2(k'+1))`:
  the lower bound `m/D = 1/2^E − 1/2^(2(k'+1))` of the table of the stage `k'`.

## Results

* `size_arith`: the inequality on arbitrary terms: `F = 16·B·P`, `F² ≤ W'`, `W' = P + m` and
  `C + 2 ≤ 8·B` give `(2C·F² + F)·(P·W') < m·(F²·F)`.
* `stage_cost_fits`: `stageCost q J + 2 ≤ 8·2^(11β)` for `q ≥ 1`. The cost is a polynomial in `q`,
  `A`, `A − 1` with nonnegative coefficients, of degree four, with coefficient sum below `8839`;
  `q + 1`, `A ≤ 2^β` and `18 ≤ β` (`PrincipalTaylorPrescribedBudget.majorant_caps`). In fact
  `stageCost q J + 2 ≤ 8839·2^(4β) ≤ 2^(5β)`.
* `binary_length_split`: `binaryLength (128·T) = g + 2` for `T ≥ 8`.
* `gap_small`: `32·T ≤ 2^g`.
* `pinned_unit`: `2^(k+1) = 16·2^(11β)·2^E` for `k = reportSplitStage q J T`, `T ≥ 8`
  (from `prescribed_stage_eq`).
* `stage_monotone`: `reportSplitStage q J T ≤ reportSplitStage q J L` for `T ≤ L`: the stage of a
  longer length term is not below the pinned stage.
* `margin_fits`: `marginNumerator + 2^E ≤ 2^(2(k'+1))` for `k ≤ k'` (the hypothesis on `x` of
  `counted_table_lower`).
* `size_room`: for `100 ≤ n₀`, `1 ≤ q` and `k ≤ k'`,

      `SizeRoom Γ n₀ y q (2·C) 2^(k+1) (marginNumerator q J T k') (marginDenominator q J T k')`.

  The only hypothesis on the free stage is `k ≤ k'`. No inequality between the cost and the majorant
  remains.

Not proved here: nothing of the size inequality remains open for a stage `k' ≥ k`. The lower bound
`m/D` itself is the named hypothesis `CutTransferCut.LowerAwayFromRoots`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferCloseSize

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalReportMargin (separationPrecision)
open PrincipalTaylorPrescribedBudget (majorantBits prescribedStage prescribed_stage_eq majorant_caps)
open QuarticTaylorCoefficientProgram (anchor)
open StageClosenessLater (stageCost)
open CutTransferCut (SizeRoom pinnedStage)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Arithmetic of the size inequality -/

/-- With `F = 16·B·P`, `F² ≤ W'`, `W' = P + m` and `C + 2 ≤ 8·B`:
`(2C·F² + F)·(P·W') < m·(F²·F)`. -/
theorem size_arith (C F P B W' m : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hP : Γ ⊢[PRAAx] le one P)
    (hW : Γ ⊢[PRAAx] le (F*F) W') (em : Γ ⊢[PRAAx] W' ≐ P+m)
    (eF : Γ ⊢[PRAAx] F ≐ num 16*(B*P)) (hb : Γ ⊢[PRAAx] le (C+two) (num 8*B)) :
    Γ ⊢[PRAAx] lt (((two*C)*(F*F)+F)*(P*W')) (m*((F*F)*F)) := by
  have hW' : Γ ⊢[PRAAx] le one W' := le_trans (Common.one_le_mul _ _ hF hF) hW
  have hK : Γ ⊢[PRAAx] le one (P*W'*(F*F)) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hP hW') (Common.one_le_mul _ _ hF hF)
  -- `(2C + 4)·K ≤ 16·B·K = W'·F³`, `K = P·W'·F²`
  have i : Γ ⊢[PRAAx] le ((two*(C+two))*(P*W'*(F*F))) ((two*(num 8*B))*(P*W'*(F*F))) :=
    mul_le_mul_right (P*W'*(F*F)) (mul_le_mul_left two hb)
  have eK : Γ ⊢[PRAAx] (two*(num 8*B))*(P*W'*(F*F)) ≐ W'*((F*F)*F) :=
    (by ipra_ring : Γ ⊢[PRAAx] (two*(num 8*B))*(P*W'*(F*F)) ≐
      W'*((F*F)*(num 16*(B*P)))).eqTrans
      (congrMul (.eqRefl _) (congrMul (.eqRefl _) eF.eqSymm))
  have i' : Γ ⊢[PRAAx] le ((two*(C+two))*(P*W'*(F*F))) (W'*((F*F)*F)) :=
    le_congr (.eqRefl _) eK i
  -- `F·P·W' ≤ K`
  have ii : Γ ⊢[PRAAx] le (F*(P*W')) (P*W'*(F*F)) :=
    le_congr (by ipra_ring : Γ ⊢[PRAAx] (F*(P*W'))*one ≐ F*(P*W'))
      (by ipra_ring : Γ ⊢[PRAAx] (F*(P*W'))*F ≐ P*W'*(F*F)) (mul_le_mul_left (F*(P*W')) hF)
  -- `P·F³ ≤ K`
  have iii₁ : Γ ⊢[PRAAx] le (P*((F*F)*F)) (P*F*W') :=
    le_congr (by ipra_ring : Γ ⊢[PRAAx] (P*F)*(F*F) ≐ P*((F*F)*F)) (.eqRefl _)
      (mul_le_mul_left (P*F) hW)
  have iii₂ : Γ ⊢[PRAAx] le (P*F*W') (P*W'*(F*F)) :=
    le_congr (by ipra_ring : Γ ⊢[PRAAx] (P*W'*F)*one ≐ P*F*W')
      (by ipra_ring : Γ ⊢[PRAAx] (P*W'*F)*F ≐ P*W'*(F*F)) (mul_le_mul_left (P*W'*F) hF)
  have iii := le_trans iii₁ iii₂
  have split : Γ ⊢[PRAAx] W'*((F*F)*F) ≐ P*((F*F)*F)+m*((F*F)*F) :=
    (congrMul em (.eqRefl _)).eqTrans (by ipra_ring)
  ipra_le! with [i', ii, iii, hK, split]

#print axioms size_arith

/-! ### The cost of one stage against the majorant -/

/-- The polynomial `stageCost q J` in `q`, `A = anchor J`, `m = A − 1` and `w = pred 2^2`. -/
private def poly (q A m w : PTm n) : PTm n :=
  two*((m+A)*(two*(q*two)*(num 3+w*q*(num 9*A+two)))+
      w*q*(num 3*(num 100*(A*A)+num 9*A+num 10)+one))+
    ((m+A+one)*num 4+(((m+A+one)*num 15+(((A+A)*(two*(q*two)*(num 514*A)+two*(q*two))+
      (num 1028*A*A+num 4*A))+((m*two+two+two)+one)))+num 5))

private theorem stage_cost_poly (q J : PTm n) :
    stageCost q J = poly q (anchor J) (monus (anchor J) one) (pred (unit two)) := rfl

private theorem poly_mono (q A m w q' A' m' w' : PTm n)
    (hq : Γ ⊢[PRAAx] le q q') (hA : Γ ⊢[PRAAx] le A A') (hm : Γ ⊢[PRAAx] le m m')
    (hw : Γ ⊢[PRAAx] le w w') : Γ ⊢[PRAAx] le (poly q A m w) (poly q' A' m' w') := by
  have r : ∀ t : PTm n, Γ ⊢[PRAAx] le t t := fun t => le_refl t
  have hmA : Γ ⊢[PRAAx] le (m+A) (m'+A') := Common.add_le_add hm hA
  have hq2 : Γ ⊢[PRAAx] le (two*(q*two)) (two*(q'*two)) :=
    Common.mul_le_mul (r two) (Common.mul_le_mul hq (r two))
  have hwq : Γ ⊢[PRAAx] le (w*q) (w'*q') := Common.mul_le_mul hw hq
  have h9 : Γ ⊢[PRAAx] le (num 9*A+two) (num 9*A'+two) :=
    Common.add_le_add (Common.mul_le_mul (r (num 9)) hA) (r two)
  have x₁ := Common.mul_le_mul hmA
    (Common.mul_le_mul hq2 (Common.add_le_add (r (num 3)) (Common.mul_le_mul hwq h9)))
  have hAA := Common.mul_le_mul hA hA
  have x₂ := Common.mul_le_mul hwq (Common.add_le_add (Common.mul_le_mul (r (num 3))
    (Common.add_le_add (Common.add_le_add (Common.mul_le_mul (r (num 100)) hAA)
      (Common.mul_le_mul (r (num 9)) hA)) (r (num 10)))) (r one))
  have hmA1 := Common.add_le_add hmA (r one)
  have y₁ := Common.mul_le_mul hmA1 (r (num 4))
  have y₂ := Common.mul_le_mul hmA1 (r (num 15))
  have y₃ := Common.add_le_add
    (Common.mul_le_mul (Common.add_le_add hA hA)
      (Common.add_le_add (Common.mul_le_mul hq2 (Common.mul_le_mul (r (num 514)) hA)) hq2))
    (Common.add_le_add (Common.mul_le_mul (Common.mul_le_mul (r (num 1028)) hA) hA)
      (Common.mul_le_mul (r (num 4)) hA))
  have y₄ := Common.add_le_add (Common.add_le_add (Common.add_le_add
    (Common.mul_le_mul hm (r two)) (r two)) (r two)) (r one)
  exact Common.add_le_add (Common.mul_le_mul (r two) (Common.add_le_add x₁ x₂))
    (Common.add_le_add y₁ (Common.add_le_add (Common.add_le_add y₂ (Common.add_le_add y₃ y₄))
      (r (num 5))))

private theorem poly_top (U : PTm n) (hU : Γ ⊢[PRAAx] le one U) :
    Γ ⊢[PRAAx] le (poly U U U (num 4)+two) (num 8839*(U*U*U*U)) := by
  have h₁ : Γ ⊢[PRAAx] le U (U*U) :=
    le_congr (Common.mul_one_right U) (.eqRefl _) (mul_le_mul_left U hU)
  have h₂ : Γ ⊢[PRAAx] le (U*U) (U*U*U) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (U*U) hU)
  have h₃ : Γ ⊢[PRAAx] le (U*U*U) (U*U*U*U) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (U*U*U) hU)
  unfold poly
  ipra_le! with [hU, h₁, h₂, h₃]

/-- `2^(5b) = (2^b)^5`. -/
private theorem unit_five (b : PTm n) :
    Γ ⊢[PRAAx] unit (num 5*b) ≐ unit b*(unit b*unit b*unit b*unit b) := by
  have p₂ : Γ ⊢[PRAAx] unit (b+b) ≐ unit b*unit b := pw_add two b b
  have p₃ : Γ ⊢[PRAAx] unit (b+b+b) ≐ unit b*unit b*unit b :=
    (pw_add two (b+b) b).eqTrans (congrMul p₂ (.eqRefl _))
  have p₄ : Γ ⊢[PRAAx] unit (b+b+b+b) ≐ unit b*unit b*unit b*unit b :=
    (pw_add two (b+b+b) b).eqTrans (congrMul p₃ (.eqRefl _))
  have p₅ : Γ ⊢[PRAAx] unit (b+b+b+b+b) ≐ unit b*unit b*unit b*unit b*unit b :=
    (pw_add two (b+b+b+b) b).eqTrans (congrMul p₄ (.eqRefl _))
  have e : Γ ⊢[PRAAx] unit (num 5*b) ≐ unit (b+b+b+b+b) :=
    LeanProofs.IPRA.Geometry.HypercubeSplit.pw_congr (.eqRefl two) (by ipra_ring)
  exact e.eqTrans (p₅.eqTrans (by ipra_ring))

/-- **The cost of one stage is below the eleventh power of the majorant**:
`stageCost q J + 2 ≤ 8·2^(11β)`, `β = majorantBits q J`, for `q ≥ 1`. (In fact
`stageCost q J + 2 ≤ 8839·2^(4β) ≤ 2^(5β)`.) -/
theorem stage_cost_fits (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (stageCost q J+two) (num 8*unit (num 11*majorantBits q J)) := by
  have caps := majorant_caps q J hq
  have h18 : Γ ⊢[PRAAx] le (num 18) (majorantBits q J) := caps.andE₁
  have hA : Γ ⊢[PRAAx] le (anchor J) (unit (majorantBits q J)) := caps.andE₂.andE₁
  have hqU : Γ ⊢[PRAAx] le q (unit (majorantBits q J)) :=
    le_trans (le_succ_self q) caps.andE₂.andE₂
  have hm : Γ ⊢[PRAAx] le (monus (anchor J) one) (unit (majorantBits q J)) :=
    le_trans (Common.monus_le_self (anchor J) one) hA
  have hw : Γ ⊢[PRAAx] le (pred (unit two)) (num 4) :=
    le_trans (le_congr (.eqRefl _) (Common.pos_of_one_le (unit_positive two)).eqSymm
      (le_succ_self _)) (le_congr (.eqRefl _) (pw_numeral 2 2) (le_refl _))
  have hU : Γ ⊢[PRAAx] le one (unit (majorantBits q J)) := unit_positive _
  have big : Γ ⊢[PRAAx] le (num 8839) (unit (majorantBits q J)) :=
    le_trans (le_congr (.eqRefl _) (pw_numeral 2 18).eqSymm
      (LeanProofs.IPRA.OrderTactics.num_le_num (a := 8839) (b := 2^18) (by norm_num)))
      (unit_monotone h18)
  have mono := poly_mono q (anchor J) (monus (anchor J) one) (pred (unit two))
    (unit (majorantBits q J)) (unit (majorantBits q J)) (unit (majorantBits q J)) (num 4)
    hqU hA hm hw
  have top := poly_top (unit (majorantBits q J)) hU
  have s₁ : Γ ⊢[PRAAx] le (stageCost q J+two)
      (num 8839*(unit (majorantBits q J)*unit (majorantBits q J)*unit (majorantBits q J)*
        unit (majorantBits q J))) := by
    rw [stage_cost_poly]
    exact le_trans (add_le_add_right two mono) top
  have s₂ := mul_le_mul_right (unit (majorantBits q J)*unit (majorantBits q J)*
    unit (majorantBits q J)*unit (majorantBits q J)) big
  have s₃ : Γ ⊢[PRAAx] le (unit (num 5*majorantBits q J)) (unit (num 11*majorantBits q J)) :=
    unit_monotone (mul_le_mul_right (majorantBits q J)
      (LeanProofs.IPRA.OrderTactics.num_le_num (a := 5) (b := 11) (by norm_num)))
  have s₄ : Γ ⊢[PRAAx] le (unit (num 11*majorantBits q J))
      (num 8*unit (num 11*majorantBits q J)) :=
    le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right (unit (num 11*majorantBits q J)) (Common.one_le_succ (num 7)))
  exact le_trans s₁ (le_trans s₂
    (le_trans (le_congr (unit_five (majorantBits q J)) (.eqRefl _) s₃) s₄))

/-! ### The explicit constants -/

/-- The separation exponent of the lower bound, `g = separationPrecision T − 1`. -/
def gapExponent (T : PTm n) : PTm n := pred (separationPrecision T)

/-- The exponent of the counted margin at the chart separation `2^(−g)`:
`E = β·(13 + 11·(g+1))`, `β = majorantBits q J`. -/
def marginExponent (q J T : PTm n) : PTm n :=
  majorantBits q J*(num 13+num 11*succ (gapExponent T))

/-- The numerator of the lower bound of the table of the stage `k'`: `2^(2(k'+1)) − 2^E`. -/
def marginNumerator (q J T k' : PTm n) : PTm n :=
  monus (unit (two*succ k')) (unit (marginExponent q J T))

/-- The denominator of the lower bound of the table of the stage `k'`: `2^E·2^(2(k'+1))`. -/
def marginDenominator (q J T k' : PTm n) : PTm n :=
  unit (marginExponent q J T)*unit (two*succ k')

/-- `binaryLength (128·T) = g + 2` for `T ≥ 8`. -/
theorem binary_length_split (T : PTm n) (hT : Γ ⊢[PRAAx] le (num 8) T) :
    Γ ⊢[PRAAx] binaryLength (num 128*T) ≐ succ (succ (gapExponent T)) := by
  have four : Γ ⊢[PRAAx] le (unit two) (num 128*T) :=
    le_congr (pw_numeral 2 2).eqSymm (.eqRefl _)
      (by ipra_le! with [hT] : Γ ⊢[PRAAx] le (num 4) (num 128*T))
  have paid : Γ ⊢[PRAAx] le (unit two) (unit (binaryLength (num 128*T))) :=
    le_trans four (binary_length_correct _).andE₁
  have two_le : Γ ⊢[PRAAx] le two (binaryLength (num 128*T)) :=
    LeanProofs.IPRA.Geometry.HypercubeSplit.exp_le_of_pw_le paid
  have e : Γ ⊢[PRAAx] binaryLength (num 128*T) ≐
      succ (succ (monus (binaryLength (num 128*T)) two)) :=
    (eq_add_of_le two_le).eqTrans (by ipra_ring)
  have p₁ : Γ ⊢[PRAAx] pred (binaryLength (num 128*T)) ≐
      succ (monus (binaryLength (num 128*T)) two) := (congrPred e).eqTrans (pred_succ _)
  have p₂ : Γ ⊢[PRAAx] gapExponent T ≐ monus (binaryLength (num 128*T)) two :=
    (congrPred p₁).eqTrans (pred_succ _)
  exact e.eqTrans (congrSucc (congrSucc p₂.eqSymm))

/-- `32·T ≤ 2^g`: the planar distance `15/(8·2^g)` is at most `15/(256·T)`. -/
theorem gap_small (T : PTm n) (hT : Γ ⊢[PRAAx] le (num 8) T) :
    Γ ⊢[PRAAx] le (num 32*T) (unit (gapExponent T)) := by
  have cap : Γ ⊢[PRAAx] le (num 128*T) (unit (binaryLength (num 128*T))) :=
    (binary_length_correct _).andE₁
  have e : Γ ⊢[PRAAx] unit (binaryLength (num 128*T)) ≐ unit (gapExponent T)*two*two :=
    (LeanProofs.IPRA.Geometry.HypercubeSplit.pw_congr (.eqRefl two)
      (binary_length_split T hT)).eqTrans
      ((pw_succ two (succ (gapExponent T))).eqTrans
        (congrMul (pw_succ two (gapExponent T)) (.eqRefl two)))
  have cap' : Γ ⊢[PRAAx] le (num 128*T) (unit (gapExponent T)*two*two) :=
    le_congr (.eqRefl _) e cap
  ipra_le! with [cap']

/-- **The stage of the endpoint in the exponents of the margin**: for `T ≥ 8`,
`2^(k+1) = 16·2^(11β)·2^E`, `k = reportSplitStage q J T`. -/
theorem pinned_unit (q J T : PTm n) (hT : Γ ⊢[PRAAx] le (num 8) T) :
    Γ ⊢[PRAAx] unit (succ (reportSplitStage q J T)) ≐
      num 16*(unit (num 11*majorantBits q J)*unit (marginExponent q J T)) := by
  have h : Γ ⊢[PRAAx] le one (prescribedStage q J T) :=
    le_trans Common.one_le_two (le_add_right two _)
  have st : Γ ⊢[PRAAx] succ (reportSplitStage q J T) ≐ prescribedStage q J T :=
    (Common.pos_of_one_le h).eqSymm
  have ex : Γ ⊢[PRAAx] prescribedStage q J T ≐
      marginExponent q J T+num 11*majorantBits q J+num 4 :=
    (prescribed_stage_eq q J T).eqTrans
      ((congrAdd (congrMul (.eqRefl _) (congrAdd (.eqRefl _)
        (congrMul (.eqRefl _) (binary_length_split T hT)))) (.eqRefl _)).eqTrans
        (by unfold marginExponent; ipra_ring))
  have u : Γ ⊢[PRAAx] unit (succ (reportSplitStage q J T)) ≐
      unit (marginExponent q J T+num 11*majorantBits q J+num 4) :=
    LeanProofs.IPRA.Geometry.HypercubeSplit.pw_congr (.eqRefl two) (st.eqTrans ex)
  have v : Γ ⊢[PRAAx] unit (marginExponent q J T+num 11*majorantBits q J+num 4) ≐
      unit (marginExponent q J T)*unit (num 11*majorantBits q J)*num 16 :=
    (pw_add two (marginExponent q J T+num 11*majorantBits q J) (num 4)).eqTrans
      (congrMul (pw_add two (marginExponent q J T) (num 11*majorantBits q J)) (pw_numeral 2 4))
  exact u.eqTrans (v.eqTrans (by ipra_ring))

/-! ### The size inequality -/

section Size

variable (n₀ y q k' : PTm n)

/-- `2^E ≤ 2^(2(k'+1))` for a stage `k'` not below the pinned stage: the numerator of the margin
is `2^(2(k'+1)) − 2^E` exactly (the hypothesis `x + 2^E ≤ 2^(2(t+1))` of
`CutTransferCounted.counted_table_lower` at `x = marginNumerator`). -/
theorem margin_fits (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀)
    (hk : Γ ⊢[PRAAx] le (pinnedStage n₀ y q) k') :
    Γ ⊢[PRAAx] le (marginNumerator q (reportJT q y) (reportLT n₀) k'+
      unit (marginExponent q (reportJT q y) (reportLT n₀))) (unit (two*succ k')) := by
  have hT := report_length_paid (Γ := Γ) n₀ hn₀
  have eF := pinned_unit q (reportJT q y) (reportLT n₀) hT
  have hB : Γ ⊢[PRAAx] le one (num 16*unit (num 11*majorantBits q (reportJT q y))) :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 15)) (unit_positive _)
  have hPF : Γ ⊢[PRAAx] le (unit (marginExponent q (reportJT q y) (reportLT n₀)))
      (unit (succ (pinnedStage n₀ y q))) :=
    le_congr (one_mul _)
      ((by ipra_ring : Γ ⊢[PRAAx] (num 16*unit (num 11*majorantBits q (reportJT q y)))*
        unit (marginExponent q (reportJT q y) (reportLT n₀)) ≐
        num 16*(unit (num 11*majorantBits q (reportJT q y))*
          unit (marginExponent q (reportJT q y) (reportLT n₀)))).eqTrans eF.eqSymm)
      (mul_le_mul_right (unit (marginExponent q (reportJT q y) (reportLT n₀))) hB)
  have hFW : Γ ⊢[PRAAx] le (unit (succ (pinnedStage n₀ y q))) (unit (two*succ k')) :=
    unit_monotone (le_trans (Order.succ_le_succ hk)
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (succ k') Common.one_le_two)))
  have e := eq_add_of_le (le_trans hPF hFW)
  exact le_congr ((add_comm _ _).eqTrans e.eqSymm).eqSymm (.eqRefl _) (le_refl _)

/-- **The size inequality of the cut transfer**, with the closeness `2·stageCost q J/2^(k+1)` of
`CutTransferCloseRoot.tables_close_at_root` and the margin
`(2^(2(k'+1)) − 2^E)/(2^E·2^(2(k'+1)))`, for every stage `k'` not below the pinned stage `k`. -/
theorem size_room (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le (pinnedStage n₀ y q) k') :
    SizeRoom Γ n₀ y q (two*stageCost q (reportJT q y)) (unit (succ (pinnedStage n₀ y q)))
      (marginNumerator q (reportJT q y) (reportLT n₀) k')
      (marginDenominator q (reportJT q y) (reportLT n₀) k') := by
  have hT := report_length_paid (Γ := Γ) n₀ hn₀
  have eF : Γ ⊢[PRAAx] unit (succ (pinnedStage n₀ y q)) ≐
      num 16*(unit (num 11*majorantBits q (reportJT q y))*
        unit (marginExponent q (reportJT q y) (reportLT n₀))) :=
    pinned_unit q (reportJT q y) (reportLT n₀) hT
  have eW : Γ ⊢[PRAAx] unit (two*succ (pinnedStage n₀ y q)) ≐
      unit (succ (pinnedStage n₀ y q))*unit (succ (pinnedStage n₀ y q)) :=
    (LeanProofs.IPRA.Geometry.HypercubeSplit.pw_congr (.eqRefl two) (by ipra_ring)).eqTrans
      (pw_add two (succ (pinnedStage n₀ y q)) (succ (pinnedStage n₀ y q)))
  have hW : Γ ⊢[PRAAx] le (unit (succ (pinnedStage n₀ y q))*unit (succ (pinnedStage n₀ y q)))
      (unit (two*succ k')) :=
    le_congr eW (.eqRefl _) (unit_monotone (mul_le_mul_left two (Order.succ_le_succ hk)))
  have fits := margin_fits n₀ y q k' hn₀ hk
  have em : Γ ⊢[PRAAx] unit (two*succ k') ≐
      unit (marginExponent q (reportJT q y) (reportLT n₀))+
        marginNumerator q (reportJT q y) (reportLT n₀) k' :=
    eq_add_of_le (le_trans (le_add_left _ _) fits)
  have arith := size_arith (stageCost q (reportJT q y)) (unit (succ (pinnedStage n₀ y q)))
    (unit (marginExponent q (reportJT q y) (reportLT n₀)))
    (unit (num 11*majorantBits q (reportJT q y))) (unit (two*succ k'))
    (marginNumerator q (reportJT q y) (reportLT n₀) k') (unit_positive _) (unit_positive _)
    hW em eF (stage_cost_fits q (reportJT q y) hq)
  exact lt_congr
    (congrMul (congrAdd (congrMul (.eqRefl _) eW.eqSymm) (.eqRefl _)) (.eqRefl _))
    (congrMul (.eqRefl _) (congrMul eW.eqSymm (.eqRefl _))) arith

end Size

/-- **The stage of a longer length term is not below the pinned stage.** -/
theorem stage_monotone (q J T L : PTm n) (h : Γ ⊢[PRAAx] le T L) :
    Γ ⊢[PRAAx] le (reportSplitStage q J T) (reportSplitStage q J L) := by
  have st : ∀ X : PTm n, Γ ⊢[PRAAx] succ (reportSplitStage q J X) ≐
      majorantBits q J*(num 13+num 11*binaryLength (num 128*X))+num 4 := fun X =>
    (Common.pos_of_one_le (le_trans Common.one_le_two (le_add_right two _) :
      Γ ⊢[PRAAx] le one (prescribedStage q J X))).eqSymm.eqTrans (prescribed_stage_eq q J X)
  have bl : Γ ⊢[PRAAx] le (binaryLength (num 128*T)) (binaryLength (num 128*L)) :=
    GaussianRootScheduleOrder.binary_length_mono (mul_le_mul_left (num 128) h)
  have mono : Γ ⊢[PRAAx] le (majorantBits q J*(num 13+num 11*binaryLength (num 128*T))+num 4)
      (majorantBits q J*(num 13+num 11*binaryLength (num 128*L))+num 4) :=
    add_le_add_right (num 4) (mul_le_mul_left (majorantBits q J)
      (add_le_add_left (num 13) (mul_le_mul_left (num 11) bl)))
  exact Common.le_of_lt_succ (le_congr (st T).eqSymm (st L).eqSymm mono)

#print axioms stage_monotone
#print axioms stage_cost_fits
#print axioms binary_length_split
#print axioms gap_small
#print axioms pinned_unit
#print axioms margin_fits
#print axioms size_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CutTransferCloseSize
