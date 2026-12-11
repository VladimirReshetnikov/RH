import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftPoleDyadicLayers
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.NaturalBinaryDecaySum
import IPRADerivations.Core.OrderTactics

/-!
# Area bound for one returned pole in a signed left bin

The first four dyadic layers use the total abscissa count. The later
layers use both coordinate bands and a geometric sum. The estimate
includes every prescribed abscissa, including both endpoints.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftPoleArea

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Analysis.NaturalBinaryDecaySum (sum_le_of_binary_decay)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedHorizontalForbiddenHeight
  (radiusSteps height_divisions_factor subst_reportHeightDivisions subst_safetyDenominator)
open RetainedHorizontalPassingMark (valueRounding)
open RetainedHorizontalCostBoxCount (subst_valueRounding)
open RetainedHorizontalCostSample (rounded_numerator_spec)
open RetainedHorizontalCostGridBounds (mesh_positive)
open RetainedLeftPoleGrid (poleAt largeBit large_bit_cases large_bit_one_iff)
open RetainedLeftPoleBoxCount
  (countData subst_countData largeCount largeMatrix large_matrix_at large_count_scaled large_count_scaled_ordinate)
open RetainedLeftPoleDyadicLayers
  (costData subst_costData layerBody layerCost layer_at poleMass pole_mass_le_dyadic_layers)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem safety_positive (R : PTm n) : Γ ⊢[PRAAx] le one (safetyDenominator R) :=
  by ipra_pos using [safetyDenominator]

private theorem safety_le_height (R : PTm n) :
    Γ ⊢[PRAAx] le (safetyDenominator R) (reportHeightDivisions R) :=
  le_congr (Common.mul_one_right _) (height_divisions_factor R).eqSymm
    (mul_le_mul_left (safetyDenominator R) (by ipra_pos using [radiusSteps]))

private theorem safety_le_left (R J y h : PTm n) :
    Γ ⊢[PRAAx] le (safetyDenominator R) (reportLeftDivisions R J y h) := by
  let G := safetyDenominator R
  have hp : Γ ⊢[PRAAx] le G (pw G (num 2)) :=
    le_congr (Common.mul_one_right G) (Common.pw_two G).eqSymm (mul_le_mul_left G (safety_positive R))
  exact le_trans hp (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (pw G (num 2))
    (by ipra_pos : Γ ⊢[PRAAx] le one (num 10000*(J+num 2)*pw (succ (y+h)) (num 2)*succ (length R)))))

private theorem no_large_cell (J j R N a i r T : PTm n) (top : Bool)
    (cap : Γ ⊢[PRAAx] le (safetyDenominator R) T) :
    Γ ⊢[PRAAx] largeBit J j R N a i r T top ≐ zero := by
  refine .orE (large_bit_cases J j R N a i r T top) Prf.hyp0 ?_
  have h := (large_bit_one_iff (Γ := Γ) J j R N a i r T top).wk.iffMp Prf.hyp0
  let Δ := (largeBit J j R N a i r T top ≐ one) :: Γ
  have paid : Δ ⊢[PRAAx] le (poleAt J j R N a i r top) (valueRounding R*safetyDenominator R) :=
    (rounded_numerator_spec _ _ _).andE₂
  exact le_lt_absurd _ (le_trans paid (mul_le_mul_left (valueRounding R) cap.wk)) h

private theorem no_large_count (J j R N r T : PTm n) (top : Bool)
    (cap : Γ ⊢[PRAAx] le (safetyDenominator R) T) :
    Γ ⊢[PRAAx] largeCount J j R N r T top ≐ zero := by
  let A := largeMatrix top
  let Q := reportHeightDivisions R
  let x := countData J j R N r T
  let H := succ N*Q
  refine (BlockSum.flatten A (Γ := Γ) (m := succ N) (N := Q) (x := x)
    (Common.pos_of_one_le (mesh_positive R))).eqSymm.eqTrans ?_
  refine sum_zero_of_bounded (BlockSum.flatB A) (pairT Q x) H ?_
  ipra_enter [hin] with [shifted := cap] using [subst_le, subst_safetyDenominator]
  let s (u : PTm n) := Syn.shift u
  let Δ := lt (var 0) (s H) :: Γ.map Fm.shift
  let Q' := reportHeightDivisions (s R)
  let X := countData (s J) (s j) (s R) (s N) (s r) (s T)
  let a := quo (var 0) Q'
  let i := rem (var 0) Q'
  have read := (BlockSum.flat_at (Γ := Δ) A (var 0) Q' X).eqTrans
    (large_matrix_at (s J) (s j) (s R) (s N) a i (s r) (s T) top)
  simpa only [Δ, s, Syn.shift, Q, Q', x, X, subst_pairT, subst_countData, subst_reportHeightDivisions] using
    read.eqTrans (no_large_cell (s J) (s j) (s R) (s N) a i (s r) (s T) top shifted)

private theorem no_layer_cost (J j R N r T : PTm n) (top : Bool)
    (cap : Γ ⊢[PRAAx] le (safetyDenominator R) T) :
    Γ ⊢[PRAAx] layerCost J j R N r T top ≐ zero :=
  (congrMul (.eqRefl _) (no_large_count J j R N r T top cap)).eqTrans (mul_zero _)

private theorem ordinate_layer_le (J j R N r T : PTm n) (top : Bool)
    (hN : Γ ⊢[PRAAx] le one N) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le (layerCost J j R N r T top)
      (num 3*(succ N*reportHeightDivisions R*valueRounding R)) := by
  let G := safetyDenominator R
  let Q := reportHeightDivisions R
  let W := valueRounding R
  refine .orE (lt_or_le T G) ?_ ?_
  · let Δ := lt T G :: Γ
    have small : Δ ⊢[PRAAx] le T Q :=
      le_trans (le_of_lt Prf.hyp0) (safety_le_height R)
    have bound := large_count_scaled_ordinate (Γ := Δ) J j R N r T top hN.wk hT.wk
    have pay := mul_le_mul_right W
      (le_trans bound (mul_le_mul_left (succ N) (add_le_add_left (two*Q) small)))
    exact le_congr (by unfold layerCost; ipra_ring) (by ipra_ring) pay
  · exact le_congr (no_layer_cost J j R N r T top Prf.hyp0).eqSymm (.eqRefl _) (zero_le _)

private theorem rectangle_layer_scaled (J j R N r T : PTm n) (top : Bool)
    (hGN : Γ ⊢[PRAAx] le (safetyDenominator R) N) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le (T*layerCost J j R N r T top)
      (num 51*(succ N*reportHeightDivisions R*valueRounding R)) := by
  let G := safetyDenominator R
  let Q := reportHeightDivisions R
  let W := valueRounding R
  have hN := le_trans (safety_positive R) hGN
  refine .orE (lt_or_le T G) ?_ ?_
  · let Δ := lt T G :: Γ
    have tG : Δ ⊢[PRAAx] le T G := le_of_lt Prf.hyp0
    have tN := le_trans tG hGN.wk
    have tQ : Δ ⊢[PRAAx] le T Q := le_trans tG (safety_le_height R)
    have small := large_count_scaled (Γ := Δ) J j R N r T top hN.wk hT.wk
    have rectangle := Common.mul_le_mul (add_le_add_left (two*(num 8*N)) tN) (add_le_add_left (two*Q) tQ)
    have paid := mul_le_mul_right W (le_trans small rectangle)
    unfold layerCost
    ipra_le! with [paid, mul_le_mul_left (num 51*(Q*W)) (le_succ_self (Γ := Δ) N)] using [Q, W]
  · let Δ := le G T :: Γ
    have z := (congrMul (.eqRefl T) (no_layer_cost (Γ := Δ) J j R N r T top Prf.hyp0)).eqTrans (mul_zero T)
    exact le_congr z.eqSymm (.eqRefl _) (zero_le _)

private theorem cap_horizon (G : PTm n) : Γ ⊢[PRAAx] le G (pw two (succ G)) := by
  have left := congrAdd (pw_base_one (Γ := Γ) (succ G))
    ((congrMul (.eqRefl (succ G)) (pw_base_one G)).eqTrans (Common.mul_one_right _))
  have upper : Γ ⊢[PRAAx] le (one+succ G) (pw two (succ G)) :=
    le_congr left (.eqRefl _) (pw_bernoulli_unit one G)
  exact le_trans (le_succ_self G) (le_trans (le_add_left _ _) upper)

private theorem sum_pole_layers (J j R N r E : PTm n) (top : Bool)
    (hGN : Γ ⊢[PRAAx] le (safetyDenominator R) N) :
    Γ ⊢[PRAAx] le (ap2 (sumF (layerBody top)) (num 4+E) (costData J j R N r))
      (num 20*(succ N*reportHeightDivisions R*valueRounding R)) := by
  let A := layerBody top
  let x := costData J j R N r
  let S := succ N*reportHeightDivisions R*valueRounding R
  have firstFour : Γ ⊢[PRAAx] le (ap2 (sumF A) (num 4) x) (num 4*(num 3*S)) := by
    refine sum_le_uniform_bound A (.allI (.impI ?_))
    let s (u : PTm n) := Syn.shift u
    let Δ := lt (var 0) (s (num 4)) :: Γ.map Fm.shift
    have hN : Δ ⊢[PRAAx] le one (s N) := by
      simpa only [Δ, s, Fm.shift, Syn.shift, subst_le, one, PTm.subst_succ, PTm.subst_zero] using
        (le_trans (safety_positive R) hGN).shift.wk
    have localBound := ordinate_layer_le (s J) (s j) (s R) (s N) (s r) (pw two (var 0)) top hN (by ipra_pos)
    simpa only [A, x, S, Δ, s, Syn.shift, subst_costData, subst_reportHeightDivisions,
      subst_valueRounding, PTm.subst_num, PTm.subst_succ, PTm.subst_mul] using
      le_congr (layer_at (s J) (s j) (s R) (s N) (s r) (var 0) top).eqSymm (.eqRefl _) localBound
  have tail : Γ ⊢[PRAAx] le (ap2 (sumF (offB A)) E (pairT (num 4) x)) (two*(num 4*S)) := by
    refine sum_le_of_binary_decay (offB A) E (pairT (num 4) x) (num 4*S) ?_
    ipra_enter [hin] with [hgn := hGN] using [subst_le, subst_safetyDenominator]
    let s (u : PTm n) := Syn.shift u
    let Δ := lt (var 0) (s E) :: Γ.map Fm.shift
    let X := costData (s J) (s j) (s R) (s N) (s r)
    let T : PTm (n+1) := pw two (num 4+var 0)
    let U : PTm (n+1) := pw two (var 0)
    let C := layerCost (s J) (s j) (s R) (s N) (s r) T top
    let S' := succ (s N)*reportHeightDivisions (s R)*valueRounding (s R)
    have paid := rectangle_layer_scaled (s J) (s j) (s R) (s N) (s r) T top hgn (by ipra_pos)
    have split : Δ ⊢[PRAAx] T ≐ num 16*U :=
      (pw_add two (num 4) (var 0)).eqTrans (congrMul (pw_numeral 2 4) (.eqRefl U))
    have bound : Δ ⊢[PRAAx] le (num 16*(U*C)) (num 16*(num 4*S')) :=
      le_trans (le_congr ((congrMul split (.eqRefl C)).eqTrans (by ipra_ring)) (.eqRefl _) paid)
        (by ipra_le! using [S'])
    have simple := Common.mul_cancel_le (by ipra_pos) bound
    have read := (inst2_offB_pair (Γ := Δ) A (var 0) (num 4) X).eqTrans
      (layer_at (s J) (s j) (s R) (s N) (s r) (num 4+var 0) top)
    simpa only [A, x, X, S, S', U, Δ, s, Syn.shift, subst_pairT, subst_costData,
      subst_reportHeightDivisions, subst_valueRounding, PTm.subst_num, PTm.subst_succ,
      PTm.subst_mul] using le_congr (congrMul (.eqRefl U) read).eqSymm (.eqRefl _) simple
  exact le_congr (sum_split A (num 4) E x).eqSymm (by dsimp only [S]; ipra_ring) (add_le_add₂ firstFour tail)

/-- Per returned root occurrence, the literal sampled left bin has mean
at most twenty-one units after dividing by the grid size and rounding scale. -/
theorem report_pole_grid_mass_le (J j R y h r : PTm n) (top : Bool) :
    let N := reportLeftDivisions R J y h
    Γ ⊢[PRAAx] le (poleMass J j R N r top)
      (num 21*(succ N*reportHeightDivisions R*valueRounding R)) := by
  intro N
  let G := safetyDenominator R
  let E := succ G
  let S := succ N*reportHeightDivisions R*valueRounding R
  have horizon : Γ ⊢[PRAAx] le G (pw two (num 4+E)) :=
    le_trans (cap_horizon G) (pw_le_pw_exp Common.one_le_two (le_add_left E (num 4)))
  exact le_trans (pole_mass_le_dyadic_layers J j R N r (num 4+E) top horizon)
    (le_congr (.eqRefl _) (by unfold S; ipra_ring)
      (add_le_add_left S (sum_pole_layers J j R N r E top (safety_le_left R J y h))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftPoleArea
