import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFixedMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMollifierMargin

/-! The local detector margin with room for the imprimitive Euler factors
and for approximating their value by the checked table. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaTableMargin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalLowerOrder (lower_mono)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded)
open TwistChoiceCount (detectorBound detector_guard gammaExponent width)
open TwistThetaFixedMargin (marginAtWidth)
open TwistThetaMollifierMargin (mollifier_margin_ratio)
open TwistThetaWidthAnnulus (widthAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The first upper shell already doubles the starting width. Its
threshold pays a quarter-scale product error, with room for later shells. -/
theorem shell_threshold_strong (q k h W j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le (width q k h) W) :
    let V := widthAt W (succ j)
    Γ ⊢[PRAAx] le (num 200*pw two (two*gammaExponent h)) ((q*V)*(q*V)) := by
  intro V
  have double : Γ ⊢[PRAAx] le (two*width q k h) V := by
    have step := le_congr (pw_one two) (.eqRefl _)
      (pw_le_pw_exp (Γ := Γ) Common.one_le_two (zero_lt_succ j))
    exact le_congr (mul_comm _ _) (.eqRefl _) (Common.mul_le_mul hW step)
  have root : Γ ⊢[PRAAx] le (two*(q*width q k h)) (q*V) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left q double)
  have square : Γ ⊢[PRAAx] le (num 4*detectorBound q k h) ((q*V)*(q*V)) :=
    le_congr (by unfold detectorBound; ipra_ring) (.eqRefl _) (Common.mul_le_mul root root)
  have paid : Γ ⊢[PRAAx] le (num 200*pw two (two*gammaExponent h)) (num 4*detectorBound q k h) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 4) (detector_guard q k h hq))
  exact le_trans paid square

theorem shell_threshold_with_reserve (q k h W j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le (width q k h) W) :
    let V := widthAt W (succ j)
    Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent h)) ((q*V)*(q*V)) :=
  le_trans (by ipra_le!) (shell_threshold_strong q k h W j hq hW)

def tableErrorDen (q W h : PTm n) : PTm n :=
  num 4*pw two (gammaExponent h)*(((q*W)*(q*W))+num 3)*pw two (two*q)

theorem margin_read (q W h : PTm n) :
    Γ ⊢[PRAAx] marginAtWidth q W h ≐ two*tableErrorDen q W h := by
  have factor : Γ ⊢[PRAAx] pw two (two*q+gammaExponent h+one) ≐
      (pw two (two*q)*pw two (gammaExponent h))*two :=
    (pw_add two (two*q+gammaExponent h) one).eqTrans
      (congrMul (pw_add two (two*q) (gammaExponent h)) (pw_one two))
  unfold marginAtWidth tableErrorDen
  ipra_lc (4*Groth.ι (IPRA.Q.mk Γ ((q*W)*(q*W)+num 3)))*natEq factor

/-- The primitive value floor transfers to the exact local table,
including the original finite Euler correction. -/
theorem table_of_primitive_floor (l correction tableValue q W h : PTm n)
    (floor : Γ ⊢[PRAAx] lower l (num 3)
      (num 4*pw two (gammaExponent h)*(((q*W)*(q*W))+num 3)))
    (factors : Γ ⊢[PRAAx] lower correction one (pw two (two*q)))
    (tableError : Γ ⊢[PRAAx] distanceBounded (qmul l correction) tableValue one (tableErrorDen q W h)) :
    Γ ⊢[PRAAx] lower tableValue (num 4) (marginAtWidth q W h) := by
  let B := pw two (gammaExponent h)
  let R := (q*W)*(q*W)
  let A := R+num 3
  let C := pw two (two*q)
  let D := tableErrorDen q W h
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos using [B]
  have hA : Γ ⊢[PRAAx] le one A := by ipra_pos using [A]
  have hC : Γ ⊢[PRAAx] le one C := by ipra_pos using [C]
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos using [D, tableErrorDen]
  have low : Γ ⊢[PRAAx] lower l (num 3) ((num 3+one)*B*A) :=
    lower_congr (.eqRefl _) (.eqRefl _) (by dsimp only [B,A,R]; ipra_ring) floor
  have lD : Γ ⊢[PRAAx] le one ((num 3+one)*B*A) := by ipra_pos with [hB, hA]
  have whole := product_lower l correction (num 3) ((num 3+one)*B*A) one C lD hC low factors
  have source : Γ ⊢[PRAAx] lower (qmul l correction) (two+one) D :=
    lower_congr (.eqRefl _) (by ipra_ring) (by unfold D tableErrorDen B A C R; ipra_ring) whole
  have atTable := lower_after_error (qmul l correction) tableValue two one D (le_refl one) hD source tableError
  have h₂D : Γ ⊢[PRAAx] le one (two*D) := by ipra_pos with [hD]
  exact lower_congr (.eqRefl _) (.eqRefl _) (margin_read q W h).eqSymm
    (lower_mono tableValue two D (num 4) (two*D) hD h₂D (by ipra_le!) atTable)

/-- The certified primitive product and correction margins imply the exact
local table comparison used by the fixed-net test. -/
theorem literal_table_margin (g l m correction tableValue q W h : PTm n)
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent h)) ((q*W)*(q*W)))
    (gamma : Γ ⊢[PRAAx] lower g one (pw two (gammaExponent h)))
    (mollifier : Γ ⊢[PRAAx] bounded m ((q*W)*(q*W)+num 3) one)
    (error : Γ ⊢[PRAAx] distanceBounded (qmul g (qmul l m)) (qmul g g) (num 25) ((q*W)*(q*W)))
    (factors : Γ ⊢[PRAAx] lower correction one (pw two (two*q)))
    (tableError : Γ ⊢[PRAAx] distanceBounded (qmul l correction) tableValue one (tableErrorDen q W h)) :
    Γ ⊢[PRAAx] lower tableValue (num 4) (marginAtWidth q W h) := by
  let B := pw two (gammaExponent h)
  let R := (q*W)*(q*W)
  let A := R+num 3
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos using [B]
  have hA : Γ ⊢[PRAAx] le one A := by ipra_pos using [A]
  have hR : Γ ⊢[PRAAx] le one R := le_trans (by ipra_pos) threshold
  have square := Common.pw_double (Γ := Γ) two (gammaExponent h)
  have paid : Γ ⊢[PRAAx] le ((num 3+one)*(B*B)*num 25) R :=
    le_congr ((congrMul (.eqRefl (num 100)) square).eqTrans (by unfold B; ipra_ring)) (.eqRefl _) threshold
  have low := mollifier_margin_ratio g l m B A (num 25) R (num 3) hB hA hR gamma mollifier error paid
  exact table_of_primitive_floor l correction tableValue q W h
    (lower_congr (.eqRefl _) (.eqRefl _) (by dsimp only [B,A,R]; ipra_ring) low) factors tableError

#print axioms shell_threshold_with_reserve
#print axioms table_of_primitive_floor
#print axioms literal_table_margin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaTableMargin
