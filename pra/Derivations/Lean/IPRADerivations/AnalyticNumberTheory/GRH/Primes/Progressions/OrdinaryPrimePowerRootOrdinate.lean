import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerRootSample
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerPrefixLower
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerPhaseWindows

/-! Unconditional iPRA low-ordinate exclusion (`|Im r| > 1/16`) for crossed roots of the
principal split in `rootContext` and `unitContext`, together with the resulting lower bound
on the count of phase intervals `[2πk - 1/2, 2πk + 1/2]` (`unitContext_phase_window_count`). -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ComplexLogarithmRemainder (normSq)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalLowerBounds (lower_to_cleared)
open GaussianRationalMetric (bounded_to_cleared)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRawWeightDefect (chart_coordinate)
open PrincipalTaylorSharedObservation (rawCorrected)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (anchor_positive)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRootSquare (imagNegative imagPositive realNegative realPositive strictInterior)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedRectangleRootSelection (crossingBit crossing_bit_iff)
open RetainedRightCrossingSeparation (rightVertexRow)
open RHEndpointUnit (cutoff unitContext)
open RHRootGuardExclusion (rectS rectU rectX rect_geometry rootContext root_interior roots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem ad_shift_eq (x y u v : PTm n)
    (h : Γ ⊢[PRAAx] x + v ≐ y + u) :
    Γ ⊢[PRAAx] ad x y ≐ ad u v := by
  ipra_cases (le_total x y) as [hxy, hyx] with [h]
  · have huv : (le x y :: Γ) ⊢[PRAAx] le u v := by
      apply le_of_eq_add (d := monus y x)
      apply deriveNat
      have e1 := natEq (eq_add_of_le hxy)
      have eh := natEq h
      ipra_simps
      linear_combination e1 + eh
    have e1 := natEq (eq_add_of_le hxy)
    have e2 := natEq hxy
    have e3 := natEq (eq_add_of_le huv)
    have e4 := natEq huv
    have eh := natEq h
    apply deriveNat
    unfold ad
    ipra_simps
    linear_combination e2 - e4 - e1 + e3 - eh
  · have hvu : (le y x :: Γ) ⊢[PRAAx] le v u := by
      apply le_of_eq_add (d := monus x y)
      apply deriveNat
      have e1 := natEq (eq_add_of_le hyx)
      have eh := natEq h
      ipra_simps
      linear_combination e1 - eh
    have e1 := natEq (eq_add_of_le hyx)
    have e2 := natEq hyx
    have e3 := natEq (eq_add_of_le hvu)
    have e4 := natEq hvu
    have eh := natEq h
    apply deriveNat
    unfold ad
    ipra_simps
    linear_combination -e1 + e3 + e2 - e4 + eh

private theorem lower_32_bounded_160_false (X : PTm n)
    (hLow : Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower X one (num 32))
    (hUp : Γ ⊢[PRAAx] GaussianRationalMetric.bounded X one (num 160)) :
    Γ ⊢[PRAAx] Fm.bot := by
  have hE := raw_den_positive (Γ := Γ) X
  have h1 := lower_to_cleared X (rawGaussian X) (rawDen X) one (num 32)
    hE (Common.one_le_succ (num 31)) (raw_represents X) hLow
  have h2 := bounded_to_cleared X (rawGaussian X) (rawDen X) one (num 160)
    hE (Common.one_le_succ (num 159)) (raw_represents X) hUp
  have hE2 := AnalyticNumberTheory.PhiLower.le_mul_mono hE hE
  exact not_succ_le_self zero _ (by ipra_le 25 * sl h1 + sl h2 + 24 * sl hE2 + 23)

/-- Unconditional iPRA low-ordinate exclusion in `rootContext Γ n₀ y one` (`100 ≤ n₀`):
any crossed root `r` to the right of `1/2 + 1/(16 L)` satisfies `|Im r| > 1/16`, i.e.
`rawDen r < 16 * ad (imagPositive r) (imagNegative r)`. -/
theorem crossed_root_ordinate_gt_sixteenth (n₀ y : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) :
    let r := entry (Syn.shift (roots n₀ y one)) (var 0)
    rootContext Γ n₀ y one ⊢[PRAAx] lt (rawDen r) (num 16 * ad (imagPositive r) (imagNegative r)) := by
  let Δ := rootContext Γ n₀ y one
  let J := Syn.shift (reportJT one y)
  let L := Syn.shift (reportLT n₀)
  let H := succ J
  let S := Syn.shift (rectS n₀ y one)
  let X := Syn.shift (rectX n₀ y one)
  let U := Syn.shift (rectU n₀ y one)
  let r := entry (Syn.shift (roots n₀ y one)) (var 0)
  let d := rawDen r
  let a := rootAbscissa J r
  let j := rightVertexRow H r
  let z := centeredQuery J a d j (d * H) d
  let N := activeCutoff one J L
  let P' := activePhaseClock one J L + lowOrdinatePhaseClock N a d j (d * H) d
  let K' := activeWeightClock one J L d + lowOrdinateWeightClock N P' d
  have geom₀ := rect_geometry (Γ := Γ) n₀ y one hn₀ (le_refl one)
  have hS : Δ ⊢[PRAAx] le one S := by
    have h0 : Δ ⊢[PRAAx] _ := geom₀.andE₁.shift.wk.wk.wk
    simpa only [Δ, S, Fm.shift, Syn.shift, subst_le, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using h0
  have hU : Δ ⊢[PRAAx] le U (S * H) := by
    have h0 : Δ ⊢[PRAAx] _ := geom₀.andE₂.andE₂.shift.wk.wk.wk
    simpa only [Δ, S, U, H, J, Fm.shift, Syn.shift, subst_le,
      PTm.subst_mul, ConciseIPRA.PTm.subst_succ] using h0
  have hit₀ : Δ ⊢[PRAAx] crossingBit J S X U r ≐ one := Prf.hyp1
  have hi₀ : Δ ⊢[PRAAx] strictInterior J S X U r :=
    root_interior (Γ := Γ) n₀ y one hn₀ (le_refl one)
  have hlo : Δ ⊢[PRAAx] le d (two * a) := by
    have hlt : Δ ⊢[PRAAx] lt ((num 8 * L + one) * d) (num 16 * L * a) := Prf.hyp0
    ipra_cases (lt_or_le d (two * a)) as [ok, bad] with [hlt]
    · exact le_of_lt ok
    · refine .botE _ (not_succ_le_self zero _ ?_)
      ipra_le sl hlt + 8 * sl (zero_le L) * sl bad + sl (zero_le d)
  have hre : Δ ⊢[PRAAx] le (realNegative r) (realPositive J r) :=
    mul_le_cancel_at (Common.pos_of_one_le hS) (le_trans (le_add_left _ _) (le_of_lt hi₀.andE₁))
  have ex := eq_add_of_le hre
  have hlt_a : Δ ⊢[PRAAx] lt (realNegative r + a) (two * d + realNegative r) :=
    lt_congr ex (.eqRefl _) hi₀.andE₂.andE₁
  have hhi : Δ ⊢[PRAAx] le a (two * d) := by ipra_le sl hlt_a + 1
  have hbit := ((crossing_bit_iff (Γ := Δ) J S X U r).iffMp hit₀).andE₂.andE₂.andE₁
  have him : Δ ⊢[PRAAx] le (imagNegative r) (d * H + imagPositive r) :=
    mul_le_cancel_at (Common.pos_of_one_le hS)
      (le_trans hbit (le_congr (.eqRefl _)
        (by dsimp only [d, imagPositive]; ipra_ring) (add_le_add_right _ (mul_le_mul_right d hU))))
  have ej : Δ ⊢[PRAAx] j + imagNegative r ≐ d * H + imagPositive r :=
    (add_comm j _).eqTrans (eq_add_of_le him).eqSymm
  have hadEq : Δ ⊢[PRAAx] ad j (d * H) ≐ ad (imagPositive r) (imagNegative r) :=
    ad_shift_eq j (d * H) (imagPositive r) (imagNegative r) ej
  have hUp : Δ ⊢[PRAAx] GaussianRationalMetric.bounded
      (rawCorrected N one K' P' a d j (d * H) d (anchor J) z) one (num 160) :=
    rootContext_retimed_sample_bound n₀ y K' P' hn₀ (le_add_right _ _) (le_add_right _ _)
  ipra_cases (lt_or_le d (num 16 * ad (imagPositive r) (imagNegative r))) as [ok, bad]
  · exact ok
  · let Δ' := le (num 16 * ad (imagPositive r) (imagNegative r)) d :: Δ
    have hN : Δ' ⊢[PRAAx] le one N := Common.one_le_mul _ _ (le_refl one) (unit_positive _)
    have hd' : Δ' ⊢[PRAAx] le one d := raw_den_positive r
    have hgam : Δ' ⊢[PRAAx] le (num 16 * ad j (d * H)) d :=
      le_congr (congrMul (.eqRefl (num 16)) hadEq.wk.eqSymm) (.eqRefl d) bad
    have hz : Δ' ⊢[PRAAx] GaussianRationalHorner.qadd (PrincipalMeanFreePrefix.regularizingFactor (anchor J) z)
        GaussianRationalSyntheticDivision.qone ≐ RawCharacterWeightedPhaseAgreement.coordinate a d j (d * H) d :=
      chart_coordinate (anchor J) a d j (d * H) d z (anchor_positive J) (.eqRefl _)
    have hLow := rawCorrected_low_ordinate_lower N K' P' a d j (d * H) d (anchor J) z
      hN hd' hd' hlo.wk hhi.wk hgam (le_add_left _ _) (le_add_left _ _) hz
    exact .botE _ (lower_32_bounded_160_false _ hLow hUp.wk)

/-- Specialization of `crossed_root_ordinate_gt_sixteenth` to `unitContext` (`cutoff = t + 100`). -/
theorem unitContext_crossed_root_ordinate_gt_sixteenth (y : PTm 1) :
    let r := entry (Syn.shift (roots cutoff y one)) (var 0)
    rootContext unitContext cutoff y one ⊢[PRAAx]
      lt (rawDen r) (num 16 * ad (imagPositive r) (imagNegative r)) :=
  crossed_root_ordinate_gt_sixteenth (Γ := unitContext) cutoff y (le_add_left (num 100) (var 0))

/-- Unconditional phase-interval count lower bound in `unitContext` from `|Im r| > 1/16`. -/
theorem unitContext_phase_window_count (y : PTm 1) (Pπ Qπ L : PTm 2)
    (hP : rootContext unitContext cutoff y one ⊢[PRAAx] le one Pπ)
    (hQ : rootContext unitContext cutoff y one ⊢[PRAAx] le one Qπ) :
    let r := entry (Syn.shift (roots cutoff y one)) (var 0)
    let γ := ad (imagPositive r) (imagNegative r)
    rootContext unitContext cutoff y one ⊢[PRAAx]
      lt (L * Qπ) (num 16 * Pπ * (phaseIntervalCount (rawDen r) γ Pπ Qπ L + two)) :=
  phase_window_count_lower (rawDen _) (ad (imagPositive _) (imagNegative _)) Pπ Qπ L
    (raw_den_positive _) hP hQ (unitContext_crossed_root_ordinate_gt_sixteenth y)

#print axioms crossed_root_ordinate_gt_sixteenth
#print axioms unitContext_crossed_root_ordinate_gt_sixteenth
#print axioms unitContext_phase_window_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
