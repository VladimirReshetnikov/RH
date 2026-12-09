import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalScalarReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderNearPowerBound

/-!
# The one-sided transfer from the scalar inequality with the constant eleven

`PrimeRemainderOneSidedTransfer.near_remainder_of_terminal_volumes` uses the terminal comparison
(rank fraction, rounding reserve, the two volume rows) only through
`TerminalSignedComparison.main_inequality_from_original_rank`, whose conclusion is the scalar inequality
`T ≤ W + 11·U` between the cleared near/far amounts `T`, `W` and the loss unit `U`. Everything after
that line (the far cancellation `near_remainder_of_selected_far`, the window error, the rank payment,
the power bound) reads only this inequality and the constant `11` it carries in `H = 11·φ(q)·c·logB⁴`.
So the constant eleven suffices for the SAME conclusions, with no change of exponent or constant.

This module restates the first four links of the cofinal chain with the hypothesis `T ≤ W + 11·U`
(`scalarRow11`) in place of `terminalComparisons`, for arbitrary terms in an arbitrary context:

* `eleven_of_ten`: `T ≤ W + 10·U` gives `T ≤ W + 11·U`;
* `near_remainder_of_scalar11`: the conclusion of `near_remainder_of_terminal_volumes` from the far
  bound and `T ≤ W + 11·U` (no rank, dimension, level, volume, gain or rounding arguments);
* `paired_near_bound11`: the conclusion of `PrimeRemainderPairedNearBound.paired_near_bound`;
* `paired_rank_bound11`: the conclusion of `PrimeRemainderPairedRankBound.paired_rank_bound`;
* `paired_near_power_bound11`: the conclusion of `PrimeRemainderNearPowerBound.paired_near_power_bound`.

The hypotheses `1 ≤ r ≤ dim` and `5 ≤ level` of the originals fed only the terminal comparison and are
dropped.

Not proved here: the scalar inequality `scalarRow11` itself; it is the hypothesis `scalar` of every
theorem, together with the guards of the originals (sources, scale floor, place ratio, rank cap,
tolerance, logarithm bounds), which are unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScalarElevenTransfer

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeMoment (Data)
open PrimeRemainderAdmissibleRanks (admissible_rank_bounds nearRank place_ratio_payment)
open PrimeRemainderCenterName (source)
open PrimeRemainderHarmonicBound (SmoothingData remainderDen remainderNeg remainderPos)
open PrimeRemainderNearPowerBound (polynomial_loss positive_gap_power)
open PrimeRemainderNearScalePayment (rank_scaled_remainder window_error_le_one_rank)
open PrimeRemainderOneSidedTransfer (near_remainder_of_selected_far)
open PrimeRemainderPairScale (pairScaleFloor pair_scale_guards)
open PrimeRemainderPairedIntegerWindow (paired_integer_window)
open PrimeRemainderPairedNearBound (nearSource selectedCutoff)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open PrimeRemainderWindowIntegerSmoothing (atCutoff)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalScalarReduction (leftAmount lossUnit rightAmount)

/-- `T ≤ W + 10·U` gives `T ≤ W + 11·U`. -/
theorem eleven_of_ten {k : ℕ} {Δ : List (Fm PTm k)} (T W U : PTm k)
    (h : Δ ⊢[PRAAx] le T (W+num 10*U)) : Δ ⊢[PRAAx] le T (W+num 11*U) :=
  le_trans h (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (W+num 10*U) U))

/-- The scalar inequality `T ≤ W + 11·U` between the cleared amounts of `TerminalScalarReduction`. -/
def scalarRow11 (s : Inputs) (u c n m logB logDen : PTm 1) : Fm PTm 1 :=
  le (leftAmount s u c n m logDen) (rightAmount s u c n m logDen+num 11*lossUnit s u c n logB)

/-- **The one-sided transfer from `T ≤ W + 11·U`.** The conclusion of
`near_remainder_of_terminal_volumes`, with the terminal comparison replaced by the inequality that
`main_inequality_from_original_rank` derives from it. -/
theorem near_remainder_of_scalar11 {v : ℕ} {Δ : List (Fm PTm v)} (near : SmoothingData) (f g : Data)
    (x N cp cn U V B m logB logDen : PTm v)
    (hN : Δ ⊢[PRAAx] le one N)
    (hU : Δ ⊢[PRAAx] le one U)
    (hqf : Δ ⊢[PRAAx] le one (scalarAt f.arithmetic.modulus x))
    (hqg : Δ ⊢[PRAAx] le one (scalarAt g.arithmetic.modulus x))
    (far :
      let y := pairT N x
      let df := atCutoff f.arithmetic
      let dg := atCutoff g.arithmetic
      let F := remainderDen df y
      let G := remainderDen dg y
      let P := remainderPos df y (scalarAt f.centerNeg x)
      let M := remainderNeg df y (scalarAt f.centerPos x)
      let R := remainderPos dg y (scalarAt g.centerNeg x)
      let S := remainderNeg dg y (scalarAt g.centerPos x)
      Δ ⊢[PRAAx] le (B*(U*G*P+V*F*S)) (B*(U*G*M+V*F*R)+(num 3*U+two*V)*F*G))
    (comparison :
      let y := pairT N x
      let df := atCutoff f.arithmetic
      let dg := atCutoff g.arithmetic
      let F := remainderDen df y
      let G := remainderDen dg y
      let P := remainderPos df y (scalarAt f.centerNeg x)
      let M := remainderNeg df y (scalarAt f.centerPos x)
      let R := remainderPos dg y (scalarAt g.centerNeg x)
      let S := remainderNeg dg y (scalarAt g.centerPos x)
      let D := remainderDen near x
      let J := U*(m*pw logDen (num 4))
      let t := J*(U*F*G*remainderPos near x cn+D*(U*G*M+V*F*R))
      let s := J*(U*F*G*remainderNeg near x cp+D*(U*G*P+V*F*S))
      let loss := (phi (scalarAt near.modulus x)*V*pw logB (num 4))*(D*U*F*G)
      Δ ⊢[PRAAx] le t (s+num 11*loss)) :
    let D := remainderDen near x
    let A := remainderPos near x cn
    let C := remainderNeg near x cp
    let J := m*pw logDen (num 4)
    let H := num 11*phi (scalarAt near.modulus x)*V*pw logB (num 4)
    Δ ⊢[PRAAx] le (B*J*U*A)
      (B*J*U*C+D*(B*H+J*(num 3*U+two*V))) := by
  intro D A C J H
  have nearBound := near_remainder_of_selected_far near f g x N cp cn U V B H (U*J) hN hqf hqg far
    (le_congr (.eqRefl _) (by unfold H J; ipra_ring) comparison)
  exact Common.mul_cancel_le hU (le_congr (by ipra_ring) (by ipra_ring) nearBound)

variable {Γ : List (Fm PTm 1)}

private theorem scalar_variable (f : PTm 1) :
    scalarAt f (var 0) = f := by
  have η : (fun _ : Fin 1 => (var 0 : PTm 1)) = var := by
    funext i
    fin_cases i
    rfl
  simp only [scalarAt, η, Syn.subst_id]

/-- **`paired_near_bound` from `T ≤ W + 11·U`** at the selected far cutoff of the paired window. -/
theorem paired_near_bound11 (s : Inputs) (u c n m logB logDen : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (scale : Γ ⊢[PRAAx] le
      (PrimeRemainderPairScale.pairScaleFloor s.leftModulus s.rightModulus s.twist s.length s.exponent)
      s.geometry.scale)
    (hu : Γ ⊢[PRAAx] le one u)
    (place : Γ ⊢[PRAAx] le (c*s.leftModulus) (u*pw s.geometry.scale (num 12)))
    (scalar : Γ ⊢[PRAAx] scalarRow11 s u c n m logB logDen) :
    let x : PTm 1 := var 0
    let f := originalSource s s.leftModulus
    let near := nearSource s n
    let cp := scalarAt f.centerPos x
    let cn := scalarAt f.centerNeg x
    let B := pw s.geometry.scale s.exponent
    let D := remainderDen near x
    let J := m*pw logDen (num 4)
    let H := num 11*phi (scalarAt near.modulus x)*c*pw logB (num 4)
    Γ ⊢[PRAAx] le (B*J*u*remainderPos near x cn)
      (B*J*u*remainderNeg near x cp+D*(B*H+J*(num 3*u+two*c))) := by
  intro x f near cp cn B D J H
  let N := selectedCutoff s u c
  let g := originalSource s s.rightModulus
  have window := paired_integer_window s u c srcF srcG scale hu place
  have positive : Γ ⊢[PRAAx] le one N :=
    le_trans (pw_one_le Common.one_le_two _) window.andE₁.andE₁
  have qf : Γ ⊢[PRAAx] le one (scalarAt f.arithmetic.modulus x) := by
    simp only [x, scalar_variable]
    exact srcF.andE₁
  have qg : Γ ⊢[PRAAx] le one (scalarAt g.arithmetic.modulus x) := by
    simp only [x, scalar_variable]
    exact srcG.andE₁
  exact near_remainder_of_scalar11 near f g x N cp cn u c B m logB logDen positive hu qf qg
    window.andE₂ scalar

/-- **`paired_rank_bound` from `T ≤ W + 11·U`.** -/
theorem paired_rank_bound11 (s : Inputs)
    (u c n m a₀ k logB logDen : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (scale : Γ ⊢[PRAAx] le
      (pairScaleFloor s.leftModulus s.rightModulus s.twist s.length s.exponent) s.geometry.scale)
    (hu : Γ ⊢[PRAAx] le one u)
    (smallScale : Γ ⊢[PRAAx] le a₀ s.geometry.scale)
    (smallPlaces : Γ ⊢[PRAAx] le c (u*pw a₀ (num 6)))
    (modulus : Γ ⊢[PRAAx] le s.leftModulus (pw s.geometry.scale (num 6)))
    (rank : Γ ⊢[PRAAx] le m (pw s.geometry.scale k))
    (tolerance : Γ ⊢[PRAAx] le (num 13+k) s.exponent)
    (logPositive : Γ ⊢[PRAAx] le one logDen)
    (logBound : Γ ⊢[PRAAx] le logB (pw s.geometry.scale (num 25)*logDen))
    (scalar : Γ ⊢[PRAAx] scalarRow11 s u c n m logB logDen) :
    let x : PTm 1 := var 0
    let a := s.geometry.scale
    let f := originalSource s s.leftModulus
    let near := nearSource s n
    let cp := scalarAt f.centerPos x
    let cn := scalarAt f.centerNeg x
    let D := remainderDen near x
    let K := num 11*phi (scalarAt near.modulus x)*pw a (num 6)*pw (pw a (num 25)) (num 4)+one
    Γ ⊢[PRAAx] le (m*remainderPos near x cn) (m*remainderNeg near x cp+D*K) := by
  intro x a f near cp cn D K
  have floor := (pair_scale_guards s.leftModulus s.rightModulus s.twist s.length s.exponent a scale).andE₁
  have h5 : Γ ⊢[PRAAx] le (num 5) a := le_trans
    (le_of_eq_add (d := s.exponent+num 3) (by ipra_ring)) floor
  have h1 := le_trans (Common.one_le_succ (num 4)) h5
  have hRatio := le_trans smallPlaces (mul_le_mul_left u (pw_le_pw (num 6) smallScale))
  have hRatioWide : Γ ⊢[PRAAx] le c (u*pw a (num 12)) := le_trans hRatio
    (mul_le_mul_left u (pw_le_pw_exp h1 (le_of_eq_add (d := num 6) (by ipra_ring))))
  have farError := window_error_le_one_rank a s.exponent m k u c h5 rank hRatioWide tolerance
  have hPlace := place_ratio_payment a a₀ u c s.leftModulus smallScale smallPlaces modulus
  have bound := paired_near_bound11 s u c n m logB logDen srcF srcG scale hu hPlace scalar
  exact rank_scaled_remainder (scalarAt near.modulus x) m logB logDen (pw a (num 6)) (pw a (num 25))
    (pw a s.exponent) u c D (remainderPos near x cn) (remainderNeg near x cp)
    (pw_one_le h1 _) hu logPositive hRatio logBound farError bound

/-- **`paired_near_power_bound` from `T ≤ W + 11·U`**: the near power bound
`n^t · E^(2t) ≤ D^(2t) · n` with the same exponent `t` as the original. -/
theorem paired_near_power_bound11 (s : Inputs)
    (u c n a₀ k t logB logDen : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (scale : Γ ⊢[PRAAx] le
      (pairScaleFloor s.leftModulus s.rightModulus s.twist s.length s.exponent) s.geometry.scale)
    (scaleRange : Γ ⊢[PRAAx] le (pw s.geometry.scale k) n ⋏ lt n (pw s.geometry.scale (succ k)))
    (scaleLoss : Γ ⊢[PRAAx] le (num 11*phi s.leftModulus+one) s.geometry.scale)
    (power : Γ ⊢[PRAAx] le (num 214*t) k)
    (hu : Γ ⊢[PRAAx] le one u)
    (smallScale : Γ ⊢[PRAAx] le a₀ s.geometry.scale)
    (smallPlaces : Γ ⊢[PRAAx] le c (u*pw a₀ (num 6)))
    (modulus : Γ ⊢[PRAAx] le s.leftModulus (pw s.geometry.scale (num 6)))
    (tolerance : Γ ⊢[PRAAx] le (num 13+(k+two)) s.exponent)
    (logPositive : Γ ⊢[PRAAx] le one logDen)
    (logBound : Γ ⊢[PRAAx] le logB (pw s.geometry.scale (num 25)*logDen))
    (scalar : Γ ⊢[PRAAx] scalarRow11 s u c n (nearRank n) logB logDen) :
    let x : PTm 1 := var 0
    let f := originalSource s s.leftModulus
    let near := nearSource s n
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x)) (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) := by
  intro x f near D E
  let a := s.geometry.scale
  let m := nearRank n
  let A := remainderPos near x (scalarAt f.centerNeg x)
  let C := remainderNeg near x (scalarAt f.centerPos x)
  let q := scalarAt near.modulus x
  let K := num 11*phi q*pw a (num 6)*pw (pw a (num 25)) (num 4)+one
  have floor := (pair_scale_guards s.leftModulus s.rightModulus s.twist s.length s.exponent a scale).andE₁
  have h4 : Γ ⊢[PRAAx] le (num 4) a := le_trans
    (le_of_eq_add (d := s.exponent+num 4) (by ipra_ring)) floor
  have ha := le_trans (Common.one_le_succ (num 3)) h4
  have hn := le_trans (pw_one_le ha k) scaleRange.andE₁
  have hm : Γ ⊢[PRAAx] le one m := pw_one_le Common.one_le_two _
  have ranks := admissible_rank_bounds n hn
  have square : Γ ⊢[PRAAx] le n (pw m two) :=
    le_congr (.eqRefl _) (Common.pw_two m).eqSymm ranks.andE₁
  have rankCap : Γ ⊢[PRAAx] le m (pw a (k+two)) := by
    have mSquare : Γ ⊢[PRAAx] le m (m*m) :=
      le_congr (Common.mul_one_right m) (.eqRefl _) (mul_le_mul_left m hm)
    have first := le_trans mSquare ranks.andE₂.andE₁
    have second := Common.mul_le_mul h4 (le_of_lt scaleRange.andE₂)
    have read : Γ ⊢[PRAAx] a*pw a (succ k) ≐ pw a (k+two) :=
      (mul_comm a _).eqTrans ((pw_succ a (succ k)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl a)))
    exact le_trans first (le_congr (.eqRefl _) read second)
  have qRead : q = s.leftModulus := by
    change scalarAt s.leftModulus (var 0) = s.leftModulus
    exact scalar_variable s.leftModulus
  have hLoss : Γ ⊢[PRAAx] le K (pw a (num 107)) :=
    polynomial_loss a q ha (qRead.symm ▸ scaleLoss)
  have hPower : Γ ⊢[PRAAx] le (two*num 107*t) k :=
    le_congr (by ipra_ring) (.eqRefl _) power
  have bound := paired_rank_bound11 s u c n m a₀ (k+two) logB logDen
    srcF srcG scale hu smallScale smallPlaces modulus rankCap tolerance logPositive logBound scalar
  exact positive_gap_power n m A C D K a k (num 107) t ha scaleRange.andE₁ square hLoss hPower bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ScalarElevenTransfer
