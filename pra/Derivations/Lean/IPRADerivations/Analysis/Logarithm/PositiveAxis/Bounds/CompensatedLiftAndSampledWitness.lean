import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicPowerCeiling
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmHarmonicFloor
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPowerReflection
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrescribedRate
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalWeightedCancellation
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalWeightedWitness

/-! # Compensated lifts, sampled witnesses, diagram balance, and powered jet ceilings

Extracts and generalizes the domain-independent rational-logarithm subsystem from
`GRH/Completion/` (`TerminalGainArchScaledJet.jet`, `TerminalRateJetReciprocal`,
`TerminalRateCompensatedLift`, `TerminalRateSampledLift`, `TerminalRateSampledCost`,
`TerminalRateSampledWitness`, `TerminalRateDiagramBalance`, and
`TerminalRateJetCeiling`) to arbitrary arity `n` with zero `GRH/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.CompensatedLiftAndSampledWitness

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicDyadic (harmonicLogNumerator)
open LeanProofs.IPRA.IntOrder (zabs zle_scale_cancel)
open GammaEulerMesh (factorial_positive)
open Products (fact)
open RationalLogarithmRate (change_scale harmonicCeiling harmonic_ceiling_power_le
  harmonicUpper power product under under_cancel_power under_congr under_nat_harmonic
  under_reciprocal_harmonic under_scaled weightedWitness weighted_ceiling
  weighted_ceiling_power weighted_witness_code)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Scaled harmonic jet and reciprocal jet bound
-- ============================================================================

/-- Scaled harmonic jet cost at mesh `M`, horizon `L`, level power `E`, period `V`. -/
def scaledJet (M L E V j : PTm n) : PTm n :=
  E * harmonicLogNumerator M (fact j) (fact L) + j * V

/-- Reciprocal jet product collecting factorials, level primes, discriminant, and denominator. -/
def jetProduct (b w u v E I D Q : PTm n) : PTm n :=
  let S := u * b + v * w
  pw (pw (fact b) u * pw (fact w) v) E * pw (I * Q) (E * S) * pw D S

/-- Signed logarithmic price of the reciprocal jet factor. -/
def jetPrice (M F E cp cn S J : PTm n) : ZT n :=
  ZT.ofNat M * (ZT.ofNat (E * S) * (ZT.ofNat (F + cp) - ZT.ofNat cn) - ZT.ofNat J) +
    ZT.ofNat (E * S * F)

/-- Reciprocal logarithmic bound for the jet weights at arbitrary arity `n`. -/
theorem under_jet_reciprocal (b w u v E I D P Q M L cp cn V : PTm n)
    (hm : Γ ⊢[PRAAx] le one M)
    (hi : Γ ⊢[PRAAx] le one I) (hd : Γ ⊢[PRAAx] le one D)
    (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le one Q)
    (fb : Γ ⊢[PRAAx] le (M * succ (fact b)) L) (fw : Γ ⊢[PRAAx] le (M * succ (fact w)) L)
    (fi : Γ ⊢[PRAAx] le (M * succ I) L) (fd : Γ ⊢[PRAAx] le (M * succ D) L)
    (fp : Γ ⊢[PRAAx] le (M * succ P) L) (fq : Γ ⊢[PRAAx] le (M * succ Q) L)
    (paid : Γ ⊢[PRAAx]
      E * cn + E * harmonicLogNumerator M P (fact L) + V ≐
        E * (fact L + cp) +
          (E * (harmonicLogNumerator M I (fact L) + harmonicLogNumerator M Q (fact L)) +
            harmonicLogNumerator M D (fact L))) :
    let S := u * b + v * w
    let J := u * scaledJet M L E V b + v * scaledJet M L E V w
    Γ ⊢[PRAAx] under (pw P (E * S)) (jetProduct b w u v E I D Q) (M * fact L)
      (jetPrice M (fact L) E cp cn S J) := by
  intro S J
  have hf := factorial_positive (Γ := Γ) L
  have ht := Common.one_le_mul _ _ hm hf
  have lower (a : PTm n) (ha : Γ ⊢[PRAAx] le one a) (fit : Γ ⊢[PRAAx] le (M * succ a) L) :
      Γ ⊢[PRAAx] under one a (M * fact L) (-ZT.ofNat (M * harmonicLogNumerator M a (fact L))) :=
    change_scale hf ht (under_reciprocal_harmonic ha hm fit) (by ipra_lc [harmonicLogNumerator])
  have upper : Γ ⊢[PRAAx] under P one (M * fact L)
      (ZT.ofNat (M * harmonicLogNumerator M P (fact L) + fact L)) :=
    under_nat_harmonic hp hm fp
  have rows := product ht (power u ht (lower _ (factorial_positive b) fb))
    (power v ht (lower _ (factorial_positive w) fw))
  have level := product ht (lower I hi fi) (lower Q hq fq)
  have den := product ht (product ht (power E ht rows) (power (E * S) ht level))
    (power S ht (lower D hd fd))
  have units : Γ ⊢[PRAAx] pw (pw one u * pw one v) E * pw (one * one) (E * S) * pw one S ≐ one := by
    have row := (congrMul (pw_base_one (Γ := Γ) u) (pw_base_one v)).eqTrans (one_mul _)
    have r := (congrAp2 powF (.eqRefl E) row).eqTrans (pw_base_one E)
    have l := (congrAp2 (Γ := Γ) powF (.eqRefl (E * S)) (one_mul one)).eqTrans (pw_base_one _)
    exact (congrMul ((congrMul r l).eqTrans (one_mul _)) (pw_base_one S)).eqTrans (one_mul _)
  refine under_congr ht ((congrMul (.eqRefl _) units).eqTrans (Common.mul_one_right _))
    ((congrMul (pw_base_one _) (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _) ?_
    (product ht (power (E * S) ht upper) den)
  ipra_lc [jetPrice, J, scaledJet, S, harmonicUpper] 𝔞 (M * S) * natEq paid

-- ============================================================================
-- Section 2: Compensated lift, sampled-center absorption, and cost scaling
-- ============================================================================

/-- Principal allowance keeping 108 units for the source and 1 unit for rounding. -/
def compensatedAllowance (X E F S cp cn k H γ W : PTm n) : ZT n :=
  ZT.ofNat H * (ZT.ofNat (num 108 * W + num 192 * k * γ) -
    ZT.ofNat (num 64 * X * k * E * S) * (ZT.ofNat (F + cp) - ZT.ofNat cn))

/-- Compensated weighted logarithm bound on `(A/B)^E * (U/V)^(H*k)`. -/
def compensatedLift (A B U V X E F S cp cn k H γ W : PTm n) : Fm PTm n :=
  under (pw A E * pw U (H * k)) (pw B E * pw V (H * k)) (num 64 * X * F)
    (compensatedAllowance X E F S cp cn k H γ W)

theorem cancel_compensated_charge (A B D P X E M F S cp cn k d v γ W J : PTm n)
    (ht : Γ ⊢[PRAAx] le one (M * F))
    (pad : Γ ⊢[PRAAx] le (num 384 * (X * E * F)) (D * (d * v) * W))
    (mesh : Γ ⊢[PRAAx] le (num 128 * (X * E * F) * k * S) (M * W))
    (h : Γ ⊢[PRAAx] zle
      (ZT.ofNat (num 64 * X * F * (M * F) * E) * (harmonicCeiling A B D D - ZT.ofNat (num 3)))
      (ZT.ofNat D * (ZT.ofNat (M * F) * compensatedAllowance X E F S cp cn k (d * v) γ W +
        ZT.ofNat (num 64 * X * F * (d * v * k)) * jetPrice M F E cp cn S J))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (num 64 * (X * E * F) * P) * harmonicCeiling A B D D)
      (ZT.ofNat (D * (d * P) * v) *
        (ZT.ofNat (num 109 * W + num 192 * k * γ) - ZT.ofNat (num 64 * k * (X * J)))) := by
  apply zle_scale_cancel (Common.one_le_two_mul _ ht)
  ipra_zle [compensatedAllowance, jetPrice]
    2 * 𝔞 P * zsl h + 𝔞 (M * F * P) * sl pad + 𝔞 (F * D * P * d * v) * sl mesh

theorem cancel_compensated (A B U V D P X E M F S cp cn k d v γ W J : PTm n)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hd : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] le one X)
    (hm : Γ ⊢[PRAAx] le one M) (hf : Γ ⊢[PRAAx] le one F)
    (pad : Γ ⊢[PRAAx] le (num 384 * (X * E * F)) (D * (d * v) * W))
    (mesh : Γ ⊢[PRAAx] le (num 128 * (X * E * F) * k * S) (M * W))
    (inv : Γ ⊢[PRAAx] under V U (M * F) (jetPrice M F E cp cn S J))
    (cap : Γ ⊢[PRAAx] compensatedLift A B U V X E F S cp cn k (d * v) γ W) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (num 64 * (X * E * F) * P) * harmonicCeiling A B D D)
      (ZT.ofNat (D * (d * P) * v) *
        (ZT.ofNat (num 109 * W + num 192 * k * γ) - ZT.ofNat (num 64 * k * (X * J)))) := by
  have hn := Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_succ (num 63)) hx) hf
  have ht := Common.one_le_mul _ _ hm hf
  have h := weighted_ceiling E (d * v * k) hd hn ht ha hb cap inv
  exact cancel_compensated_charge A B D P X E M F S cp cn k d v γ W J ht pad mesh h

/-- Sampled allowance reserving 107 units for the source at an independent denominator `G`. -/
def sampleAllowance (X E F S G k H γ W : PTm n) (c : ZT n) : ZT n :=
  ZT.ofNat H * (ZT.ofNat (G * (num 107 * W + num 192 * k * γ)) -
    ZT.ofNat (num 64 * X * k * E * S * F) * (ZT.ofNat G + c))

/-- Sampled weighted logarithm bound at center denominator `G`. -/
def sampledLift (A B U V X E F S G k H γ W : PTm n) (c : ZT n) : Fm PTm n :=
  under (pw A E * pw U (H * k)) (pw B E * pw V (H * k)) (G * (num 64 * X * F))
    (sampleAllowance X E F S G k H γ W c)

theorem absorb_sampled_center (X E F S G k H γ W cp cn p r T : PTm n) (c j : ZT n)
    (hr : Γ ⊢[PRAAx] le one r) (hp : Γ ⊢[PRAAx] le r p)
    (room : Γ ⊢[PRAAx] le (num 128 * (X * E * F) * k * S) (r * W))
    (center : Γ ⊢[PRAAx] zle (ZT.ofNat (r * G) * (ZT.ofNat cp - ZT.ofNat cn))
      (ZT.ofNat (r * F) * c + ZT.ofNat (F * G))) :
    let N := num 64 * X * F
    Γ ⊢[PRAAx] zle
      (ZT.ofNat (T * p) * sampleAllowance X E F S G k H γ W c +
        ZT.ofNat (G * N * (H * k)) * (ZT.ofNat p * j + ZT.ofNat (E * S) * ZT.ofNat T))
      (ZT.ofNat (G * p) *
        (ZT.ofNat T * compensatedAllowance X E F S cp cn k H γ W + ZT.ofNat (N * (H * k)) * j)) := by
  intro N
  apply zle_scale_cancel hr
  ipra_zle [sampleAllowance, compensatedAllowance, N]
    64 * 𝔞 (T * H * p * X * k * E * S) * zsl center + 𝔞 (T * H * p * G) * sl room +
      64 * 𝔞 (T * H * G * X * F * k * E * S) * sl hp

theorem cancel_sampled_lift (A B U V D P X E M F S cp cn k d v γ W J G p r : PTm n) (c : ZT n)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hd : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] le one X)
    (hf : Γ ⊢[PRAAx] le one F) (hg : Γ ⊢[PRAAx] le one G)
    (hr : Γ ⊢[PRAAx] le one r) (hp : Γ ⊢[PRAAx] le r p) (hm : Γ ⊢[PRAAx] le r M)
    (pad : Γ ⊢[PRAAx] le (num 384 * (X * E * F)) (D * (d * v) * W))
    (room : Γ ⊢[PRAAx] le (num 128 * (X * E * F) * k * S) (r * W))
    (center : Γ ⊢[PRAAx] zle (ZT.ofNat (r * G) * (ZT.ofNat cp - ZT.ofNat cn))
      (ZT.ofNat (r * F) * c + ZT.ofNat (F * G)))
    (inv : Γ ⊢[PRAAx] under (pw V p) (pw U p) (M * F)
      (ZT.ofNat p * jetPrice M F E cp cn S J + ZT.ofNat (E * S) * ZT.ofNat (M * F)))
    (cap : Γ ⊢[PRAAx] sampledLift A B U V X E F S G k (d * v) γ W c) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (num 64 * (X * E * F) * P) * harmonicCeiling A B D D)
      (ZT.ofNat (D * (d * P) * v) *
        (ZT.ofNat (num 109 * W + num 192 * k * γ) - ZT.ofNat (num 64 * k * (X * J)))) := by
  have hn := Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_succ (num 63)) hx) hf
  have ht := Common.one_le_mul _ _ (le_trans hr hm) hf
  have h := weighted_ceiling_power E (d * v * k) p hd (Common.one_le_mul _ _ hg hn) ht ha hb cap inv
  have fit := absorb_sampled_center X E F S G k (d * v) γ W cp cn p r (M * F) c
    (jetPrice M F E cp cn S J) hr hp room center
  refine cancel_compensated_charge A B D P X E M F S cp cn k d v γ W J ht pad
    (le_trans room (mul_le_mul_right W hm)) ?_
  apply zle_scale_cancel (Common.one_le_mul _ _ hg (le_trans hr hp))
  ipra_zle zsl h + 𝔞 D * zsl fit

/-- Signed charge for a sampled cost at source ratio `Q / R` and center `c / G`. -/
def sampleCharge (E S G k H Q R : PTm n) (c : ZT n) : ZT n :=
  ZT.ofNat (H * E) * (ZT.ofNat (G * Q) - ZT.ofNat (num 64 * k * S * R) * (ZT.ofNat G + c))

/-- Weighted logarithm bound at scale `G * (64 * R)` with charge `sampleCharge`. -/
def sampledCost (A B U V E S G k H Q R : PTm n) (c : ZT n) : Fm PTm n :=
  under (pw A E * pw U (H * k)) (pw B E * pw V (H * k)) (G * (num 64 * R))
    (sampleCharge E S G k H Q R c)

theorem sampled_of_cost (A B U V X E F S G k H γ W Q R : PTm n) (c : ZT n)
    (hx : Γ ⊢[PRAAx] le one X) (hf : Γ ⊢[PRAAx] le one F)
    (hg : Γ ⊢[PRAAx] le one G) (hr : Γ ⊢[PRAAx] le one R)
    (fit : Γ ⊢[PRAAx] le (X * E * F * Q) (R * (num 107 * W + num 192 * k * γ)))
    (cap : Γ ⊢[PRAAx] sampledCost A B U V E S G k H Q R c) :
    Γ ⊢[PRAAx] sampledLift A B U V X E F S G k H γ W c := by
  have pos := Common.one_le_succ (Γ := Γ) (num 63)
  have left := Common.one_le_mul _ _ hg (Common.one_le_mul _ _ pos hr)
  have right := Common.one_le_mul _ _ hg (Common.one_le_mul _ _ (Common.one_le_mul _ _ pos hx) hf)
  refine under_scaled left right cap ?_
  ipra_zle [sampleAllowance, sampleCharge] 64 * 𝔞 (H * G * G) * sl fit

-- ============================================================================
-- Section 3: Sampled witness, diagram balance, and powered jet ceiling
-- ============================================================================

/-- Signed lift order matching `OrdinaryInvolutionBounded.liftOrder`. -/
def sampledLiftOrder (U V E S G k H Q R : PTm n) (c : ZT n) : ZT n :=
  let K := G * (num 64 * R)
  harmonicCeiling (pw U (H * k)) (pw V (H * k)) K K - sampleCharge E S G k H Q R c

/-- Rational witness realizing `sampledCost` and its reciprocal bound with 4 units of loss. -/
def sampledWitness (U V E S G k H Q R : PTm n) (c : ZT n) : PTm n :=
  weightedWitness E (G * (num 64 * R)) (pw U (H * k)) (pw V (H * k)) (sampleCharge E S G k H Q R c)

theorem sampled_witness_bounds (U V E S G k H Q R : PTm n) (c : ZT n)
    (hu : Γ ⊢[PRAAx] le one U) (hv : Γ ⊢[PRAAx] le one V) (he : Γ ⊢[PRAAx] le one E)
    (hg : Γ ⊢[PRAAx] le one G) (hr : Γ ⊢[PRAAx] le one R) :
    let y := sampledWitness U V E S G k H Q R c
    let A := zabs (numeratorOf y)
    let B := denominatorOf y
    Γ ⊢[PRAAx] sampledCost A B U V E S G k H Q R c ⋏
      under (pw B E * pw V (H * k)) (pw A E * pw U (H * k)) (G * (num 64 * R))
        (ZT.ofNat (num 4) - sampleCharge E S G k H Q R c) := by
  intro y A B
  have hd := Common.one_le_mul _ _ hg (Common.one_le_mul _ _ (Common.one_le_succ (num 63)) hr)
  exact weighted_witness_code (sampleCharge E S G k H Q R c) he hd
    (pw_one_le hu (H * k)) (pw_one_le hv (H * k))

/-- Price of replacing a short column by a compensated quotient at mesh `(M, F)`. -/
def diagramPrice (M F R_diag E S n_cnt h d P cp cn : PTm n) : ZT n :=
  ZT.ofNat M * (ZT.ofNat (R_diag + E * h * P) - ZT.ofNat (E * d * P) -
    ZT.ofNat (E * S) * (ZT.ofNat (F + cp) - ZT.ofNat cn)) +
    ZT.ofNat (F * ((two * E + one) * S + E * n_cnt + E * h))

/-- Charge on the compensated factor `u^E * Y / (v^E * U)` at denominator `G`. -/
def diagramCharge (E S G O X : PTm n) (C : ZT n) : ZT n :=
  ZT.ofNat E * (ZT.ofNat S * (ZT.ofNat G + C) + ZT.ofNat (G * (O + X)))

/-- Residual price after deducting the cyclic source debit. -/
def diagramResidual (R_diag E O debit f a A F X : PTm n) : ZT n :=
  ZT.ofNat (R_diag + E * (O + num 6 * f * a * A) + E * F * X) - ZT.ofNat debit

/-- Compensated quotient bound matching `TerminalRateDiagramBalance.corrected`. -/
def diagramCorrected (u v U Y E S G O X : PTm n) (C : ZT n) : Fm PTm n :=
  under (pw u E * Y) (pw v E * U) G (diagramCharge E S G O X C)

theorem diagram_balance (M F R_diag E S n_cnt h d P cp cn r G O X f a A : PTm n) (C : ZT n)
    (he : Γ ⊢[PRAAx] le one E) (hr : Γ ⊢[PRAAx] le one r)
    (mesh : Γ ⊢[PRAAx] le r M) (logs : Γ ⊢[PRAAx] le F A)
    (lengths : Γ ⊢[PRAAx] le S (r * f * a)) (count : Γ ⊢[PRAAx] le n_cnt (f * a))
    (level : Γ ⊢[PRAAx] le h (f * a))
    (center : Γ ⊢[PRAAx] zle (ZT.ofNat (r * F) * C)
      (ZT.ofNat (r * G) * (ZT.ofNat cp - ZT.ofNat cn) + ZT.ofNat (F * G))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (M * F) * diagramCharge E S G O X C +
      ZT.ofNat G * diagramPrice M F R_diag E S n_cnt h d P cp cn)
      (ZT.ofNat (M * G) * diagramResidual R_diag E (F * O + h * P) (E * d * P) f a A F X) := by
  have terms : Γ ⊢[PRAAx] le ((two * E + one) * S + E * n_cnt + E * h) (num 5 * E * f * a * M) := by
    have hs := le_trans lengths (mul_le_mul_right a (mul_le_mul_right f mesh))
    ipra_le 3 * 𝔞 E * sl hs + 𝔞 S * sl he + 𝔞 E * sl count + 𝔞 E * sl level +
      2 * 𝔞 (E * f * a) * sl (le_trans hr mesh)
  apply zle_scale_cancel hr
  unfold diagramPrice diagramCharge diagramResidual
  refine zle_of_comb (𝔞 (r * G * F) * sl terms + 𝔞 (M * E * S) * zsl center +
    𝔞 (M * G * F * E) * sl lengths + 6 * 𝔞 (M * G * E * r * f * a) * sl logs) ?_ (by znn)
  ipra_norm [two, sl_def, zsl_def]
  ring

theorem under_of_diagram_corrected
    (u v U Y M F R_diag E S n_cnt h d P cp cn r G O X f a A : PTm n) (C : ZT n)
    (he : Γ ⊢[PRAAx] le one E) (hr : Γ ⊢[PRAAx] le one r)
    (hf : Γ ⊢[PRAAx] le one F) (hg : Γ ⊢[PRAAx] le one G)
    (mesh : Γ ⊢[PRAAx] le r M) (logs : Γ ⊢[PRAAx] le F A)
    (lengths : Γ ⊢[PRAAx] le S (r * f * a)) (count : Γ ⊢[PRAAx] le n_cnt (f * a))
    (level : Γ ⊢[PRAAx] le h (f * a))
    (center : Γ ⊢[PRAAx] zle (ZT.ofNat (r * F) * C)
      (ZT.ofNat (r * G) * (ZT.ofNat cp - ZT.ofNat cn) + ZT.ofNat (F * G)))
    (paid : Γ ⊢[PRAAx] under U Y (M * F) (diagramPrice M F R_diag E S n_cnt h d P cp cn))
    (cap : Γ ⊢[PRAAx] diagramCorrected u v U Y E S G O X C) :
    Γ ⊢[PRAAx] under u v (E * F) (diagramResidual R_diag E (F * O + h * P) (E * d * P) f a A F X) := by
  have fit := diagram_balance M F R_diag E S n_cnt h d P cp cn r G O X f a A C
    he hr mesh logs lengths count level center
  refine under_cancel_power E he hg (Common.one_le_mul _ _ (le_trans hr mesh) hf)
    (Common.one_le_mul _ _ he hf) cap paid ?_
  ipra_zle 𝔞 (E * F) * zsl fit

/-- Subtracting the sampled center from a powered jet price yields the upper bound on
`sampledLiftOrder` required by Gram-price cancellation (arbitrary arity `n`). -/
theorem sampledLiftOrder_upper (U V M F E S f J cp cn k H G Q R r_prec X : PTm n) (c : ZT n)
    (hf : Γ ⊢[PRAAx] le one F) (he : Γ ⊢[PRAAx] le one E)
    (hg : Γ ⊢[PRAAx] le one G) (hR : Γ ⊢[PRAAx] le one R)
    (hr : Γ ⊢[PRAAx] le one r_prec) (rank : Γ ⊢[PRAAx] le k r_prec)
    (mesh : Γ ⊢[PRAAx] le r_prec M) (size : Γ ⊢[PRAAx] le S X)
    (count : Γ ⊢[PRAAx] le f X)
    (center : Γ ⊢[PRAAx] zle (ZT.ofNat (r_prec * F) * c)
      (ZT.ofNat (r_prec * G) * (ZT.ofNat cp - ZT.ofNat cn) + ZT.ofNat (F * G)))
    (direct : Γ ⊢[PRAAx] under U V (M * F) (diagramPrice M F J E S f zero zero zero cp cn)) :
    let K := G * (num 64 * R)
    let rounded := sampledLiftOrder U V E S G k H Q R c
    Γ ⊢[PRAAx] zle (ZT.ofNat F * (rounded + ZT.ofNat one + ZT.ofNat (H * E * G * Q)))
      (ZT.ofNat (K * H * k * J + F * (num 5 * H * K * E * X + num 4))) := by
  intro K rounded
  have hm := le_trans hr mesh
  have hk : Γ ⊢[PRAAx] le one K :=
    Common.one_le_mul _ _ hg (Common.one_le_mul _ _ (Common.one_le_succ (num 63)) hR)
  have cap := harmonic_ceiling_power_le (H * k) (Common.one_le_mul _ _ hm hf) hk direct
  have bound : Γ ⊢[PRAAx] le ((two * E + one) * S + E * f) (num 4 * E * X) := by
    ipra_le 3 * 𝔞 E * sl size + 𝔞 S * sl he + 𝔞 E * sl count
  have row := Common.mul_le_mul (le_trans rank mesh) bound
  have offset := Common.mul_le_mul rank size
  apply zle_scale_cancel (Common.one_le_mul _ _ hm hr)
  ipra_zle [rounded, sampledLiftOrder, K, diagramPrice, sampleCharge]
    𝔞 r_prec * zsl cap + 𝔞 (M * H * E * k * S * num 64 * R) * zsl center +
      𝔞 (r_prec * F * K * H) * sl row + 𝔞 (M * F * K * H * E) * sl offset

#print axioms under_jet_reciprocal
#print axioms cancel_compensated_charge
#print axioms cancel_compensated
#print axioms absorb_sampled_center
#print axioms cancel_sampled_lift
#print axioms sampled_of_cost
#print axioms sampled_witness_bounds
#print axioms diagram_balance
#print axioms under_of_diagram_corrected
#print axioms sampledLiftOrder_upper

end LeanProofs.IPRA.Analysis.CompensatedLiftAndSampledWitness
