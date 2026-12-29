import IPRADerivations.Analysis.FiniteOperations.PeriodicGrids.Observations.GaussianSignedObservationComparison
import IPRADerivations.Analysis.Integration.Quadrature.PoweredPiBracketBounds
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.CompensatedLiftAndSampledWitness
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.DirectJetAndFrameColumnBounds
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicCancellation
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicWeightRounding
import IPRADerivations.Foundations.CubicQuotientBounds

/-! # Rounded-center transport, cubic Hecke margins, and complete harmonic volume tests

Extracts and generalizes the domain-independent volume-margin infrastructure
from `GRH/Completion/` (`TerminalCenteredMesh.{centreAt, centre_at}`,
`TerminalRateJetCenter.{transport, at_sample}`, `TerminalRateHeckeBudget`,
`TerminalRateHeckeCubicMargin`, `TerminalRateJetMargin`,
`OrdinaryQueryCompensatedVolume`, `OrdinaryQuerySampledVolume`,
`OrdinaryQuerySourceVolume`, and `OrdinaryQuerySourceLift`) to arbitrary arity
`n` strictly outside `GRH/` with zero `GRH/` imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.SampledVolumeAndCubicHeckeMargins

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.CubicLogarithmBudget
  (paid_on_mesh sourceCost sourceScale)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicDyadic (harmonicLogNumerator)
open LeanProofs.IPRA.Foundations.CubicQuotient (gap upper weighted_gap)
open LeanProofs.IPRA.Foundations.StrictBinaryLength
  (strictBinaryLength strictBinaryLength_positive)
open LeanProofs.IPRA.IntOrder (zabs zle_scale_cancel)
open CompensatedLiftAndSampledWitness
  (cancel_sampled_lift sampledCost sampledLift sampledLiftOrder
   sampledWitness sampled_of_cost sampled_witness_bounds scaledJet)
open DirectJetAndFrameColumnBounds
  (directJetDenominator directJetNumerator direct_sampledLiftOrder_gram_upper)
open GammaEulerMesh (factorial_positive)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalMetric (distanceBounded)
open GaussianSignedObservationComparison (signed)
open GaussianSignedObservationGrid (rounded)
open PoweredPiBracketBounds
  (denominator numerator piDen piNum precision under_directJet_and_reciprocal_at_pi_sample)
open Products (fact)
open RationalLogarithmRate (harmonicCeiling under under_harmonic_ceiling)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (denominatorOf numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Factorial-center transport and two-sided rounded-center comparison
-- ============================================================================

/-- Rescale a center numerator from denominator `H!` to `L!` (`H ≤ L`). -/
def centreAt (H L c : PTm n) : PTm n := quo (fact L) (fact H) * c

theorem centre_at_eq (H L c : PTm n) (paid : Γ ⊢[PRAAx] le H L) :
    Γ ⊢[PRAAx] fact L * c ≐ fact H * centreAt H L c :=
  (congrMul (LeanProofs.IPRA.AnalyticNumberTheory.Primes.fact_dvd_fact paid) (.eqRefl c)).eqTrans
    (mul_assoc _ _ _)

/-- Exact transport of a one-sided signed center inequality when `H ≤ L`. -/
theorem transport_signed_center (H L k G P N : PTm n) (w : ZT n)
    (later : Γ ⊢[PRAAx] le H L)
    (h : Γ ⊢[PRAAx] le (k * (fact H * w.neg + G * P)) (k * (G * N + fact H * w.pos) + fact H * G)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (k * G) * (ZT.ofNat (centreAt H L P) - ZT.ofNat (centreAt H L N)))
      (ZT.ofNat (k * fact L) * w + ZT.ofNat (fact L * G)) := by
  cases w
  apply zle_scale_cancel (factorial_positive H)
  ipra_zle 𝔞 (fact L) * sl h with
    𝔞 (k * G) * natEq (centre_at_eq H L P later) - 𝔞 (k * G) * natEq (centre_at_eq H L N later)

/-- Two-sided signed center comparison between an observation `z` rounded at `G`
and a reference `ref` rounded at `H!` and transported to `L!`, whenever
`distanceBounded ref z one D_obs` holds with `3 * r_prec ≤ D_obs ≤ min(H!, G)`. -/
theorem two_sided_rounded_center_of_distance (z ref H L D_obs G r_prec : PTm n)
    (later : Γ ⊢[PRAAx] le H L) (hD : Γ ⊢[PRAAx] le one D_obs)
    (hDH : Γ ⊢[PRAAx] le D_obs (fact H)) (hDG : Γ ⊢[PRAAx] le D_obs G)
    (h3r : Γ ⊢[PRAAx] le (num 3 * r_prec) D_obs)
    (near : Γ ⊢[PRAAx] distanceBounded ref z one D_obs) :
    let c := rounded z G
    let cp := centreAt H L (rounded ref (fact H)).pos
    let cn := centreAt H L (rounded ref (fact H)).neg
    Γ ⊢[PRAAx]
      zle (ZT.ofNat (r_prec * G) * (ZT.ofNat cp - ZT.ofNat cn))
        (ZT.ofNat (r_prec * fact L) * c + ZT.ofNat (fact L * G)) ⋏
      zle (ZT.ofNat (r_prec * fact L) * c)
        (ZT.ofNat (r_prec * G) * (ZT.ofNat cp - ZT.ofNat cn) + ZT.ofNat (fact L * G)) := by
  intro c cp cn
  have close := signed z z ref (fact H) G D_obs r_prec hD hDH hDG h3r
    (distance_symmetric _ _ _ _ hD near) (RationalArgmin.reflexive _)
  have other := signed ref ref z G (fact H) D_obs r_prec hD hDG hDH h3r
    near (RationalArgmin.reflexive _)
  refine .andI (transport_signed_center H L r_prec G _ _ c later close) ?_
  have neg := transport_signed_center H L r_prec G _ _ (-c) later
    (le_congr (congrMul (.eqRefl _) (add_comm _ _))
      (congrAdd (congrMul (.eqRefl _) (add_comm _ _)) (mul_comm _ _)) other)
  ipra_zle zsl neg

-- ============================================================================
-- Section 2: Hecke cubic budget, archimedean allowance, and jet-mesh margins
-- ============================================================================

/-- Floor budget `⌊(T * ℓ) / (K * m * k)⌋`. -/
def heckeBudget (K T m k ℓ : PTm n) : PTm n := quo (T * ℓ) (K * m * k)

/-- Archimedean allowance `T * f * m * b * (strictBinaryLength b)²`. -/
def archAllowance (T f m b : PTm n) : PTm n :=
  let j := strictBinaryLength b
  T * f * m * b * (j * j)

theorem heckeBudget_le (K T m k ℓ : PTm n) (h : Γ ⊢[PRAAx] le one (K * m * k)) :
    Γ ⊢[PRAAx] le (K * m * k * heckeBudget K T m k ℓ) (T * ℓ) :=
  Division.mul_quo_le (Common.pos_of_one_le h)

theorem le_heckeBudget {K T m k ℓ β : PTm n}
    (h : Γ ⊢[PRAAx] le one (K * m * k)) (price : Γ ⊢[PRAAx] le (K * m * k * β) (T * ℓ)) :
    Γ ⊢[PRAAx] le β (heckeBudget K T m k ℓ) :=
  Division.le_quo_of_mul_le (Common.pos_of_one_le h) price

theorem hecke_arch_paid (K T f m x b Z J ℓ : PTm n)
    (hm : Γ ⊢[PRAAx] le (m * m) (num 4 * x))
    (hz : Γ ⊢[PRAAx] le one Z) (hJ : Γ ⊢[PRAAx] le (num 100 * Z) J)
    (digits : Γ ⊢[PRAAx] le (strictBinaryLength b * Z) (num 3 * J))
    (scale : Γ ⊢[PRAAx] K * f * (x * b) * (J * J * J) ≐ ℓ * (Z * Z * Z)) :
    Γ ⊢[PRAAx] le (K * m * (num 3 * archAllowance T f m b)) (two * T * ℓ) := by
  have cost := Common.mul_le_mul (Common.mul_le_mul hm (Common.mul_le_mul digits digits)) hJ
  have paid := mul_le_mul_left (num 3 * K * T * f * b) cost
  have cube := congrMul (Prf.eqRefl (Γ := Γ) (num 108 * T)) scale
  have paid' : Γ ⊢[PRAAx]
      le (num 3 * K * T * f * b * (m * m * (strictBinaryLength b * Z * (strictBinaryLength b * Z)) * (num 100 * Z)))
        (num 108 * T * (K * f * (x * b) * (J * J * J))) :=
    le_congr (.eqRefl _) (by ipra_ring) paid
  have paid'' := le_congr (.eqRefl _) cube paid'
  apply Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_mul _ _ hz hz) hz)
  apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) (num 99))
  ipra_le [archAllowance] sl paid'' + 92 * 𝔞 (T * ℓ * (Z * Z * Z))

theorem hecke_budget_paid (K T m r k A N ℓ w β : PTm n)
    (rank : Γ ⊢[PRAAx] le r (two * k)) (cost : Γ ⊢[PRAAx] le (K * m * k * β) (T * ℓ))
    (first : Γ ⊢[PRAAx] le (K * m * (num 3 * A)) (two * T * ℓ))
    (second : Γ ⊢[PRAAx] le (K * m * (num 10 * m * N * T)) (T * ℓ))
    (room : Γ ⊢[PRAAx] le (num 100 * ℓ) w) :
    Γ ⊢[PRAAx] le (K * m * (num 3 * A + r * β + (num 10 * m * N * T + k * (num 6 * β)))) (T * w) := by
  ipra_le 𝔞 (K * m * β) * sl rank + 8 * sl cost + sl first + sl second + 𝔞 T * sl room +
    89 * 𝔞 (T * ℓ)

/-- General arity-`n` cubic Hecke margin (extracting `TerminalRateHeckeCubicMargin.cubic_margin`). -/
theorem cubic_hecke_margin (D T f m x b R k L Z B ℓ : PTm n)
    (hB : Γ ⊢[PRAAx] le (num 72) B) (hD : Γ ⊢[PRAAx] le one D)
    (_hT : Γ ⊢[PRAAx] le one T) (hm : Γ ⊢[PRAAx] le one m)
    (hk : Γ ⊢[PRAAx] le one k) (hz : Γ ⊢[PRAAx] le one Z)
    (hx : Γ ⊢[PRAAx] le x (m * m)) (rank : Γ ⊢[PRAAx] le R (two * k))
    (pad : Γ ⊢[PRAAx] le (num 384 * k) (archAllowance T f m b))
    (cap : Γ ⊢[PRAAx] le (B * L + Z) (strictBinaryLength b * (B * Z)))
    (scale : Γ ⊢[PRAAx] D * f * (x * b) * (L * L * L) ≐ ℓ * (Z * Z * Z)) :
    let β := heckeBudget D T m k ℓ
    let γ := upper (T * f * x * b) L Z B m k
    let W := archAllowance T f m b
    Γ ⊢[PRAAx] le (num 32 * (R + num 4 * k) * γ) (num 32 * (R + num 4 * k) * β + num 9 * W) := by
  intro β γ W
  let d := strictBinaryLength b
  have hb := le_trans (Common.one_le_succ (num 71)) hB
  have den := Common.one_le_mul _ _ (Common.one_le_mul _ _ hD hm) hk
  have floor : Γ ⊢[PRAAx] le (T * ℓ) (D * m * k * succ β) :=
    le_of_lt (Division.lt_mul_succ_quo (x := T * ℓ) (Common.pos_of_one_le den))
  have low : Γ ⊢[PRAAx] le (T * f * x * b * (L * L * L)) (m * k * (Z * Z * Z) * succ β) := by
    apply Common.mul_cancel_le hD
    ipra_le 𝔞 (Z * Z * Z) * sl floor with natEq (congrMul (.eqRefl T) scale)
  have room : Γ ⊢[PRAAx] le (T * f * x * b * d * d) (m * W) := by
    ipra_le [W, archAllowance, d] 𝔞 (T * f * b * d * d) * sl hx
  refine weighted_gap k B W (R + num 4 * k) β γ hk hb ?_ ?_
    (gap (T * f * x * b) L Z B m k d W β hz hb hm hk cap room low)
  · ipra_le 12 * sl rank + 𝔞 k * sl hB
  · ipra_le [W] 64 * sl rank + sl pad

/-- Volume padding and jet-mesh margin bounds at arbitrary arity `n`, extracting the core
of `TerminalRateJetMargin.jet_mesh_room` and `OrdinaryQueryCompensatedVolume.volume_margins`. -/
theorem volume_and_jet_mesh_margins (D_vol T f m b d_deg v_dim k r_prec u w : PTm n)
    (hD : Γ ⊢[PRAAx] le one D_vol) (hd : Γ ⊢[PRAAx] le one d_deg)
    (hv : Γ ⊢[PRAAx] le one v_dim) (hf : Γ ⊢[PRAAx] le one f)
    (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] le one k)
    (hkr : Γ ⊢[PRAAx] le k r_prec) (h384 : Γ ⊢[PRAAx] le (num 384 * k) b)
    (hlen12 : Γ ⊢[PRAAx] le (num 12) (strictBinaryLength b))
    (huf : Γ ⊢[PRAAx] le u f) (hwb : Γ ⊢[PRAAx] le w b) :
    let W := archAllowance T f m b
    let S := u * b + monus f u * w
    Γ ⊢[PRAAx] le (num 384 * T) (D_vol * (d_deg * v_dim) * W) ⋏
      le (num 128 * T * k * S) (r_prec * W) := by
  intro W S
  have hj := strictBinaryLength_positive (Γ := Γ) b
  have pad_arch := Common.mul_le_mul (Common.mul_le_mul hf hm) (Common.mul_le_mul hj hj)
  have room_k : Γ ⊢[PRAAx] le (num 384 * T * k) W :=
    le_congr (by ipra_ring) (by unfold W archAllowance; ipra_ring)
      (mul_le_mul_left T (Common.mul_le_mul pad_arch h384))
  have pos : Γ ⊢[PRAAx] le one (D_vol * (d_deg * v_dim)) :=
    Common.one_le_mul _ _ hD (Common.one_le_mul _ _ hd hv)
  have pad_vol : Γ ⊢[PRAAx] le (num 384 * T) (D_vol * (d_deg * v_dim) * W) :=
    le_trans (le_congr (Common.mul_one_right (num 384 * T)) (.eqRefl _)
      (mul_le_mul_left (num 384 * T) hk))
      (le_trans room_k (le_congr (one_mul W) (.eqRefl _) (mul_le_mul_right W pos)))
  have hS : Γ ⊢[PRAAx] le S (f * b) := by
    have hsplit := eq_add_of_le huf
    have h1 := add_le_add_left (u * b) (mul_le_mul_left (monus f u) hwb)
    exact le_congr (.eqRefl _) (((congrMul hsplit (.eqRefl b)).eqTrans (add_mul _ _ _)).eqSymm) h1
  have digits : Γ ⊢[PRAAx] le (num 128) (strictBinaryLength b * strictBinaryLength b) :=
    le_trans (by ipra_le 16) (Common.mul_le_mul hlen12 hlen12)
  have jet_room : Γ ⊢[PRAAx] le (num 128 * T * k * S) (r_prec * W) :=
    le_congr (by ipra_ring) (by unfold W archAllowance; ipra_ring)
      (mul_le_mul_left T (Common.mul_le_mul (Common.mul_le_mul hkr hS) (Common.mul_le_mul hm digits)))
  exact .andI pad_vol jet_room

-- ============================================================================
-- Section 3: Complete harmonic-ceiling volume test and Gram `upper` synthesis
-- ============================================================================

/-- Complete compensated harmonic-ceiling volume test for a lift witness `y`
(domain-independent counterpart of `NormPair.volumeTest q (w.volumeCeiling q)`). -/
def harmonicVolumeTest (y D_vol P_deg X E F_vol d_deg v_dim k γ W J : PTm n) : Fm PTm n :=
  let A := zabs (numeratorOf y)
  let B := denominatorOf y
  under A B D_vol (harmonicCeiling A B D_vol D_vol) ⋏
    zle (ZT.ofNat (num 64 * (X * E * F_vol) * P_deg) * harmonicCeiling A B D_vol D_vol)
      (ZT.ofNat (D_vol * (d_deg * P_deg) * v_dim) *
        (ZT.ofNat (num 109 * W + num 192 * k * γ) - ZT.ofNat (num 64 * k * (X * J))))

/-- Unifies the powered `2π` direct & reciprocal jet bounds, cubic-mesh sampled witness,
two-sided rounded-center transport, volume/jet-mesh margins, harmonic-ceiling volume test,
and Gram `upper` comparison for a single concrete witness `y`. -/
theorem sampledWitness_volumeTest_and_gram_upper_of_cubic_mesh
    (b w u f I D_disc p_lvl E V_per M_jet L_jet cp cn p_exp i_pi : PTm n)
    (X_far D_vol P_deg P_pow m v_dim k G r_prec : PTm n)
    (M_src B_vol L_vol x_cut : PTm n) (c : ZT n)
    (hb : Γ ⊢[PRAAx] le one b) (hE : Γ ⊢[PRAAx] le one E)
    (hX : Γ ⊢[PRAAx] le one X_far) (hD_vol : Γ ⊢[PRAAx] le one D_vol)
    (hP_pow : Γ ⊢[PRAAx] le one P_pow) (hm : Γ ⊢[PRAAx] le one m)
    (hv : Γ ⊢[PRAAx] le one v_dim) (hk : Γ ⊢[PRAAx] le one k)
    (hf : Γ ⊢[PRAAx] le one f) (hG : Γ ⊢[PRAAx] le one G)
    (hi : Γ ⊢[PRAAx] le one I) (hD_disc : Γ ⊢[PRAAx] le one D_disc)
    (hp_lvl : Γ ⊢[PRAAx] le one p_lvl) (huf : Γ ⊢[PRAAx] le u f) (hwb : Γ ⊢[PRAAx] le w b)
    (hr : Γ ⊢[PRAAx] le one r_prec) (hkr : Γ ⊢[PRAAx] le k r_prec)
    (hp_ge : Γ ⊢[PRAAx] le r_prec p_exp) (hmesh_jet : Γ ⊢[PRAAx] le r_prec M_jet)
    (h384 : Γ ⊢[PRAAx] le (num 384 * k) b)
    (hlen12 : Γ ⊢[PRAAx] le (num 12) (strictBinaryLength b))
    (hj_pi : Γ ⊢[PRAAx] le (precision p_exp) i_pi)
    (fb : Γ ⊢[PRAAx] le (M_jet * succ (fact b)) L_jet)
    (fi : Γ ⊢[PRAAx] le (M_jet * succ I) L_jet)
    (fd : Γ ⊢[PRAAx] le (M_jet * succ D_disc) L_jet)
    (fp : Γ ⊢[PRAAx] le (M_jet * succ p_lvl) L_jet)
    (fP : Γ ⊢[PRAAx] le (M_jet * succ (numerator (precision p_exp))) L_jet)
    (fQ : Γ ⊢[PRAAx] le (M_jet * succ (denominator (precision p_exp))) L_jet)
    (paid : Γ ⊢[PRAAx]
      E * cn + E * harmonicLogNumerator M_jet (numerator (precision p_exp)) (fact L_jet) + V_per ≐
        E * (fact L_jet + cp) +
          (E * (harmonicLogNumerator M_jet I (fact L_jet) +
              harmonicLogNumerator M_jet (denominator (precision p_exp)) (fact L_jet)) +
            harmonicLogNumerator M_jet D_disc (fact L_jet)))
    (center_lo : Γ ⊢[PRAAx] zle (ZT.ofNat (r_prec * G) * (ZT.ofNat cp - ZT.ofNat cn))
      (ZT.ofNat (r_prec * fact L_jet) * c + ZT.ofNat (fact L_jet * G)))
    (center_hi : Γ ⊢[PRAAx] zle (ZT.ofNat (r_prec * fact L_jet) * c)
      (ZT.ofNat (r_prec * G) * (ZT.ofNat cp - ZT.ofNat cn) + ZT.ofNat (fact L_jet * G)))
    (high_src : Γ ⊢[PRAAx] le (num 192) M_src)
    (mesh_vol : Γ ⊢[PRAAx] le (num 72) B_vol)
    (later_vol : Γ ⊢[PRAAx] le (B_vol * succ b) L_vol)
    (hx_sq : Γ ⊢[PRAAx] le x_cut (m * m)) :
    let v_off := monus f u
    let S := u * b + v_off * w
    let J := u * scaledJet M_jet L_jet E V_per b + v_off * scaledJet M_jet L_jet E V_per w
    let U_jet := directJetDenominator b w u f E I D_disc (piDen i_pi)
    let V_jet := directJetNumerator E S (piNum i_pi)
    let C_src := f * m * b
    let K_src := f * x_cut * b
    let Q := sourceCost b M_src m C_src K_src
    let R := sourceScale b M_src m
    let T_scale := X_far * E * fact L_jet
    let W := archAllowance T_scale f m b
    let γ := upper (T_scale * K_src) (harmonicLogNumerator B_vol b (fact L_vol)) (fact L_vol) B_vol m k
    let y := sampledWitness U_jet V_jet E S G k (P_pow * m * v_dim) Q R c
    let lift := sampledLiftOrder U_jet V_jet E S G k (P_pow * m * v_dim) Q R c
    Γ ⊢[PRAAx]
      nonzero y ⋏
      sampledCost (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet E S G k (P_pow * m * v_dim) Q R c ⋏
      sampledLift (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet X_far E (fact L_jet) S G k
        (P_pow * m * v_dim) γ W c ⋏
      harmonicVolumeTest y D_vol P_deg X_far E (fact L_jet) (P_pow * m) v_dim k γ W J ⋏
      zle (ZT.ofNat (fact L_jet) * (lift + ZT.ofNat one + ZT.ofNat ((P_pow * m * v_dim) * E * G * Q)))
        (ZT.ofNat ((G * (num 64 * R)) * (P_pow * m * v_dim) * k * J +
          fact L_jet * (num 5 * (P_pow * m * v_dim) * (G * (num 64 * R)) * E * (f * b) + num 4))) := by
  intro v_off S J U_jet V_jet C_src K_src Q R T_scale W γ y lift
  have hM_jet := le_trans hr hmesh_jet
  have hjets := under_directJet_and_reciprocal_at_pi_sample b w u f I D_disc p_lvl E V_per M_jet L_jet
    cp cn p_exp i_pi hM_jet hi hD_disc hp_lvl huf hwb hj_pi fb fi fd fp fP fQ paid
  have hU_pos : Γ ⊢[PRAAx] le one U_jet :=
    DirectJetAndFrameColumnBounds.directJetDenominator_pos b w u f E I D_disc (piDen i_pi) hi hD_disc
      (factorial_positive _)
  have hV_pos : Γ ⊢[PRAAx] le one V_jet :=
    DirectJetAndFrameColumnBounds.directJetNumerator_pos E S (piNum i_pi)
      (PoweredPiBracketBounds.grid_positive p_exp i_pi hj_pi).andE₂.andE₂.andE₁
  have hK_le : Γ ⊢[PRAAx] le K_src (m * C_src) := by
    dsimp only [K_src, C_src]
    ipra_le 𝔞 (f * b) * sl hx_sq
  have hpaid_src := paid_on_mesh b M_src B_vol L_vol m k T_scale C_src K_src (T_scale * K_src)
    hb high_src mesh_vol later_vol hm hk hK_le (.eqRefl _)
  have hR : Γ ⊢[PRAAx] le one R := hpaid_src.andE₁
  have hwit := sampled_witness_bounds U_jet V_jet E S G k (P_pow * m * v_dim) Q R c
    hU_pos hV_pos hE hG hR
  have hy : Γ ⊢[PRAAx] nonzero y := (LeanProofs.IPRA.Analysis.RationalLogarithmRate.weighted_positive hE hwit.andE₁).andE₁
  have hW_eq : Γ ⊢[PRAAx] T_scale * (C_src * (strictBinaryLength b * strictBinaryLength b)) ≐ W := by
    dsimp only [T_scale, C_src, W, archAllowance]
    ipra_ring
  have hfit_W : Γ ⊢[PRAAx] le (T_scale * Q) (R * (num 107 * W + num 192 * k * γ)) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl R) (congrAdd (congrMul (.eqRefl (num 107)) hW_eq) (.eqRefl _)))
      hpaid_src.andE₂
  have hlift_W : Γ ⊢[PRAAx]
      sampledLift (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet X_far E (fact L_jet) S G k
        (P_pow * m * v_dim) γ W c :=
    sampled_of_cost (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet X_far E (fact L_jet) S G k
      (P_pow * m * v_dim) γ W Q R c hX (factorial_positive _) hG hR hfit_W hwit.andE₁
  have hmargins := volume_and_jet_mesh_margins D_vol T_scale f m b (P_pow * m) v_dim k r_prec u w
    hD_vol (Common.one_le_mul _ _ hP_pow hm) hv hf hm hk hkr h384 hlen12 huf hwb
  have hden : Γ ⊢[PRAAx] le one (denominatorOf y) := Common.one_le_succ _
  have hvol_ceil : Γ ⊢[PRAAx] under (zabs (numeratorOf y)) (denominatorOf y) D_vol
      (harmonicCeiling (zabs (numeratorOf y)) (denominatorOf y) D_vol D_vol) :=
    under_harmonic_ceiling hD_vol hD_vol hy hden
  have hvol_rhs := cancel_sampled_lift (zabs (numeratorOf y)) (denominatorOf y) U_jet V_jet
    D_vol P_deg X_far E M_jet (fact L_jet) S cp cn k (P_pow * m) v_dim γ W J G p_exp r_prec c
    hy hden hD_vol hX (factorial_positive _) hG hr hp_ge hmesh_jet
    hmargins.andE₁ hmargins.andE₂ center_lo hjets.andE₂ hlift_W
  have hgrid := PoweredPiBracketBounds.grid_positive p_exp i_pi hj_pi
  have hup := direct_sampledLiftOrder_gram_upper b w u f I D_disc p_lvl E V_per M_jet L_jet cp cn
    (numerator (precision p_exp)) (denominator (precision p_exp)) (piNum i_pi) (piDen i_pi)
    k P_pow m v_dim G Q R r_prec c hb hE hG hR hr hkr hmesh_jet hi hD_disc hp_lvl
    hgrid.andE₁ hgrid.andE₂.andE₁ hgrid.andE₂.andE₂.andE₁ hgrid.andE₂.andE₂.andE₂
    (le_congr (mul_comm _ _) (mul_comm _ _) (PoweredPiBracketBounds.later_grid_bounds (precision p_exp) i_pi hj_pi).andE₁)
    huf hwb fb fi fd fp fP fQ paid center_hi
  exact .andI hy (.andI hwit.andE₁ (.andI hlift_W (.andI (.andI hvol_ceil hvol_rhs) hup)))

#print axioms centre_at_eq
#print axioms transport_signed_center
#print axioms two_sided_rounded_center_of_distance
#print axioms heckeBudget_le
#print axioms le_heckeBudget
#print axioms hecke_arch_paid
#print axioms hecke_budget_paid
#print axioms cubic_hecke_margin
#print axioms volume_and_jet_mesh_margins
#print axioms sampledWitness_volumeTest_and_gram_upper_of_cubic_mesh

end LeanProofs.IPRA.Analysis.SampledVolumeAndCubicHeckeMargins
