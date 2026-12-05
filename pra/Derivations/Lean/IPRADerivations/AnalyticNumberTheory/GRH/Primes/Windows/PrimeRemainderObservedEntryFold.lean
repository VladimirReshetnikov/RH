import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEntryFold
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderNegativeEntry

/-! Compare the masked first-entry terms and the actual sampled Dirichlet
terms after summing against the original harmonic coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderObservedEntryFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderGeometricHinge (crossing packedPrimeHinge packedGrid arithmeticCoefficient)
open PrimeRemainderEntryCoefficient (normalizedWeight normalizedSample normalized_coefficient_error
  subst_normalizedWeight subst_normalizedSample)
open PrimeRemainderHarmonicBound (SmoothingData logNum)
open CenteredGeometricPrimeMoment (harmonicSlope)
open PrimeRemainderHarmonicEntryReadback (mesh)
open GaussianHarmonicLogarithmName (clock)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalHorner (qmul qzero positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerDifference (budget distance_refl_zero)
open GaussianRationalReciprocal (power)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianRationalFiniteSum (sum)
open GaussianEuclideanDistanceName (fraction)
open RationalGaussianEmbedding (embed)
open PrimeRemainderEntryFold (weightedBody prime_fold_distance)
open RationalHarmonicInterval (horizon)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Observation where
  grid : Grid
  length : PTm 1
  weightClock : PTm 1
  tolerance : PTm 1
  logarithmClock : PTm 1
  logarithmHorizon : PTm 1
  logRadius : PTm 1
  order : PTm 1

private abbrev packet (data : Observation) := packedPrimeHinge data.grid data.length
private abbrev S (data : Observation) (y : PTm n) := scalarAt (packedGrid data.grid).denominator y
private abbrev a (data : Observation) (y : PTm n) := scalarAt (packedGrid data.grid).scale y
private abbrev N (data : Observation) (y : PTm n) := scalarAt (packet data).horizon y
private abbrev E (data : Observation) (y : PTm n) := pw (a data y) (num 3)

private def parameter (p : PTm 1) (y : PTm n) : PTm n := scalarAt p (sndT y)

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (p : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt p x) = scalarAt p (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

ipra_subst parameter [subst_scalarAt]

private theorem subst_crossing {m : ℕ} (σ : Fin n → PTm m) (data : Observation) (y : PTm n) :
    Syn.subst σ (crossing (packet data) y) = crossing (packet data) (Syn.subst σ y) := by
  simp only [crossing,LeanProofs.IPRA.Search.mu,subst_ap2,subst_scalarAt]

private def mask (t j H z : PTm n) : PTm n :=
  sel (sg (monus t zero)) (sel (sg (monus H j)) z qzero) qzero

ipra_subst mask [sel,sg,GaussianRationalHorner.subst_qzero,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

private def sampled (data : Observation) (y : PTm n) : PTm n :=
  let t := fstT y
  let l := parameter data.logarithmClock y
  let K := parameter data.weightClock y
  let k := parameter data.order y
  qmul (normalizedSample K (E data y) t) (power (ComplexPhase.logSample (clock l) t) k)

private def entryLog (data : Observation) (y : PTm n) : PTm n :=
  let j := crossing (packet data) y
  let s := S data y
  let l := parameter data.logarithmClock y
  let L := parameter data.logarithmHorizon y
  let c := harmonicSlope (a data y) s (mesh l) L
  embed (fraction (j*c) (fact L))

private def geometric (data : Observation) (y : PTm n) : PTm n :=
  qmul (normalizedWeight (crossing (packet data) y) (S data y))
    (power (entryLog data y) (parameter data.order y))

private theorem subst_harmonicSlope {m : ℕ} (σ : Fin n → PTm m) (a s M L : PTm n) :
    Syn.subst σ (harmonicSlope a s M L) =
      harmonicSlope (Syn.subst σ a) (Syn.subst σ s) (Syn.subst σ M) (Syn.subst σ L) := by
  simp only [harmonicSlope,PTm.subst_mul,PTm.subst_monus,subst_ap2,PTm.subst_num,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

ipra_subst sampled [E,a,subst_scalarAt,subst_parameter,subst_normalizedSample,ComplexPhase.subst_logSample,
  GaussianHarmonicLogarithmName.subst_clock,GaussianRationalReciprocal.subst_power]
ipra_subst entryLog [S,a,subst_scalarAt,subst_parameter,subst_harmonicSlope,subst_crossing,
  RationalGaussianEmbedding.subst_embed,GaussianEuclideanDistanceName.subst_fraction,
  mesh,GammaEulerConstantName.subst_mesh,GaussianHarmonicLogarithmName.subst_clock,
  fact,subst_ap2,ConciseIPRA.PTm.subst_zero]
ipra_subst geometric [S,subst_scalarAt,subst_parameter,subst_normalizedWeight,subst_crossing,
  subst_entryLog,GaussianRationalReciprocal.subst_power]

def sampledBody (data : Observation) : PTm 2 :=
  let y := pairT (var 0) (var 1)
  mask (fstT y) (crossing (packet data) y) (N data y) (sampled data y)

def geometricBody (data : Observation) : PTm 2 :=
  let y := pairT (var 0) (var 1)
  mask (fstT y) (crossing (packet data) y) (N data y) (geometric data y)

private theorem sampled_at (data : Observation) (i x : PTm n) :
    let y := pairT i x
    inst2 (sampledBody data) i x = mask (fstT y) (crossing (packet data) y) (N data y) (sampled data y) := by
  simp only [sampledBody,inst2,N,subst_scalarAt,subst_mask,subst_crossing,subst_sampled,subst_pairT,
    subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem geometric_at (data : Observation) (i x : PTm n) :
    let y := pairT i x
    inst2 (geometricBody data) i x = mask (fstT y) (crossing (packet data) y) (N data y) (geometric data y) := by
  simp only [geometricBody,inst2,N,subst_scalarAt,subst_mask,subst_crossing,subst_geometric,subst_pairT,
    subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private def allowance (data : Observation) (y j : PTm n) : PTm n :=
  let l := parameter data.logarithmClock y
  let P := parameter data.tolerance y
  let T := parameter data.logRadius y
  let k := parameter data.order y
  let s := S data y
  let A := E data y*unit l+(two+two*(E data y*j))*s
  pw T k*(s*unit l)+budget (T+two) A k*P

private def errorDenominator (data : Observation) (y : PTm n) : PTm n :=
  parameter data.tolerance y*(S data y*unit (parameter data.logarithmClock y))

private theorem allowance_mono (data : Observation) (y j J : PTm n) (h : Γ ⊢[PRAAx] le j J) :
    Γ ⊢[PRAAx] le (allowance data y j) (allowance data y J) := by
  unfold allowance budget
  apply add_le_add_left
  apply mul_le_mul_right
  apply mul_le_mul_left
  apply add_le_add_left
  apply mul_le_mul_right
  apply add_le_add_left
  apply mul_le_mul_left
  exact mul_le_mul_left _ h

/-- Numeric clocks for the actual packed row. The upper endpoint of its
logarithm cost uses the horizon, independently of the crossing. -/
def rowClocks (data : Observation) (y : PTm n) : Fm PTm n :=
  let s := S data y
  let P := parameter data.tolerance y
  let l := parameter data.logarithmClock y
  let L := parameter data.logarithmHorizon y
  let H := N data y
  le one s ⋏ le one (a data y) ⋏ le one P ⋏ le P s ⋏
  le (P*fstT y) (unit (parameter data.weightClock y)) ⋏
  le (fstT y) (pw two (parameter data.logRadius y)) ⋏
  le (horizon (succ s) s (mesh l)) L ⋏ le (E data y) s ⋏
  le (two+two*(E data y*H)) (unit l)

private theorem packed_row_distance (data : Observation) (y : PTm n) (h : Γ ⊢[PRAAx] rowClocks data y) :
    let j := crossing (packet data) y
    let H := N data y
    let t := fstT y
    Γ ⊢[PRAAx] distanceBounded (mask t j H (sampled data y)) (mask t j H (geometric data y))
      (allowance data y H) (errorDenominator data y) := by
  intro j H t
  let s := S data y
  let P := parameter data.tolerance y
  let l := parameter data.logarithmClock y
  have hD : Γ ⊢[PRAAx] le one (errorDenominator data y) := positive_product _ _ h.andE₂.andE₂.andE₁
    (positive_product _ _ h.andE₁ (unit_positive l))
  have zeroCase {Δ} (hD' : Δ ⊢[PRAAx] le one (errorDenominator data y))
      (hs : Δ ⊢[PRAAx] mask t j H (sampled data y) ≐ qzero)
      (hg : Δ ⊢[PRAAx] mask t j H (geometric data y) ≐ qzero) :=
    distance_radius_mono_same hD' (zero_le (allowance data y H))
      (distance_congr hs.eqSymm hg.eqSymm (.eqRefl _) (.eqRefl _) (distance_refl_zero qzero _ hD'))
  refine .orE (lt_or_le zero t) ?_ ?_
  · let Δ := lt zero t::Γ
    have ht : Δ ⊢[PRAAx] lt zero t := Prf.hyp0
    have ht1 := sg_lt ht
    refine .orE (lt_or_le (Γ := Δ) j H) ?_ ?_
    · let Ω := lt j H::Δ
      have hj : Ω ⊢[PRAAx] lt j H := Prf.hyp0
      have maskRead (z : PTm n) : Ω ⊢[PRAAx] mask t j H z ≐ z :=
        (sel_one ht1.wk).eqTrans (sel_one (sg_lt hj))
      have q : Ω ⊢[PRAAx] rowClocks data y := h.wk.wk
      have obs : Ω ⊢[PRAAx] le (two+two*(E data y*j)) (unit l) :=
        le_trans (add_le_add_left _ (mul_le_mul_left two (mul_le_mul_left _ (le_of_lt hj))))
          q.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
      have atPrime : scalarAt (fstT (var 0)) y = t := by simp only [t,scalarAt,subst_fstT,Syn.subst_var]
      have hp : Ω ⊢[PRAAx] le one (scalarAt (fstT (var 0)) y) := atPrime ▸ ht.wk
      have hpT : Ω ⊢[PRAAx] le (scalarAt (fstT (var 0)) y) (pw two (parameter data.logRadius y)) :=
        atPrime ▸ q.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
      have hpK : Ω ⊢[PRAAx] le (P*scalarAt (fstT (var 0)) y) (unit (parameter data.weightClock y)) :=
        atPrime ▸ q.andE₂.andE₂.andE₂.andE₂.andE₁
      have pull := normalized_coefficient_error (packedGrid data.grid) (packet data).horizon (fstT (var 0))
        y (parameter data.weightClock y) P l (parameter data.logarithmHorizon y)
        (parameter data.logRadius y) (parameter data.order y) q.andE₁ q.andE₂.andE₁ hp hpT hj
        (.andI q.andE₂.andE₂.andE₁ (.andI q.andE₂.andE₂.andE₂.andE₁ hpK))
        q.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
        q.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ obs
      dsimp only at pull
      rw [atPrime] at pull
      exact distance_radius_mono_same hD.wk.wk (allowance_mono data y j H (le_of_lt hj))
        (distance_congr (maskRead _).eqSymm (maskRead _).eqSymm (.eqRefl _) (.eqRefl _) pull)
    · let Ω := le H j::Δ
      have hz : Ω ⊢[PRAAx] sg (monus H j) ≐ zero := sg_le Prf.hyp0
      exact zeroCase hD.wk.wk ((sel_one ht1.wk).eqTrans (sel_zero hz))
        ((sel_one ht1.wk).eqTrans (sel_zero hz))
  · let Δ := le t zero::Γ
    have hz : Δ ⊢[PRAAx] sg (monus t zero) ≐ zero := sg_le Prf.hyp0
    exact zeroCase hD.wk (sel_zero hz) (sel_zero hz)

open PrimeRemainderGeometricHinge (packed_scale_at packed_denominator_at packed_horizon_at packed_order_at)

def uniformAllowance (data : Observation) (x : PTm n) : PTm n :=
  let l := scalarAt data.logarithmClock x
  let P := scalarAt data.tolerance x
  let T := scalarAt data.logRadius x
  let k := scalarAt data.order x
  let s := scalarAt data.grid.denominator x
  let E := pw (scalarAt data.grid.scale x) (num 3)
  let A := E*unit l+(two+two*(E*scalarAt data.length x))*s
  pw T k*(s*unit l)+budget (T+two) A k*P

def uniformDenominator (data : Observation) (x : PTm n) : PTm n :=
  scalarAt data.tolerance x*(scalarAt data.grid.denominator x*unit (scalarAt data.logarithmClock x))

ipra_subst uniformAllowance [subst_scalarAt,budget,subst_unit,PTm.subst_num]
ipra_subst uniformDenominator [subst_scalarAt,subst_unit]

private theorem allowance_read (data : Observation) (y : PTm n) :
    allowance data y (N data y) = uniformAllowance data (sndT y) := by
  simp only [allowance,uniformAllowance,parameter,S,E,a,N,packet,
    packed_denominator_at,packed_horizon_at,packed_scale_at]

private theorem denominator_read (data : Observation) (y : PTm n) :
    errorDenominator data y = uniformDenominator data (sndT y) := by
  simp only [errorDenominator,uniformDenominator,parameter,S,packed_denominator_at]

/-- Numeric clocks for every packed row of a fixed finite arithmetic scan. -/
def inputClocks (data : Observation) (K x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift K) ⟶ rowClocks data (pairT (var 0) (Syn.shift x)))

/-- Compare the concrete masked folds on the full original arithmetic
scan, paying the row errors by the actual harmonic coefficient mass. -/
theorem sampled_fold_distance (data : Observation) (smoothing : SmoothingData) (x : PTm n)
    (hK : Γ ⊢[PRAAx] le one (scalarAt smoothing.cutoff x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt smoothing.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*scalarAt smoothing.cutoff x) (scalarAt smoothing.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*pw two (two*(two*scalarAt smoothing.cutoff x)))
      (scalarAt smoothing.horizon x))
    (hD : Γ ⊢[PRAAx] le one (uniformDenominator data x))
    (hClocks : Γ ⊢[PRAAx] inputClocks data (succ (scalarAt smoothing.cutoff x)) x) :
    let K := scalarAt smoothing.cutoff x
    let M := scalarAt smoothing.mesh x
    let F := fact (scalarAt smoothing.horizon x)
    let w := arithmeticCoefficient smoothing
    Γ ⊢[PRAAx] distanceBounded
      (sum (weightedBody w (sampledBody data)) (succ K) x)
      (sum (weightedBody w (geometricBody data)) (succ K) x)
      (uniformAllowance data x*(two*fact K*(logNum M F K+num 4*F))) (uniformDenominator data x) := by
  intro K M F w
  apply prime_fold_distance smoothing _ _ x _ _ hK hM hL hCheb hD
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let X := Syn.shift x
  let y := pairT i X
  let Δ := lt i (Syn.shift (succ K))::Γ.map Fm.shift
  have h : Δ ⊢[PRAAx] rowClocks data y :=
    .impE (Prf.allOpen hClocks).wk Prf.hyp0
  have err := packed_row_distance data y h
  dsimp only at err
  rw [allowance_read,denominator_read] at err
  have hA : Δ ⊢[PRAAx] uniformAllowance data (sndT y) ≐ uniformAllowance data X := by
    ipra_congr (uniformAllowance data (var 0) : PTm 1) with [snd_pair i X] using [subst_uniformAllowance]
  have hD' : Δ ⊢[PRAAx] uniformDenominator data (sndT y) ≐ uniformDenominator data X := by
    ipra_congr (uniformDenominator data (var 0) : PTm 1) with [snd_pair i X] using [subst_uniformDenominator]
  have got := distance_congr (.eqRefl _) (.eqRefl _) hA hD' err
  simpa only [Syn.shift,subst_uniformAllowance,subst_uniformDenominator,
    sampled_at,geometric_at,Δ,X,i,y] using got

/-- Global numeric guards for the common clocks. Testing weight and log
precision at the last integer pays the entire bounded scan. -/
def cutoffClocks (data : Observation) (K x : PTm n) : Fm PTm n :=
  let s := scalarAt data.grid.denominator x
  let E := pw (scalarAt data.grid.scale x) (num 3)
  let P := scalarAt data.tolerance x
  let l := scalarAt data.logarithmClock x
  let L := scalarAt data.logarithmHorizon x
  let H := scalarAt data.length x
  le one s ⋏ le one (scalarAt data.grid.scale x) ⋏ le one P ⋏ le P s ⋏
  le (P*K) (unit (scalarAt data.weightClock x)) ⋏
  le K (pw two (scalarAt data.logRadius x)) ⋏
  le (horizon (succ s) s (mesh l)) L ⋏ le E s ⋏
  le (two+two*(E*H)) (unit l)

ipra_subst cutoffClocks [subst_scalarAt,subst_unit,PTm.subst_num,mesh,
  GammaEulerConstantName.subst_mesh,GaussianHarmonicLogarithmName.subst_clock,
  RationalHarmonicInterval.subst_horizon]

private theorem row_clocks_read (data : Observation) (y : PTm n) :
    rowClocks data y = cutoffClocks data (fstT y) (sndT y) := by
  simp only [rowClocks,cutoffClocks,S,a,E,N,packet,parameter,packed_denominator_at,
    packed_scale_at,packed_horizon_at]

private theorem cutoff_clocks_mono (data : Observation) (K k x : PTm n)
    (hk : Γ ⊢[PRAAx] le k K) (h : Γ ⊢[PRAAx] cutoffClocks data K x) :
    Γ ⊢[PRAAx] cutoffClocks data k x := by
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI h.andE₂.andE₂.andE₁
    (.andI h.andE₂.andE₂.andE₂.andE₁ (.andI
      (le_trans (mul_le_mul_left _ hk) h.andE₂.andE₂.andE₂.andE₂.andE₁)
      (.andI (le_trans hk h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁)
        h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂)))))

theorem cutoff_clocks_positive (data : Observation) (K x : PTm n)
    (h : Γ ⊢[PRAAx] cutoffClocks data K x) : Γ ⊢[PRAAx] le one (uniformDenominator data x) :=
  positive_product _ _ h.andE₂.andE₂.andE₁ (positive_product _ _ h.andE₁ (unit_positive _))

/-- Compile the per-row numerical guards from one checked condition at
the upper cutoff. -/
theorem input_clocks_of_cutoff (data : Observation) (K x : PTm n)
    (h : Γ ⊢[PRAAx] cutoffClocks data K x) :
    Γ ⊢[PRAAx] inputClocks data (succ K) x := by
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let X := Syn.shift x
  let y := pairT i X
  let Δ := lt i (Syn.shift (succ K))::Γ.map Fm.shift
  have h' : Δ ⊢[PRAAx] cutoffClocks data (Syn.shift K) X := by
    simpa only [Δ,X,Syn.shift,Fm.shift,subst_cutoffClocks] using h.shift.wk
  have k : Δ ⊢[PRAAx] le i (Syn.shift K) := Order.le_of_lt_succ Prf.hyp0
  have small := cutoff_clocks_mono data (Syn.shift K) i X k h'
  change Δ ⊢[PRAAx] rowClocks data y
  rw [row_clocks_read]
  have lift := Prf.eqSubst (Ax := PRAAx) (Γ := Δ) (cutoffClocks data (var 0) (var 1) : Fm PTm 2)
    ![i,X] ![fstT y,sndT y] (fun r => by fin_cases r; exact (fst_pair i X).eqSymm; exact (snd_pair i X).eqSymm)
    (by simpa only [subst_cutoffClocks,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using small)
  simpa only [subst_cutoffClocks,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using lift

open PrimeRemainderNegativeEntry (negativeFactor negativeWeight subst_negativeWeight
  negative_weight_factor negative_factor_error)
open PrimeRemainderEntryCoefficient (normalized_weight_bound)
open PrimeRemainderEntryLogPowers (prime_entry_log_sample_comparison)
open GaussianRationalPowerDifference (bounded_power_integer)
open GaussianRationalReciprocal (qone bounded_product_one)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalHorner (qmul_canonical)
open GaussianRationalMetric (bounded)

private def negativeGeometric (data : Observation) (y : PTm n) : PTm n :=
  qmul (negativeWeight (crossing (packet data) y) (S data y) (E data y) (fstT y))
    (power (entryLog data y) (parameter data.order y))

ipra_subst negativeGeometric [S,E,a,subst_scalarAt,subst_parameter,subst_negativeWeight,subst_crossing,
  subst_entryLog,GaussianRationalReciprocal.subst_power]

/-- The normalized negative first-entry weight with the same harmonic
log power and exactly the same active-row mask as the positive fold. -/
def negativeBody (data : Observation) : PTm 2 :=
  let y := pairT (var 0) (var 1)
  mask (fstT y) (crossing (packet data) y) (N data y) (negativeGeometric data y)

private theorem negative_at (data : Observation) (i x : PTm n) :
    let y := pairT i x
    inst2 (negativeBody data) i x =
      mask (fstT y) (crossing (packet data) y) (N data y) (negativeGeometric data y) := by
  simp only [negativeBody,inst2,N,subst_scalarAt,subst_mask,subst_crossing,subst_negativeGeometric,subst_pairT,
    subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

def negativeAllowance (data : Observation) (x : PTm n) : PTm n :=
  pw (scalarAt data.grid.scale x) (num 3)*pw (scalarAt data.logRadius x+two) (scalarAt data.order x)

def negativeDenominator (data : Observation) (x : PTm n) : PTm n := succ (scalarAt data.grid.denominator x)

ipra_subst negativeAllowance [subst_scalarAt,PTm.subst_num]
ipra_subst negativeDenominator [subst_scalarAt]

private theorem negative_row_error (data : Observation) (y : PTm n) (h : Γ ⊢[PRAAx] rowClocks data y)
    (hp : Γ ⊢[PRAAx] le one (fstT y))
    (hj : Γ ⊢[PRAAx] lt (crossing (packet data) y) (N data y)) :
    Γ ⊢[PRAAx] distanceBounded (geometric data y) (negativeGeometric data y)
      (negativeAllowance data (sndT y)) (negativeDenominator data (sndT y)) := by
  let t := fstT y
  let j := crossing (packet data) y
  let H := N data y
  let s := S data y
  let e := E data y
  let l := parameter data.logarithmClock y
  let T := parameter data.logRadius y
  let k := parameter data.order y
  let w := normalizedWeight j s
  let g := geometric data y
  let v := power (entryLog data y) k
  let r := negativeFactor j s e t
  have atPrime : scalarAt (fstT (var 0)) y = t := by simp only [t,scalarAt,subst_fstT,Syn.subst_var]
  have hp' : Γ ⊢[PRAAx] le one (scalarAt (fstT (var 0)) y) := atPrime ▸ hp
  have hpT : Γ ⊢[PRAAx] le (scalarAt (fstT (var 0)) y) (pw two T) :=
    atPrime ▸ h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have obs : Γ ⊢[PRAAx] le (two+two*(e*j)) (unit l) :=
    le_trans (add_le_add_left _ (mul_le_mul_left two (mul_le_mul_left _ (le_of_lt hj))))
      h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have logs := prime_entry_log_sample_comparison (packedGrid data.grid) (packet data).horizon
    (fstT (var 0)) y l (parameter data.logarithmHorizon y) T h.andE₁ hp' hpT hj
    h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ obs
  have logBound : Γ ⊢[PRAAx] bounded (entryLog data y) (T+two) one := logs.andE₂.andE₂
  have vg : Γ ⊢[PRAAx] bounded g (pw (T+two) k) one :=
    GaussianRationalReciprocal.bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
      (bounded_product_one (normalized_weight_bound j s h.andE₁)
        (bounded_power_integer (entryLog data y) (T+two) k logBound))
  have rd := negative_factor_error (packedGrid data.grid) (packet data).horizon (fstT (var 0)) y
    h.andE₁ h.andE₂.andE₁ hp' hj
  dsimp only at rd
  rw [atPrime] at rd
  have delta : Γ ⊢[PRAAx] distanceBounded (qmul g qone) (qmul g r) (pw (T+two) k*e) (succ s) :=
    distance_mul_left_one (Common.one_le_succ s) vg rd
  have pos : Γ ⊢[PRAAx] qmul g qone ≐ g := qmul_one_right _ (qmul_canonical _ _)
  have neg : Γ ⊢[PRAAx] qmul g r ≐ negativeGeometric data y :=
    (qmul_associative w v r).eqTrans
      ((qmul_congr (.eqRefl _) (qmul_commutative v r)).eqTrans
        ((qmul_associative w r v).eqSymm.eqTrans
          (qmul_congr (negative_weight_factor j s e t h.andE₁) (.eqRefl _))))
  have amount : negativeAllowance data (sndT y) = e*pw (T+two) k := by
    simp only [negativeAllowance,e,E,a,T,k,parameter,packed_scale_at]
  have denom : negativeDenominator data (sndT y) = succ s := by
    simp only [negativeDenominator,s,packed_denominator_at]
  rw [amount,denom]
  exact distance_congr pos neg (mul_comm _ _) (.eqRefl _) delta

private theorem masked_positive_pair_distance (u v t j H A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (live : Γ ⊢[PRAAx] le one t ⟶ lt j H ⟶ distanceBounded u v A D) :
    Γ ⊢[PRAAx] distanceBounded (mask t j H u) (mask t j H v) A D := by
  have dead {Δ} (hd : Δ ⊢[PRAAx] le one D) (hs : Δ ⊢[PRAAx] mask t j H u ≐ qzero)
      (hg : Δ ⊢[PRAAx] mask t j H v ≐ qzero) :=
    distance_radius_mono_same hd (zero_le A)
      (distance_congr hs.eqSymm hg.eqSymm (.eqRefl _) (.eqRefl _) (distance_refl_zero qzero D hd))
  refine .orE (lt_or_le zero t) ?_ ?_
  · let Δ := lt zero t::Γ
    have ht : Δ ⊢[PRAAx] lt zero t := Prf.hyp0
    have ht1 := sg_lt ht
    refine .orE (lt_or_le (Γ := Δ) j H) ?_ ?_
    · let Ω := lt j H::Δ
      have hj : Ω ⊢[PRAAx] lt j H := Prf.hyp0
      have read (z : PTm n) : Ω ⊢[PRAAx] mask t j H z ≐ z :=
        (sel_one ht1.wk).eqTrans (sel_one (sg_lt hj))
      exact distance_congr (read _).eqSymm (read _).eqSymm (.eqRefl _) (.eqRefl _)
        (.impE (.impE live.wk.wk ht.wk) hj)
    · let Ω := le H j::Δ
      have hz : Ω ⊢[PRAAx] sg (monus H j) ≐ zero := sg_le Prf.hyp0
      exact dead hD.wk.wk ((sel_one ht1.wk).eqTrans (sel_zero hz))
        ((sel_one ht1.wk).eqTrans (sel_zero hz))
  · let Δ := le t zero::Γ
    have hz : Δ ⊢[PRAAx] sg (monus t zero) ≐ zero := sg_le Prf.hyp0
    exact dead hD.wk (sel_zero hz) (sel_zero hz)

private theorem packed_negative_distance (data : Observation) (y : PTm n)
    (h : Γ ⊢[PRAAx] rowClocks data y) :
    let t := fstT y
    let j := crossing (packet data) y
    let H := N data y
    Γ ⊢[PRAAx] distanceBounded
      (mask t j H (geometric data y)) (mask t j H (negativeGeometric data y))
      (negativeAllowance data (sndT y)) (negativeDenominator data (sndT y)) := by
  intro t j H
  exact masked_positive_pair_distance _ _ t j H _ _ (Common.one_le_succ _)
    (.impI (.impI (negative_row_error data y h.wk.wk Prf.hyp1 Prf.hyp0)))

/-- The negative-versus-positive loss in the actual fold is
the harmonic coefficient mass times e*(T+2)^k/(S+1). -/
theorem negative_fold_distance (data : Observation) (smoothing : SmoothingData) (x : PTm n)
    (hK : Γ ⊢[PRAAx] le one (scalarAt smoothing.cutoff x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt smoothing.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*scalarAt smoothing.cutoff x) (scalarAt smoothing.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*pw two (two*(two*scalarAt smoothing.cutoff x)))
      (scalarAt smoothing.horizon x))
    (hClocks : Γ ⊢[PRAAx] cutoffClocks data (scalarAt smoothing.cutoff x) x) :
    let K := scalarAt smoothing.cutoff x
    let M := scalarAt smoothing.mesh x
    let F := fact (scalarAt smoothing.horizon x)
    let w := arithmeticCoefficient smoothing
    Γ ⊢[PRAAx] distanceBounded
      (sum (weightedBody w (geometricBody data)) (succ K) x)
      (sum (weightedBody w (negativeBody data)) (succ K) x)
      (negativeAllowance data x*(two*fact K*(logNum M F K+num 4*F))) (negativeDenominator data x) := by
  intro K M F w
  have hD : Γ ⊢[PRAAx] le one (negativeDenominator data x) := Common.one_le_succ _
  have input := input_clocks_of_cutoff data K x hClocks
  apply prime_fold_distance smoothing _ _ x _ _ hK hM hL hCheb hD
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let X := Syn.shift x
  let y := pairT i X
  let Δ := lt i (Syn.shift (succ K))::Γ.map Fm.shift
  have h : Δ ⊢[PRAAx] rowClocks data y := .impE (Prf.allOpen input).wk Prf.hyp0
  have hA : Δ ⊢[PRAAx] negativeAllowance data (sndT y) ≐ negativeAllowance data X := by
    ipra_congr (negativeAllowance data (var 0) : PTm 1) with [snd_pair i X] using [subst_negativeAllowance]
  have hD' : Δ ⊢[PRAAx] negativeDenominator data (sndT y) ≐ negativeDenominator data X := by
    ipra_congr (negativeDenominator data (var 0) : PTm 1) with [snd_pair i X] using [subst_negativeDenominator]
  have got := distance_congr (.eqRefl _) (.eqRefl _) hA hD' (packed_negative_distance data y h)
  simpa only [Syn.shift,subst_negativeAllowance,subst_negativeDenominator,geometric_at,negative_at,Δ,X,i,y] using got

/-- The positive observation error and the one-step negative loss share one
explicit denominator and the same harmonic mass. -/
theorem sampled_negative_fold_distance (data : Observation) (smoothing : SmoothingData) (x : PTm n)
    (hK : Γ ⊢[PRAAx] le one (scalarAt smoothing.cutoff x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt smoothing.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*scalarAt smoothing.cutoff x) (scalarAt smoothing.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*pw two (two*(two*scalarAt smoothing.cutoff x)))
      (scalarAt smoothing.horizon x))
    (hClocks : Γ ⊢[PRAAx] cutoffClocks data (scalarAt smoothing.cutoff x) x) :
    let K := scalarAt smoothing.cutoff x
    let M := scalarAt smoothing.mesh x
    let F := fact (scalarAt smoothing.horizon x)
    let w := arithmeticCoefficient smoothing
    let mass := two*fact K*(logNum M F K+num 4*F)
    let D := uniformDenominator data x
    let Q := negativeDenominator data x
    Γ ⊢[PRAAx] distanceBounded
      (sum (weightedBody w (sampledBody data)) (succ K) x)
      (sum (weightedBody w (negativeBody data)) (succ K) x)
      (mass*(uniformAllowance data x*Q+negativeAllowance data x*D)) (D*Q) := by
  intro K M F w mass D Q
  have hd := cutoff_clocks_positive data K x hClocks
  have hq : Γ ⊢[PRAAx] le one Q := Common.one_le_succ _
  have pos := sampled_fold_distance data smoothing x hK hM hL hCheb hd
    (input_clocks_of_cutoff data K x hClocks)
  have neg := negative_fold_distance data smoothing x hK hM hL hCheb hClocks
  have bound := GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hd hq pos neg
  have rearrange : Γ ⊢[PRAAx] uniformAllowance data x*mass*Q+negativeAllowance data x*mass*D ≐
      mass*(uniformAllowance data x*Q+negativeAllowance data x*D) := by ipra_ring
  exact distance_congr (.eqRefl _) (.eqRefl _) rearrange (.eqRefl _) bound

open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open PrimeRemainderNegativeEntry (negative_weight_sampled_error)
open PrimeRemainderEntryFold (rowDistances weightedErrorBody weighted_sum_distance_at_radii)

private def decayAllowance (data : Observation) (y : PTm n) : PTm n :=
  let t := fstT y
  let e := E data y
  let w := rootWeight (parameter data.weightClock y) (succ e) e t
  e*t*succ w*pw (binaryLength t+two) (parameter data.order y)

private def decayDenominator (data : Observation) (x : PTm n) : PTm n :=
  succ (scalarAt data.grid.denominator x)*unit (scalarAt data.weightClock x)

ipra_subst decayAllowance [E,a,subst_scalarAt,subst_parameter,subst_rootWeight,subst_binaryLength,PTm.subst_num]
ipra_subst decayDenominator [subst_scalarAt,subst_unit]

/-- Rowwise error numerators on the common dyadic denominator. The
cutoff-wide logarithm cap is replaced by a bound from the row's own index. -/
def decayErrorBody (data : Observation) : PTm 2 :=
  decayAllowance data (pairT (var 0) (var 1))

private theorem decay_body_at (data : Observation) (i x : PTm n) :
    inst2 (decayErrorBody data) i x = decayAllowance data (pairT i x) := by
  simp only [decayErrorBody,inst2,subst_decayAllowance,subst_pairT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem decay_row_error (data : Observation) (y : PTm n) (h : Γ ⊢[PRAAx] rowClocks data y)
    (hp : Γ ⊢[PRAAx] le one (fstT y))
    (hj : Γ ⊢[PRAAx] lt (crossing (packet data) y) (N data y)) :
    Γ ⊢[PRAAx] distanceBounded (geometric data y) (negativeGeometric data y)
      (decayAllowance data y) (decayDenominator data (sndT y)) := by
  let t := fstT y
  let j := crossing (packet data) y
  let s := S data y
  let e := E data y
  let l := parameter data.logarithmClock y
  let K := parameter data.weightClock y
  let T := binaryLength t
  let k := parameter data.order y
  let v := power (entryLog data y) k
  let p : PTm 1 := fstT (var 0)
  let W := negativeWeight j s e t
  let U := normalizedWeight j s
  let D := succ s*unit K
  have atPrime : scalarAt p y = t := by simp only [t,p,scalarAt,subst_fstT,Syn.subst_var]
  have hp' : Γ ⊢[PRAAx] le one (scalarAt p y) := atPrime ▸ hp
  have hpT : Γ ⊢[PRAAx] le (scalarAt p y) (pw two T) := atPrime ▸ (binary_length_correct t).andE₁
  have obs : Γ ⊢[PRAAx] le (two+two*(e*j)) (unit l) :=
    le_trans (add_le_add_left _ (mul_le_mul_left two (mul_le_mul_left _ (le_of_lt hj))))
      h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have logs := prime_entry_log_sample_comparison (packedGrid data.grid) (packet data).horizon
    p y l (parameter data.logarithmHorizon y) T h.andE₁ hp' hpT hj
    h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ obs
  have logBound : Γ ⊢[PRAAx] bounded (entryLog data y) (T+two) one := logs.andE₂.andE₂
  have hv := bounded_power_integer (entryLog data y) (T+two) k logBound
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (Common.one_le_succ s) (unit_positive K)
  have rd := negative_weight_sampled_error (packedGrid data.grid) (packet data).horizon p y K
    h.andE₁ h.andE₂.andE₁ hp' hj
  dsimp only at rd
  rw [atPrime] at rd
  have er := distance_mul_left_one hD hv rd
  have den : decayDenominator data (sndT y) = D := by
    simp only [decayDenominator,D,s,K,parameter,packed_denominator_at]
  rw [den]
  have num : Γ ⊢[PRAAx] pw (T+two) k*(e*t*succ (rootWeight K (succ e) e t)) ≐
      decayAllowance data y := by dsimp only [decayAllowance,t,e,T,k,K]; ipra_ring
  exact distance_congr (qmul_commutative v U) (qmul_commutative v W) num (.eqRefl _) er

/-- The actual negative fold is paid by a sum that keeps the original
decaying Dirichlet weight, plus its upward rounding unit in each row. -/
theorem decaying_negative_fold_distance (data : Observation) (smoothing : SmoothingData) (x : PTm n)
    (hClocks : Γ ⊢[PRAAx] cutoffClocks data (scalarAt smoothing.cutoff x) x) :
    let K := scalarAt smoothing.cutoff x
    let w := arithmeticCoefficient smoothing
    Γ ⊢[PRAAx] distanceBounded
      (sum (weightedBody w (geometricBody data)) (succ K) x)
      (sum (weightedBody w (negativeBody data)) (succ K) x)
      (ap2 (sumF (weightedErrorBody w (decayErrorBody data))) (succ K) x) (decayDenominator data x) := by
  intro K w
  have hD : Γ ⊢[PRAAx] le one (decayDenominator data x) :=
    positive_product _ _ (Common.one_le_succ _) (unit_positive _)
  apply weighted_sum_distance_at_radii _ _ _ _ _ _ _ hD
  have input := input_clocks_of_cutoff data K x hClocks
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let X := Syn.shift x
  let y := pairT i X
  let Δ := lt i (Syn.shift (succ K))::Γ.map Fm.shift
  have row : Δ ⊢[PRAAx] rowClocks data y := .impE (Prf.allOpen input).wk Prf.hyp0
  have hd : Δ ⊢[PRAAx] le one (decayDenominator data (sndT y)) :=
    positive_product _ _ (Common.one_le_succ _) (unit_positive _)
  have er := masked_positive_pair_distance (geometric data y) (negativeGeometric data y)
    (fstT y) (crossing (packet data) y) (N data y) (decayAllowance data y)
    (decayDenominator data (sndT y)) hd
    (.impI (.impI (decay_row_error data y row.wk.wk Prf.hyp1 Prf.hyp0)))
  have den : Δ ⊢[PRAAx] decayDenominator data (sndT y) ≐ decayDenominator data X := by
    ipra_congr (decayDenominator data (var 0) : PTm 1) with [snd_pair i X] using [subst_decayDenominator]
  have got := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) den er
  simpa only [Syn.shift,subst_decayDenominator,geometric_at,negative_at,decay_body_at,Δ,X,i,y] using got

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderObservedEntryFold
