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

open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (dvd_fact)
open LeanProofs.IPRA.Probability.Independence (sum_scale)
open PrimeRemainderHarmonicBound (twistedResidue)

private def scalePower (data : Observation) (x : PTm n) : PTm n :=
  pw (scalarAt data.grid.scale x) (num 3)

private def roundedLogWeight (data : Observation) (x t : PTm n) : PTm n :=
  let E := scalePower data x
  let w := rootWeight (scalarAt data.weightClock x) (succ E) E t
  succ w*pw (binaryLength t+two) (scalarAt data.order x)

ipra_subst scalePower [subst_scalarAt,PTm.subst_num]
ipra_subst roundedLogWeight [subst_scalarAt,subst_scalePower,subst_rootWeight,subst_binaryLength]

/-- The cleared error after the reciprocal factorial denominator
has been canceled, still retaining the sampled Dirichlet weight. -/
def unscaledDecayErrorBody (data : Observation) (smoothing : SmoothingData) : PTm 2 :=
  let x := var 1
  let t := var 0
  let d := scalarAt smoothing.twist x
  let q := scalarAt smoothing.modulus x
  let M := scalarAt smoothing.mesh x
  let F := fact (scalarAt smoothing.horizon x)
  twistedResidue d q t*Lam wt t (pairT M F)*roundedLogWeight data x t

private theorem decay_error_read (data : Observation) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (decayErrorBody data) i x ≐ scalePower data x*i*roundedLogWeight data x i := by
  rw [decay_body_at]
  have read : Γ ⊢[PRAAx] decayAllowance data (pairT i x) ≐
      scalePower data (sndT (pairT i x))*fstT (pairT i x)*roundedLogWeight data
        (sndT (pairT i x)) (fstT (pairT i x)) := by
    simp only [decayAllowance,scalePower,roundedLogWeight,E,a,packed_scale_at,parameter]
    ipra_ring
  have hs : Γ ⊢[PRAAx] scalePower data (sndT (pairT i x)) ≐ scalePower data x := by
    ipra_congr (scalePower data (var 0) : PTm 1) with [snd_pair i x] using [subst_scalePower]
  have hw : Γ ⊢[PRAAx] roundedLogWeight data (sndT (pairT i x)) (fstT (pairT i x)) ≐
      roundedLogWeight data x i := by
    ipra_congr (roundedLogWeight data (var 0) (var 1) : PTm 2)
      with [snd_pair i x,fst_pair i x] using [subst_roundedLogWeight]
  exact read.eqTrans (congrMul (congrMul hs (fst_pair i x)) hw)

private theorem lam_weight_at (data : SmoothingData) (i x : PTm n) :
    inst2 (arithmeticCoefficient data) i x =
      twistedResidue (scalarAt data.twist x) (scalarAt data.modulus x) i*
        Lam wt i (pairT (scalarAt data.mesh x) (fact (scalarAt data.horizon x)))*
        quo (fact (scalarAt data.cutoff x)) i := by
  change Syn.subst ![i,x] (arithmeticCoefficient data) = _
  simp only [arithmeticCoefficient,twistedResidue,subst_inst2,scalarAt,
    PTm.subst_mul,PTm.subst_monus,PTm.subst_add,subst_ap2,subst_eqb,subst_pairT,
    Syn.subst_var,Syn.subst_subst,PTm.subst_succ,PTm.subst_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem unscaled_error_at (data : Observation) (smoothing : SmoothingData) (i x : PTm n) :
    inst2 (unscaledDecayErrorBody data smoothing) i x =
      twistedResidue (scalarAt smoothing.twist x) (scalarAt smoothing.modulus x) i*
        Lam wt i (pairT (scalarAt smoothing.mesh x) (fact (scalarAt smoothing.horizon x)))*
        roundedLogWeight data x i := by
  change Syn.subst ![i,x] (unscaledDecayErrorBody data smoothing) = _
  simp only [unscaledDecayErrorBody,twistedResidue,subst_roundedLogWeight,subst_inst2,scalarAt,
    PTm.subst_mul,PTm.subst_monus,PTm.subst_add,subst_ap2,subst_eqb,subst_pairT,
    Syn.subst_var,Syn.subst_subst,PTm.subst_succ,PTm.subst_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem decay_numerator_row (data : Observation) (smoothing : SmoothingData) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] le i (scalarAt smoothing.cutoff x)) :
    Γ ⊢[PRAAx] inst2 (weightedErrorBody (arithmeticCoefficient smoothing) (decayErrorBody data)) i x ≐
      (scalePower data x*fact (scalarAt smoothing.cutoff x))*inst2 (unscaledDecayErrorBody data smoothing) i x := by
  let K := scalarAt smoothing.cutoff x
  let a := scalePower data x
  let w := roundedLogWeight data x i
  let T := twistedResidue (scalarAt smoothing.twist x) (scalarAt smoothing.modulus x) i
  let L := Lam wt i (pairT (scalarAt smoothing.mesh x) (fact (scalarAt smoothing.horizon x)))
  have eq : inst2 (weightedErrorBody (arithmeticCoefficient smoothing) (decayErrorBody data)) i x =
      inst2 (arithmeticCoefficient smoothing) i x*inst2 (decayErrorBody data) i x := by
    simp only [weightedErrorBody,inst2,PTm.subst_mul]
  rw [eq,lam_weight_at,unscaled_error_at]
  refine (congrMul (.eqRefl _) (decay_error_read data i x)).eqTrans ?_
  change Γ ⊢[PRAAx] (T*L*quo (fact K) i)*(a*i*w) ≐ (a*fact K)*(T*L*w)
  refine .orE (lt_or_eq_of_le (zero_le i)) ?_ ?_
  · let Δ := lt zero i::Γ
    have pos : Δ ⊢[PRAAx] i ≐ succ (pred i) := Common.pos_of_one_le (Prf.hyp0 : Δ ⊢[PRAAx] le one i)
    have d := dvd_fact (le_congr pos (.eqRefl _) hi.wk)
    have recover : Δ ⊢[PRAAx] i*quo (fact K) i ≐ fact K :=
      (congrMul pos (congrAp2 quoF (.eqRefl _) pos)).eqTrans (eq_of_dvd d).eqSymm
    exact (by ipra_ring : Δ ⊢[PRAAx] (T*L*quo (fact K) i)*(a*i*w) ≐
      (a*(i*quo (fact K) i))*(T*L*w)).eqTrans
        (congrMul (congrMul (.eqRefl _) recover) (.eqRefl _))
  · let Δ := (zero ≐ i)::Γ
    have z : Δ ⊢[PRAAx] i ≐ zero := Prf.hyp0.eqSymm
    have zz : Δ ⊢[PRAAx] L ≐ zero := AnalyticNumberTheory.HarmonicLambda.lam_d0 wt z
    have left : Δ ⊢[PRAAx] (T*L*quo (fact K) i)*(a*i*w) ≐ zero :=
      (congrMul (.eqRefl _) (congrMul (congrMul (.eqRefl _) z) (.eqRefl _))).eqTrans (by ipra_ring)
    have right : Δ ⊢[PRAAx] (a*fact K)*(T*L*w) ≐ zero :=
      (congrMul (.eqRefl _) (congrMul (congrMul (.eqRefl _) zz) (.eqRefl _))).eqTrans (by ipra_ring)
    exact left.eqTrans right.eqSymm

/-- In the exact decaying-error numerator, the integer row index
cancels the reciprocal factorial multiplier. -/
theorem decay_error_numerator_factor (data : Observation) (smoothing : SmoothingData) (x : PTm n) :
    let K := scalarAt smoothing.cutoff x
    let W := weightedErrorBody (arithmeticCoefficient smoothing) (decayErrorBody data)
    Γ ⊢[PRAAx] ap2 (sumF W) (succ K) x ≐
      (scalePower data x*fact K)*ap2 (sumF (unscaledDecayErrorBody data smoothing)) (succ K) x := by
  intro K W
  apply sum_scale
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let X := Syn.shift x
  let Δ := lt i (Syn.shift (succ K))::Γ.map Fm.shift
  have ltI : Δ ⊢[PRAAx] lt i (succ (scalarAt smoothing.cutoff X)) := by
    simpa only [Δ,K,X,Syn.shift,subst_scalarAt,ConciseIPRA.PTm.subst_succ] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift (succ K)))
  simpa only [Δ,i,W,X,Syn.shift,subst_scalePower,subst_scalarAt,K,Products.fact,subst_ap2,PTm.subst_mul,
    ConciseIPRA.PTm.subst_zero]
    using decay_numerator_row data smoothing i X (Order.le_of_lt_succ ltI)

private def decayLogPower (data : Observation) (t x : PTm n) : PTm n :=
  pw (binaryLength t+two) (scalarAt data.order x)

ipra_subst decayLogPower [subst_scalarAt,subst_binaryLength,PTm.subst_num]

/-- The true sampled contribution and its one-unit root rounding charge
share the same original harmonic coefficient and local log radius. -/
def decayComponentBody (sampled : Bool) (data : Observation) (smoothing : SmoothingData) : PTm 2 :=
  let t := var 0
  let x := var 1
  let d := scalarAt smoothing.twist x
  let q := scalarAt smoothing.modulus x
  let M := scalarAt smoothing.mesh x
  let F := fact (scalarAt smoothing.horizon x)
  let E := scalePower data x
  let W := if sampled then rootWeight (scalarAt data.weightClock x) (succ E) E t else one
  twistedResidue d q t*Lam wt t (pairT M F)*W*decayLogPower data t x

theorem decay_component_at (sampled : Bool) (data : Observation) (smoothing : SmoothingData) (t x : PTm n) :
    inst2 (decayComponentBody sampled data smoothing) t x =
      twistedResidue (scalarAt smoothing.twist x) (scalarAt smoothing.modulus x) t*
        Lam wt t (pairT (scalarAt smoothing.mesh x) (fact (scalarAt smoothing.horizon x)))*
        (if sampled then rootWeight (scalarAt data.weightClock x) (succ (scalePower data x)) (scalePower data x) t
          else one)*pw (binaryLength t+two) (scalarAt data.order x) := by
  change Syn.subst ![t,x] (decayComponentBody sampled data smoothing) = _
  cases sampled <;> simp only [decayComponentBody,twistedResidue,subst_rootWeight,subst_scalePower,
    subst_decayLogPower,subst_inst2,scalarAt,PTm.subst_mul,PTm.subst_monus,PTm.subst_add,
    subst_ap2,subst_eqb,subst_pairT,Syn.subst_var,Syn.subst_subst,PTm.subst_succ,PTm.subst_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one,Bool.false_eq_true,if_false,if_true] <;> rfl

/-- Separate the actual decaying weighted series from its root rounding
charge at every finite cutoff. -/
theorem decay_error_split (data : Observation) (smoothing : SmoothingData) (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (unscaledDecayErrorBody data smoothing)) N x ≐
      ap2 (sumF (decayComponentBody true data smoothing)) N x+
      ap2 (sumF (decayComponentBody false data smoothing)) N x := by
  let f := decayComponentBody true data smoothing
  let g := decayComponentBody false data smoothing
  refine (sum_congr_bounded _ (PairedSum.mixB f g) x (pairT x x) N (.allI (.impI ?_))).eqTrans
    (PairedSum.sum_mix f g N x x)
  let X := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift N)::Γ.map Fm.shift
  have eq : Syn.shift (pairT x x) = pairT X X := by simp only [X,Syn.shift,subst_pairT]
  rw [eq]
  refine Prf.eqTrans ?_ (PairedSum.mix_at (Γ := Δ) f g i X X).eqSymm
  rw [unscaled_error_at,show inst2 f i X = _ by exact decay_component_at true data smoothing i X,
    show inst2 g i X = _ by exact decay_component_at false data smoothing i X]
  dsimp only [roundedLogWeight]
  simp only [Bool.false_eq_true,if_false,if_true]
  ipra_ring

open PrimeRemainderGeometricHinge (primeHinge lastCutoff prime_entry_before_horizon_iff)

private def positiveMask (i z : PTm n) : PTm n :=
  sel (sg (monus i zero)) z qzero

ipra_subst positiveMask [sel,sg,GaussianRationalHorner.subst_qzero,one,PTm.subst_succ,PTm.subst_zero]

/-- The sampled row with the positivity guard only. The first-entry
guard will be accounted for by the exact upper summation limit. -/
def directSampledBody (data : Observation) : PTm 2 :=
  let y := pairT (var 0) (var 1)
  positiveMask (fstT y) (sampled data y)

private theorem direct_sampled_at (data : Observation) (i x : PTm n) :
    let y := pairT i x
    inst2 (directSampledBody data) i x = positiveMask (fstT y) (sampled data y) := by
  simp only [directSampledBody,inst2,subst_sampled,subst_positiveMask,subst_pairT,
    subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem predecessor_at (p : PTm 1) (x : PTm n) :
    scalarAt (pred p) x = pred (scalarAt p x) := by
  simp only [scalarAt,pred,ConciseIPRA.PTm.subst_app]
  congr 1
  funext i
  fin_cases i
  rfl

private theorem packed_cutoff_at (data : Observation) (y : PTm n) :
    scalarAt (lastCutoff (packedGrid data.grid) (pred (packet data).horizon)) y =
      scalarAt (lastCutoff data.grid (pred data.length)) (sndT y) := by
  let h := (packet data).horizon
  have e : scalarAt (pred h) y = scalarAt (pred data.length) (sndT y) := by
    rw [predecessor_at,predecessor_at]
    exact congrArg pred (packed_horizon_at data.grid data.length y)
  have read (grid : Grid) (H : PTm 1) (x : PTm n) :
      let s := scalarAt grid.denominator x
      let e := pw (scalarAt grid.scale x) (num 3)
      scalarAt (lastCutoff grid H) x = quo (pw (pw (succ s) e) (scalarAt H x))
        (pw (pw s e) (scalarAt H x)) := by
    simp only [lastCutoff,primeHinge,scalarAt,subst_ap2,PTm.subst_num,PTm.subst_succ]
  rw [read,read,e,packed_denominator_at,packed_scale_at]

/-- The first entry occurs in the scan exactly up to its last included
integer cutoff, with the literal packed parameter read back. -/
theorem sampled_mask_iff (data : Observation) (i x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt data.length x)) :
    let y := pairT i x
    Γ ⊢[PRAAx] Fm.iff (lt (crossing (packet data) y) (N data y))
      (le i (scalarAt (lastCutoff data.grid (pred data.length)) x)) := by
  intro y
  have hS' : Γ ⊢[PRAAx] le one (S data y) := by
    have same : Γ ⊢[PRAAx] scalarAt data.grid.denominator x ≐ S data y := by
      rw [S,packed_denominator_at]
      ipra_congr (scalarAt data.grid.denominator (var 0) : PTm 1)
         with [(snd_pair i x).eqSymm] using [subst_scalarAt]
    exact le_congr (.eqRefl _) same hS
  have hN' : Γ ⊢[PRAAx] le one (N data y) := by
    have same : Γ ⊢[PRAAx] scalarAt data.length x ≐ N data y := by
      rw [N,packed_horizon_at]
      ipra_congr (scalarAt data.length (var 0) : PTm 1)
         with [(snd_pair i x).eqSymm] using [subst_scalarAt]
    exact le_congr (.eqRefl _) same hN
  have base := prime_entry_before_horizon_iff (packedGrid data.grid) (packet data).horizon (fstT (var 0)) y hS' hN'
  change Γ ⊢[PRAAx] Fm.iff (lt (crossing (packet data) y) (N data y))
    (le (scalarAt (fstT (var 0)) y)
      (scalarAt (lastCutoff (packedGrid data.grid) (pred (packet data).horizon)) y)) at base
  rw [packed_cutoff_at,show scalarAt (fstT (var 0)) y = fstT y by simp only [scalarAt,subst_fstT,Syn.subst_var]] at base
  have cutoff : Γ ⊢[PRAAx] scalarAt (lastCutoff data.grid (pred data.length)) (sndT y) ≐
      scalarAt (lastCutoff data.grid (pred data.length)) x := by
    ipra_congr (scalarAt (lastCutoff data.grid (pred data.length)) (var 0) : PTm 1)
      with [snd_pair i x] using [subst_scalarAt]
  refine .andI (.impI ?_) (.impI ?_)
  · exact le_congr (fst_pair i x).wk cutoff.wk (base.wk.iffMp Prf.hyp0)
  · exact base.wk.iffMpr (le_congr (fst_pair i x).eqSymm.wk cutoff.eqSymm.wk Prf.hyp0)

private theorem sampled_active_readback (data : Observation) (i x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt data.length x))
    (hi : Γ ⊢[PRAAx] le i (scalarAt (lastCutoff data.grid (pred data.length)) x)) :
    Γ ⊢[PRAAx] inst2 (sampledBody data) i x ≐ inst2 (directSampledBody data) i x := by
  rw [sampled_at,direct_sampled_at]
  let y := pairT i x
  have active := (sampled_mask_iff data i x hS hN).iffMpr hi
  have hz := sg_lt active
  change Γ ⊢[PRAAx] positiveMask (fstT y)
    (sel (sg (monus (N data y) (crossing (packet data) y))) (sampled data y) qzero) ≐
      positiveMask (fstT y) (sampled data y)
  ipra_congr (positiveMask (var 0) (var 1) : PTm 2)
    with [.eqRefl (fstT y),sel_one hz] using [subst_positiveMask]

private theorem sampled_inactive_zero (data : Observation) (i x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt data.length x))
    (hi : Γ ⊢[PRAAx] lt (scalarAt (lastCutoff data.grid (pred data.length)) x) i) :
    Γ ⊢[PRAAx] inst2 (sampledBody data) i x ≐ qzero := by
  rw [sampled_at]
  let y := pairT i x
  let j := crossing (packet data) y
  let H := N data y
  have stopped : Γ ⊢[PRAAx] le H j := by
    refine (lt_or_le j H).orE ?_ Prf.hyp0
    have impossible := (sampled_mask_iff data i x hS.wk hN.wk).iffMp Prf.hyp0
    exact le_lt_absurd _ impossible hi.wk
  have atZero : Γ ⊢[PRAAx] sel (sg (monus H j)) (sampled data y) qzero ≐ qzero :=
    sel_zero (sg_le stopped)
  have moved : Γ ⊢[PRAAx] positiveMask (fstT y) (sel (sg (monus H j)) (sampled data y) qzero) ≐
      positiveMask (fstT y) qzero := by
    ipra_congr (positiveMask (var 0) (var 1) : PTm 2)
      with [.eqRefl (fstT y),atZero] using [subst_positiveMask]
  exact moved.eqTrans ((lt_or_le zero (fstT y)).orE
    (sel_one (sg_lt Prf.hyp0)) (sel_zero (sg_le Prf.hyp0)))

open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right qadd_congr qzero_add)
open GaussianRationalLinearProduct (qadd_commutative)
open GaussianRationalFiniteSum (sum_index_congr sum_canonical subst_sum)

/-- The literal weighted sampled fold is the direct finite prefix at the
last row included in the original scan. The arithmetic coefficient is
kept at its original full-cutoff factorial normalization. -/
theorem sampled_fold_exact_prefix (data : Observation) (w : PTm 2) (U x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt data.length x))
    (hU : Γ ⊢[PRAAx] le (scalarAt (lastCutoff data.grid (pred data.length)) x) U) :
    let K := scalarAt (lastCutoff data.grid (pred data.length)) x
    Γ ⊢[PRAAx] sum (weightedBody w (sampledBody data)) (succ U) x ≐
      sum (weightedBody w (directSampledBody data)) (succ K) x := by
  intro K
  let A := succ K
  let D := monus (succ U) A
  let f := weightedBody w (sampledBody data)
  let g := weightedBody w (directSampledBody data)
  have atWeight (body : PTm 2) {n' : ℕ} (i x : PTm n') :
      inst2 (weightedBody w body) i x =
        qmul (StandardGaussianFiniteFolds.naturalPoint (inst2 w i x)) (inst2 body i x) := by
    simp only [weightedBody,inst2,GaussianRationalHorner.subst_qmul,StandardGaussianFiniteFolds.naturalPoint,
      GaussianRationalHorner.subst_ofGaussian,ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat,
      one,PTm.subst_succ,PTm.subst_zero]
  have xfers {i x : PTm (n+1)} {Δ : List (Fm PTm (n+1))}
      (hs : Δ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
      (hn : Δ ⊢[PRAAx] le one (scalarAt data.length x))
      (hk : Δ ⊢[PRAAx] le i (scalarAt (lastCutoff data.grid (pred data.length)) x)) :
      Δ ⊢[PRAAx] inst2 f i x ≐ inst2 g i x := by
    rw [show f = weightedBody w (sampledBody data) from rfl,
      show g = weightedBody w (directSampledBody data) from rfl,atWeight,atWeight]
    exact qmul_congr (.eqRefl _) (sampled_active_readback data i x hs hn hk)
  have head : Γ ⊢[PRAAx] sum f A x ≐ sum g A x := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let i : PTm (n+1) := var 0
    let X := Syn.shift x
    let Δ := lt i (Syn.shift A) :: Γ.map Fm.shift
    have hs : Δ ⊢[PRAAx] le one (scalarAt data.grid.denominator X) := by
      simpa only [X,Syn.shift,subst_scalarAt] using (Order.shift_one_le hS).wk
    have hn : Δ ⊢[PRAAx] le one (scalarAt data.length X) := by
      simpa only [X,Syn.shift,subst_scalarAt] using (Order.shift_one_le hN).wk
    have hk : Δ ⊢[PRAAx] le i (scalarAt (lastCutoff data.grid (pred data.length)) X) := by
      refine Order.le_of_lt_succ ?_
      simpa only [Δ,A,K,X,Syn.shift,subst_scalarAt,PTm.subst_succ] using
        (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift A))
    exact xfers hs hn hk
  let P : Fm PTm (n+1) :=
    sum f (Syn.shift A+var 0) (Syn.shift x) ≐ sum f (Syn.shift A) (Syn.shift x)
  have suffix : Γ ⊢[PRAAx] P.subst (Syn.inst D) := by
    refine qfIndUpTo D trivial ?_ ?_
    · simp only [P,Fm.subst_eq,subst_sum,PTm.subst_add,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact sum_index_congr f (add_zero _) (.eqRefl _)
    · simp only [P,Fm.subst_eq,subst_sum,PTm.subst_add,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      refine .impI ?_
      let i : PTm (n+1) := var 0
      let X := Syn.shift x
      let Z := Syn.shift A
      let Δ := lt i (Syn.shift D) :: P :: Γ.map Fm.shift
      have hs : Δ ⊢[PRAAx] le one (scalarAt data.grid.denominator X) := by
        simpa only [X,Syn.shift,subst_scalarAt] using (Order.shift_one_le hS).wk.wk
      have hn : Δ ⊢[PRAAx] le one (scalarAt data.length X) := by
        simpa only [X,Syn.shift,subst_scalarAt] using (Order.shift_one_le hN).wk.wk
      have hk : Δ ⊢[PRAAx] lt (scalarAt (lastCutoff data.grid (pred data.length)) X) (Z+i) := by
        change Δ ⊢[PRAAx] le (succ (scalarAt (lastCutoff data.grid (pred data.length)) X)) (Z+i)
        simpa only [A,K,X,Z,Syn.shift,subst_scalarAt,PTm.subst_succ] using
          (le_add_right Z i : Δ ⊢[PRAAx] le Z (Z+i))
      have row : Δ ⊢[PRAAx] inst2 f (Z+i) X ≐ qzero := by
        rw [show f = weightedBody w (sampledBody data) from rfl,atWeight]
        exact (qmul_congr (.eqRefl _) (sampled_inactive_zero data _ X hs hn hk)).eqTrans (qmul_zero_right _)
      have ih : Δ ⊢[PRAAx] sum f (Z+i) X ≐ sum f Z X := Prf.hyp1
      exact (sum_index_congr f (add_succ Z i) (.eqRefl X)).eqTrans ((GaussianRationalFiniteSum.sum_succ f (Z+i) X).eqTrans
        ((qadd_congr ih row).eqTrans ((qadd_commutative _ _).eqTrans (qzero_add _ (sum_canonical f Z X)))))
  have clipped : Γ ⊢[PRAAx] sum f (A+D) x ≐ sum f A x := by
    simpa only [P,Fm.subst_eq,subst_sum,PTm.subst_add,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using suffix
  exact (sum_index_congr f (eq_add_of_le (Order.succ_le_succ hU)) (.eqRefl x)).eqTrans (clipped.eqTrans head)

/-- Every positive index in the direct prefix is the original fractional
Dirichlet sample at (E+1)/E times its chosen logarithm power. -/
theorem direct_sampled_positive (data : Observation) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] inst2 (directSampledBody data) i x ≐
      qmul (normalizedSample (scalarAt data.weightClock x) (pw (scalarAt data.grid.scale x) (num 3)) i)
        (power (ComplexPhase.logSample (clock (scalarAt data.logarithmClock x)) i) (scalarAt data.order x)) := by
  rw [direct_sampled_at]
  let y := pairT i x
  have first : Γ ⊢[PRAAx] fstT y ≐ i := fst_pair i x
  have second : Γ ⊢[PRAAx] sndT y ≐ x := snd_pair i x
  have yPos : Γ ⊢[PRAAx] lt zero (fstT y) := le_congr (.eqRefl _) first.eqSymm hi
  refine (sel_one (sg_lt yPos)).eqTrans ?_
  have read : Γ ⊢[PRAAx] sampled data y ≐
      qmul (normalizedSample (scalarAt data.weightClock (sndT y)) (scalePower data (sndT y)) (fstT y))
        (power (ComplexPhase.logSample (clock (scalarAt data.logarithmClock (sndT y))) (fstT y))
          (scalarAt data.order (sndT y))) := by
    simp only [sampled,scalePower,E,a,parameter,packed_scale_at]
    exact .eqRefl _
  refine read.eqTrans ?_
  change Γ ⊢[PRAAx]
    qmul (normalizedSample (scalarAt data.weightClock (sndT y)) (scalePower data (sndT y)) (fstT y))
      (power (ComplexPhase.logSample (clock (scalarAt data.logarithmClock (sndT y))) (fstT y))
        (scalarAt data.order (sndT y))) ≐
    qmul (normalizedSample (scalarAt data.weightClock x) (scalePower data x) i)
      (power (ComplexPhase.logSample (clock (scalarAt data.logarithmClock x)) i) (scalarAt data.order x))
  ipra_congr
    (qmul (normalizedSample (scalarAt data.weightClock (var 0)) (scalePower data (var 0)) (var 1))
      (power (ComplexPhase.logSample (clock (scalarAt data.logarithmClock (var 0))) (var 1))
        (scalarAt data.order (var 0))) : PTm 2)
    with [second,first] using [subst_normalizedSample,subst_scalarAt,subst_scalePower,
      ComplexPhase.subst_logSample,GaussianHarmonicLogarithmName.subst_clock,GaussianRationalReciprocal.subst_power]

/-- The last included integer cutoff fits within the full cutoff used by
the prime evaluator's arithmetic coefficient. -/
theorem active_cutoff_le_full (grid : Grid) (horizonTerm : PTm 1) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt horizonTerm x)) :
    Γ ⊢[PRAAx] le (scalarAt (lastCutoff grid (pred horizonTerm)) x)
      (scalarAt (lastCutoff grid horizonTerm) x) := by
  let p := lastCutoff grid (pred horizonTerm)
  let h := primeHinge grid horizonTerm p
  let K := scalarAt p x
  let N := scalarAt horizonTerm x
  let A := pw (scalarAt h.smallBase x) N
  let B := pw (scalarAt h.largeBase x) N
  have entered : Γ ⊢[PRAAx] lt (crossing h x) N :=
    (prime_entry_before_horizon_iff grid horizonTerm p x hS hN).iffMpr (le_refl K)
  have cover : Γ ⊢[PRAAx] le (K*A) B :=
    PrimeRemainderGeometricHinge.prime_entry_at_boundary grid horizonTerm p x entered
  have dPos : Γ ⊢[PRAAx] le one A := by
    simp only [A,h,primeHinge,scalarAt,subst_ap2,PTm.subst_num]
    exact pw_one_le (pw_one_le hS _) N
  have result : Γ ⊢[PRAAx] le K (quo B A) :=
    Division.le_quo_of_mul_le (Common.pos_of_one_le dPos)
      (le_congr (mul_comm _ _) (.eqRefl _) cover)
  simpa only [p,K,N,A,B,h,lastCutoff,primeHinge,scalarAt,subst_ap2,PTm.subst_num,PTm.subst_succ] using result

/-- The exact mask removal at the prime evaluator's literal full bounds
uses the same original normalization throughout. -/
theorem sampled_fold_full_prefix (data : Observation) (w : PTm 2) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le one (scalarAt data.length x)) :
    Γ ⊢[PRAAx] sum (weightedBody w (sampledBody data))
      (succ (scalarAt (lastCutoff data.grid data.length) x)) x ≐
      sum (weightedBody w (directSampledBody data))
        (succ (scalarAt (lastCutoff data.grid (pred data.length)) x)) x :=
  sampled_fold_exact_prefix data w (scalarAt (lastCutoff data.grid data.length) x) x hS hN
    (active_cutoff_le_full data.grid data.length x hS hN)


/-- At order zero both original geometric observation rows retain their
actual first-entry mask and have no logarithm-power factor. -/
theorem signed_zeroth_entry_at (negative : Bool) (data : Observation) (i x : PTm n)
    (hOrder : Γ ⊢[PRAAx] scalarAt data.order x ≐ zero) :
    let y := pairT i x
    let h := packedPrimeHinge data.grid data.length
    let j := crossing h y
    let H := scalarAt h.horizon y
    let S := scalarAt data.grid.denominator (sndT y)
    let E := pw (scalarAt data.grid.scale (sndT y)) (num 3)
    let W := if negative then negativeWeight j S E (fstT y) else normalizedWeight j S
    Γ ⊢[PRAAx] inst2 (if negative then negativeBody data else geometricBody data) i x ≐
      sel (sg (monus (fstT y) zero)) (sel (sg (monus H j)) W qzero) qzero := by
  intro y h j H s e W
  have atPow : Γ ⊢[PRAAx] power (entryLog data y) (parameter data.order y) ≐ qone := by
    have read : Γ ⊢[PRAAx] parameter data.order y ≐ scalarAt data.order x :=
      Prf.eqCongr data.order (fun _ => snd_pair i x)
    have z := read.eqTrans hOrder
    have powerRead : Γ ⊢[PRAAx] power (entryLog data y) (parameter data.order y) ≐ power (entryLog data y) zero := by
      ipra_congr (power (var 0) (var 1) : PTm 2) with [.eqRefl _,z] using [GaussianRationalReciprocal.subst_power]
    exact powerRead.eqTrans (GaussianRationalReciprocal.power_zero _)
  have masked (P Q : PTm n) (e : Γ ⊢[PRAAx] P ≐ Q) :
      Γ ⊢[PRAAx] mask (fstT y) j H P ≐ mask (fstT y) j H Q := by
    ipra_congr (mask (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl _,.eqRefl _,.eqRefl _,e]
      using [subst_mask]
  cases negative
  · let U := normalizedWeight j s
    have shape : geometric data y = qmul U (power (entryLog data y) (parameter data.order y)) := by
      simp only [geometric,U,j,s,h,packet,S,packed_denominator_at]
    have hw : Γ ⊢[PRAAx] GaussianRationalHorner.canonical U := RationalGaussianEmbedding.embed_canonical _
    have update : Γ ⊢[PRAAx] qmul U (power (entryLog data y) (parameter data.order y)) ≐ U :=
      (qmul_congr (.eqRefl U) atPow).eqTrans (qmul_one_right U hw)
    rw [show (if false then negativeBody data else geometricBody data) = geometricBody data from rfl, geometric_at, shape]
    exact masked _ _ update
  · let U := negativeWeight j s e (fstT y)
    have shape : negativeGeometric data y = qmul U (power (entryLog data y) (parameter data.order y)) := by
      simp only [negativeGeometric,U,j,s,e,h,packet,S,E,a,packed_denominator_at,packed_scale_at]
    have hw : Γ ⊢[PRAAx] GaussianRationalHorner.canonical U := RationalGaussianEmbedding.embed_canonical _
    have update : Γ ⊢[PRAAx] qmul U (power (entryLog data y) (parameter data.order y)) ≐ U :=
      (qmul_congr (.eqRefl U) atPow).eqTrans (qmul_one_right U hw)
    rw [show (if true then negativeBody data else geometricBody data) = negativeBody data from rfl, negative_at, shape]
    exact masked _ _ update

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderObservedEntryFold
