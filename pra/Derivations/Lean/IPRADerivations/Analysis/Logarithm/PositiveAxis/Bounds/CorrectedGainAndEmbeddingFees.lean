import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeTable
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.SignedPlaceReadingAndTransfer
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.DenominatorExponent
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Foundations.ProjectionAllowanceAndGainSettlement
import IPRADerivations.Foundations.SignedWeightedColumns
import IPRADerivations.Probability.Independence
import IPRADerivations.Probability.Lotus

/-! # Corrected gain tables, optimal gain ceilings, and blended embedding fees

Extracts and generalizes to arbitrary arity `n` (with `Δ : List (Fm PTm 1)`
specializations where `var 0` is fixed) strictly outside `GRH/` with zero
`GRH/` imports:
1. `column_gain`, `common_scale`, and `cleared_column_gain`
   (`TerminalGainColumnBudget`, `TerminalGainCommonScale`).
2. `gainCharge`, `gain_price`, `gain_from_column`, `gainHarmonic`, and
   `gain_paid` (`TerminalGainPrice`).
3. `floor_maximal`, `gainCredit`, `optimalGainExponent`,
   `optimalGainExponent_fits`, and `optimalGainExponent_greatest`
   (`TerminalGainCeiling`).
4. `correctedGainTests`, `correctedGain_active`, and
   `correctedGain_signedBounds` (`TerminalCorrectedGain`).
5. `correctedFeeCost` and `corrected_placeBalance_paid`
   (`TerminalCorrectedPrice.{cost,paid}`).
6. `embeddingRows`, `embeddingPacket`, `embedding_averaged`, and
   `embedding_local_bound` (`TerminalEmbeddingMean`).
7. `embeddingPackets`, `valuation_nonneg_outside`, and
   `embedding_correctedGainTests` (`TerminalEmbeddingSource`).
8. `embeddingAmount`, `embeddingBlend`, `embeddingLift`,
   `embeddingBlend_at`, `embeddingBlend_combined`,
   `embeddingBlend_fees_at_prime`, `embeddingBlend_paid`, and
   `exactFeeBudget_blended_paid` (`TerminalEmbeddingCost` + `exactFeeBudget`). -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees

open_ipra
open _root_.LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open _root_.LeanProofs.IPRA.Analysis.PolynomialBisection
  (zle_refl zle_scale zle_scale_cancel zle_trans)
open _root_.LeanProofs.IPRA.Analysis.Products (fact)
open _root_.LeanProofs.IPRA.Analysis.RationalPrimeValuation
  (value value_nonnegative_of_lt)
open _root_.LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf subst_denominatorOf)
open _root_.LeanProofs.IPRA.Analysis.SignedPlaceReadingAndTransfer
  (ArchRates exactFeeBudget exactFeeBudget_fits_and_paid placeBalance placeDebit
   placeMesh place_transfer)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
  (signedBounds signedCap)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaWindowSelection.Grid
  (scalarAt subst_scalarAt)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPrice (at_variable)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedGain
  (net net_at aggregate)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingCost
  (exchange)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingMean (total)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource (fees fees_at)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainFold
  (net_gain_le rounded roundedWeighted weighted)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainRounding
  (floor floor_bounds)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainTable
  (horizon initial padding subst_table table)
open _root_.LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight
  (column column_reads mass_eq reads size weight_eq)
open _root_.LeanProofs.IPRA.Foundations.HeightBudgetsAndVolumeCancellation (HeightBudget)
open _root_.LeanProofs.IPRA.Foundations.ProjectionAllowanceAndGainSettlement
  (adjust_gainTarget gainTarget)
open _root_.LeanProofs.IPRA.Foundations.SignedSumScale (sum_scale)
open _root_.LeanProofs.IPRA.IntOrder (zle_congr)
open _root_.LeanProofs.IPRA.Probability.Independence (cm_pt)
open _root_.LeanProofs.IPRA.Probability.Lotus (cmB sum_const_mul)
open _root_.LeanProofs.IPRA.SumTactics (inst2_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

-- ============================================================================
-- Section 1: Weighted local column gains (`TerminalGainColumnBudget` / `CommonScale`)
-- ============================================================================

/-- With losses bounded by `E` and rounding divisors bounded by `B`, the net
weighted gain is bounded by `roundedWeighted ⟨g, l⟩ d w`. -/
theorem column_gain (g l d w : PTm 2) (N x E B : PTm n)
    (positive : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ le one (inst2 d (var 0) (Syn.shift x))))
    (loss : Γ ⊢[PRAAx] le (ap2 (sumF (l * w)) N x) E)
    (charge : Γ ⊢[PRAAx] le (ap2 (sumF (d * w)) N x) B) :
    let gain := ap2 (sumF (g * w)) N x
    let tot := (roundedWeighted ⟨g, l⟩ d w).sum N x
    Γ ⊢[PRAAx] zle (ZT.ofNat gain - ZT.ofNat E - ZT.ofNat B)
      (ZT.ofNat tot.pos - ZT.ofNat tot.neg) := by
  intro gain tot
  have h := net_gain_le (⟨g, l⟩ : ZB) d w N x B positive charge
  apply zle_of_comb (zsl h + sl loss) ?_ (nn_add (nn_zsl h) (nn_sl loss))
  simp only [zsl_def, sl_def, ZT.toZ_sub, ZT.toZ_ofNat, ZB.toZ_sum, weighted, gain]
  dsimp only [tot, ZB.sum]
  ring

/-- Pull a constant denominator `D` out of `roundedWeighted`. -/
theorem common_scale (a : ZB) (d w : PTm 2) (N x D : PTm n)
    (hd : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 d (var 0) (Syn.shift x) ≐ Syn.shift D))) :
    Γ ⊢[PRAAx] ZT.eq ((roundedWeighted a d w).sum N x)
      (ZT.ofNat D * (weighted (rounded a d) w).sum N x) := by
  apply ZT.derive
  rw [ZT.toZ_mul]
  refine sum_scale (roundedWeighted a d w) (weighted (rounded a d) w) N x x (ZT.ofNat D) ?_
  ipra_enter [small]
  have read := hd.allOpen.wk.impE small
  simp only [Syn.shift] at read
  apply ZT.derive
  simp only [roundedWeighted, weighted, ZB.toZ_val, inst2_mul, ZT.toZ_mul,
    ZT.toZ_ofNat, Q.mk_mul, map_mul]
  rw [natEq read]
  ring

/-- Cleared column gain bound at a common denominator `D ≥ 1`. -/
theorem cleared_column_gain (g l d w : PTm 2) (N x D E B : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hd : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 d (var 0) (Syn.shift x) ≐ Syn.shift D)))
    (loss : Γ ⊢[PRAAx] le (ap2 (sumF (l * w)) N x) E)
    (charge : Γ ⊢[PRAAx] le (ap2 (sumF (d * w)) N x) B) :
    let gain := ap2 (sumF (g * w)) N x
    Γ ⊢[PRAAx] zle (ZT.ofNat gain - ZT.ofNat E - ZT.ofNat B)
      (ZT.ofNat D * (weighted (rounded ⟨g, l⟩ d) w).sum N x) := by
  intro gain
  have pos : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ le one (inst2 d (var 0) (Syn.shift x))) := by
    ipra_enter [small] with [positive := hD]
    exact le_congr (.eqRefl _) (hd.allOpen.wk.impE small).eqSymm positive
  have h := column_gain g l d w N x E B pos loss charge
  have scale := ZT.toZ_eq (common_scale (⟨g, l⟩ : ZB) d w N x D hd)
  apply zle_of_comb (zsl h) ?_ (nn_zsl h)
  rw [zsl_def, ← scale]
  let tot := (roundedWeighted ⟨g, l⟩ d w).sum N x
  have read : ZT.toZ Γ tot = ZT.toZ Γ (ZT.ofNat tot.pos - ZT.ofNat tot.neg) := by
    rw [ZT.toZ_sub, ZT.toZ_ofNat, ZT.toZ_ofNat]
    rfl
  exact congrArg (fun z => z - ZT.toZ Γ (ZT.ofNat gain - ZT.ofNat E - ZT.ofNat B)) read

-- ============================================================================
-- Section 2: Gain pricing (`TerminalGainPrice`)
-- ============================================================================

def gainCharge (a : ZB) (N x D : PTm n) : PTm n := (num 10 + num 4 * size a N x) * D

/-- Transfer a lower bound on a weighted signed gain sum to `placeBalance`. -/
theorem gain_price (a : ZB) (w : PTm 2) (N C x D S m M L E : PTm n) (v b : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] le N C) (hM : Γ ⊢[PRAAx] le one M) (hL : Γ ⊢[PRAAx] le (M * N) L)
    (paid : Γ ⊢[PRAAx] le (gainCharge a N x D) (E * M))
    (logs : Γ ⊢[PRAAx] reads w M L N x)
    (gain : Γ ⊢[PRAAx] zle (gainTarget S (fact L) E v b) (ZT.ofNat D * (weighted a w).sum N x)) :
    let T := table a N C x
    let R := placeMesh T C m D
    Γ ⊢[PRAAx] placeBalance T C S D R (R * C) v b := by
  intro T R
  have eq : Γ ⊢[PRAAx] placeDebit T C D ≐ gainCharge a N x D :=
    congrMul (congrAdd (.eqRefl _) (congrMul (.eqRefl _)
      ((one_mul _).eqTrans (mass_eq a N C x h)))) (.eqRefl _)
  refine place_transfer T C S D m M L E v b hD hm hM (horizon a N C x M L hL)
    (le_congr eq.eqSymm (.eqRefl _) paid) ?_
  unfold gainTarget at gain
  apply zle_of_comb (zsl gain) ?_ (nn_zsl gain)
  simp only [T, zsl_def, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, ZT.toZ_ofNat,
    ZT.toZ_eq (weight_eq a w N C x M L h logs), ZT.toZ_neg, Q.mk_mul, map_mul]
  ring

/-- Derive the weighted gain lower bound from a column gain estimate at divisor `Q ≥ 1`. -/
theorem gain_from_column (g l d w : PTm 2) (N x D Q U V : PTm n) (b : ZT n)
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hd : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 d (var 0) (Syn.shift x) ≐ Syn.shift Q)))
    (loss : Γ ⊢[PRAAx] le (ap2 (sumF (l * w)) N x) U)
    (rounding : Γ ⊢[PRAAx] le (ap2 (sumF (d * w)) N x) V)
    (required : Γ ⊢[PRAAx] zle (ZT.ofNat Q * b)
      (ZT.ofNat D * (ZT.ofNat (ap2 (sumF (g * w)) N x) - ZT.ofNat U - ZT.ofNat V))) :
    Γ ⊢[PRAAx] zle b (ZT.ofNat D * (weighted (rounded ⟨g, l⟩ d) w).sum N x) := by
  have paid := zle_trans required (zle_scale D (cleared_column_gain g l d w N x Q U V hQ hd loss rounding))
  apply zle_scale_cancel hQ
  ipra_zle zsl paid

def gainHarmonic (a : ZB) (N D : PTm 1) : PTm 2 :=
  let M := gainCharge a N (var 0) D
  column M (M * N)

/-- Specialized `gain_price` at the canonical harmonic mesh `M = gainCharge a N (var 0) D`. -/
theorem gain_paid (a : ZB) (N C D S m : PTm 1) (v b : ZT 1) {Δ : List (Fm PTm 1)}
    (hD : Δ ⊢[PRAAx] le one D) (hm : Δ ⊢[PRAAx] le one m) (h : Δ ⊢[PRAAx] le N C)
    (gain : Δ ⊢[PRAAx] zle (gainTarget S (fact (gainCharge a N (var 0) D * N)) one v b)
      (ZT.ofNat D * (weighted a (gainHarmonic a N D)).sum N (var 0))) :
    let T := table a N C (var 0)
    let R := placeMesh T C m D
    Δ ⊢[PRAAx] placeBalance T C S D R (R * C) v b := by
  let M := gainCharge a N (var 0) D
  have pos : Δ ⊢[PRAAx] le one M := by ipra_pos using [M, gainCharge]
  have logs := column_reads (Γ := Δ) M (M * N) N (var 0)
  rw [at_variable, at_variable] at logs
  exact gain_price a _ N C (var 0) D S m M (M * N) one v b hD hm h pos (le_refl _)
    (le_congr (.eqRefl _) (one_mul M).eqSymm (le_refl _)) logs gain

-- ============================================================================
-- Section 3: Optimal gain ceilings (`TerminalGainCeiling`)
-- ============================================================================

/-- Maximality of `floor a D` for `D * u ≤ a`. -/
theorem floor_maximal (a u : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat D * u) a) :
    Γ ⊢[PRAAx] zle u (floor a D) := by
  let A := a.pos + monus (a.neg * D) a.neg
  have shift := eq_add_of_le (le_congr (Common.mul_one_right a.neg) (.eqRefl _)
    (mul_le_mul_left a.neg hD))
  have clear : Γ ⊢[PRAAx] le (D * (u.pos + a.neg)) (A + D * u.neg) := by
    apply le_of_comb (zsl h) ?_ (nn_zsl h)
    have e := natEq shift
    rw [zsl_def, ZT.toZ_mul, ZT.toZ_ofNat]
    simp only [A, ZT.toZ, Q.mk_add, Q.mk_mul, map_add, map_mul] at e ⊢
    linear_combination -e
  have next : Γ ⊢[PRAAx] lt A (D * succ (quo A D)) := Division.lt_mul_succ_quo (Common.pos_of_one_le hD)
  change Γ ⊢[PRAAx] le (u.pos + a.neg) (quo A D + u.neg)
  ipra_cases (lt_or_le (quo A D + u.neg) (u.pos + a.neg)) as [bad, ok] with [clear, next]
  · refine le_lt_absurd _ clear ?_
    change _ ⊢[PRAAx] le (succ (A + D * u.neg)) (D * (u.pos + a.neg))
    ipra_le sl next + 𝔞 D * sl bad
  · exact ok

def gainCredit (D L : PTm n) (g : ZT n) : ZT n := ZT.ofNat D * g - ZT.ofNat (two * fact L)

def optimalGainExponent (S D L : PTm n) (g b : ZT n) : ZT n :=
  b - ZT.ofNat one + floor (gainCredit D L g) (S * fact L)

/-- The optimal gain exponent satisfies `gainTarget S (fact L) one (optimal) b ≤ D * g`. -/
theorem optimalGainExponent_fits (S D L : PTm n) (g b : ZT n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] zle (gainTarget S (fact L) one (optimalGainExponent S D L g b) b) (ZT.ofNat D * g) := by
  have h := (floor_bounds (gainCredit D L g) (S * fact L)
    (Common.one_le_mul _ _ hS (factorial_positive L))).andE₁
  unfold gainTarget optimalGainExponent
  unfold gainCredit at h ⊢
  ipra_zle zsl h

/-- Any exponent `v` satisfying `gainTarget S (fact L) one v b ≤ D * g` is at most `optimalGainExponent`. -/
theorem optimalGainExponent_greatest (S D L : PTm n) (g b v : ZT n) (hS : Γ ⊢[PRAAx] le one S)
    (h : Γ ⊢[PRAAx] zle (gainTarget S (fact L) one v b) (ZT.ofNat D * g)) :
    Γ ⊢[PRAAx] zle v (optimalGainExponent S D L g b) := by
  have hv : Γ ⊢[PRAAx] zle (ZT.ofNat (S * fact L) * (v + ZT.ofNat one - b)) (gainCredit D L g) := by
    unfold gainTarget at h
    unfold gainCredit
    ipra_zle zsl h
  have lower := floor_maximal _ _ _ (Common.one_le_mul _ _ hS (factorial_positive L)) hv
  unfold optimalGainExponent
  ipra_zle zsl lower

-- ============================================================================
-- Section 4: Corrected gain tables (`TerminalCorrectedGain` / `CorrectedPrice`)
-- ============================================================================

def correctedGainTests (a E : ZB) (c : PTm 1) (q S m N C x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C) ⟶ prime (var 0) ⟶
    ((lt (var 0) (Syn.shift N) ⟶
      zle (-(ZT.ofNat (Syn.shift S) * value (var 0) (Syn.shift q)))
        (ZT.ofNat (Syn.shift m) * (E.val (var 0) (Syn.shift x) -
          ZT.ofNat (scalarAt c (Syn.shift x)) * a.val (var 0) (Syn.shift x)))) ⋏
     (le (Syn.shift N) (var 0) ⟶
      zle (ZT.ofNat zero) (value (var 0) (Syn.shift q)))))

theorem correctedGain_active (a E : ZB) (c : PTm 1) (p N C x : PTm n)
    (hi : Γ ⊢[PRAAx] lt p N) (h : Γ ⊢[PRAAx] le N C) :
    Γ ⊢[PRAAx] ZT.eq (signedCap (table (net a E c) N C x) p)
      (E.val p x - ZT.ofNat (scalarAt c x) * a.val p x) := by
  have r := initial (net a E c) N C p x hi h
  apply ZT.derive
  rw [ZT.toZ_sub]
  have f := ZT.toZ_eq (net_at (Γ := Γ) a E c p x)
  rw [ZT.toZ_sub] at f
  simp only [ZT.toZ, ZB.val] at f ⊢
  rw [natEq r.andE₁, natEq r.andE₂]
  linear_combination -f

theorem correctedGain_signedBounds (a E : ZB) (c : PTm 1) (q S m N C x : PTm n)
    (hN : Γ ⊢[PRAAx] le N C) (h : Γ ⊢[PRAAx] correctedGainTests a E c q S m N C x) :
    Γ ⊢[PRAAx] signedBounds (table (net a E c) N C x) C q S m := by
  unfold signedBounds
  ipra_enter [hi, hp] with [hN] using [subst_table]
  ipra_scope p sh Δ shifting [q, S, m, N, C, x]
  have test := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_cases (lt_or_le p N') as [early, late] with [hi, hN, test]
  · have eq := correctedGain_active a E c p N' C' x' early hN
    exact zle_congr rfl (by
      rw [ZT.toZ_mul, ZT.toZ_mul]
      exact congrArg (_ * ·) (ZT.toZ_eq eq).symm) (test.andE₁.impE early)
  · have eq := padding (net a E c) N' C' p x' hi late
    have pos := test.andE₂.impE late
    have zeroCap : (le N' p :: Δ) ⊢[PRAAx] ZT.eq (signedCap (table (net a E c) N' C' x') p) (ZT.ofNat zero) := by
      apply ZT.derive
      unfold ZT.toZ
      rw [natEq eq.andE₁, natEq eq.andE₂]
      rfl
    have v : (le N' p :: Δ) ⊢[PRAAx] zle (-(ZT.ofNat S' * value p q')) (ZT.ofNat m' * ZT.ofNat zero) := by
      ipra_zle 𝔞 S' * zsl pos
    exact zle_congr rfl (by
      rw [ZT.toZ_mul, ZT.toZ_mul]
      exact congrArg (_ * ·) (ZT.toZ_eq zeroCap).symm) v

def correctedFeeCost (E : ZB) (N S D M L : PTm 1) (δ : ZT 1) : Fm PTm 1 :=
  zle (ZT.ofNat D * (weighted E (column M L)).sum N (var 0)) (ZT.ofNat (S * fact L) * δ)

/-- Price a corrected net table `net a E S` at the same harmonic mesh as `a`. -/
theorem corrected_placeBalance_paid (a E : ZB) (N C S m D M L : PTm 1) (v δ b : ZT 1)
    {Δ : List (Fm PTm 1)}
    (hs : Δ ⊢[PRAAx] le one S) (hm : Δ ⊢[PRAAx] le one m) (hD : Δ ⊢[PRAAx] le one D)
    (h : Δ ⊢[PRAAx] le N C) (hM : Δ ⊢[PRAAx] le one M) (hL : Δ ⊢[PRAAx] le (M * N) L)
    (funded : Δ ⊢[PRAAx] le (gainCharge (net a E S) N (var 0) D) M)
    (arch : Δ ⊢[PRAAx] zle (gainTarget one (fact L) one (v + δ) b)
      (ZT.ofNat D * (weighted a (column M L)).sum N (var 0)))
    (finite : Δ ⊢[PRAAx] correctedFeeCost E N S D M L δ) :
    let T := table (net a E S) N C (var 0)
    let R := placeMesh T C m D
    Δ ⊢[PRAAx] placeBalance T C S D R (R * C) v b := by
  intro T R
  have logs := column_reads (Γ := Δ) M L N (var 0)
  simp only [at_variable] at logs
  have eq := aggregate (Γ := Δ) a E S (column M L) N (var 0)
  rw [at_variable] at eq
  refine gain_price (net a E S) (column M L) N C (var 0) D S m M L one v b hD hm h hM hL
    (le_congr (.eqRefl _) (one_mul M).eqSymm funded) logs ?_
  exact zle_congr rfl (by rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq eq])
    (adjust_gainTarget S D (fact L) v δ b _ _ hs arch finite)

-- ============================================================================
-- Section 5: Local embedding averages and packets (`TerminalEmbeddingMean` / `Source`)
-- ============================================================================

def embeddingRows (A E : ZB) (w : PTm 2) (m y : PTm n) (K : ZT n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ le one (inst2 w (var 0) (Syn.shift y)) ⟶
    zle (K.subst fun i => var i.succ)
      (A.val (var 0) (Syn.shift y) + E.val (var 0) (Syn.shift y)))

def embeddingPacket (A E : ZB) (w : PTm 2) (q F m p y : PTm n) (g : ZT n) : Fm PTm n :=
  ap2 (sumF w) m y ≐ m ⋏
    ZT.eq (total A w m y) (ZT.ofNat F * value p q) ⋏
    embeddingRows A E w m y (ZT.ofNat F * g)

private def embSide (w a e : PTm 2) := mixB (cmB w) (addBody (a * w) (e * w))
private def embArgs (k y : PTm n) := pairT (pairT k y) y

private theorem embTerm (w a e : PTm 2) (i k y : PTm n) :
    Γ ⊢[PRAAx] inst2 (embSide w a e) i (embArgs k y) ≐
      k * inst2 w i y + (inst2 a i y * inst2 w i y + inst2 e i y * inst2 w i y) := by
  refine (mix_at _ _ _ _ _).eqTrans (congrAdd (cm_pt _ _ _ _) ?_)
  rw [inst2_addBody, inst2_mul, inst2_mul]
  exact .eqRefl _

private theorem embSum (w a e : PTm 2) (m k y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (embSide w a e)) m (embArgs k y) ≐
      k * ap2 (sumF w) m y + (ap2 (sumF (a * w)) m y + ap2 (sumF (e * w)) m y) :=
  (sum_mix _ _ _ _ _).eqTrans (congrAdd (sum_const_mul _ _ _ _) (sum_add _ _ _ _))

private theorem embRow (K A E : ZT n) (w : PTm n)
    (h : Γ ⊢[PRAAx] le one w ⟶ zle K (A + E)) :
    Γ ⊢[PRAAx] le (K.pos * w + (A.neg * w + E.neg * w)) (K.neg * w + (A.pos * w + E.pos * w)) := by
  ipra_cases (zero_or_succ w) as [hz, hs] with [h]
  · ipra_rw [hz]
    exact le_congr (by ipra_ring) (by ipra_ring) (le_refl zero)
  · have cmp := h.impE (Order.zero_lt_of_eq_succ hs)
    change _ ⊢[PRAAx] le (K.pos + (A.neg + E.neg)) (A.pos + E.pos + K.neg) at cmp
    ipra_le 𝔞 w * sl cmp

theorem embedding_averaged (A E : ZB) (w : PTm 2) (m y : PTm n) (K : ZT n)
    (h : Γ ⊢[PRAAx] embeddingRows A E w m y K) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (ap2 (sumF w) m y) * K) (total A w m y + total E w m y) := by
  have cmp : Γ ⊢[PRAAx] le
      (ap2 (sumF (embSide w A.neg E.neg)) m (embArgs K.pos y))
      (ap2 (sumF (embSide w A.pos E.pos)) m (embArgs K.neg y)) := by
    apply sum_le_params
    ipra_enter [hi] using [embArgs, subst_pairT]
    ipra_scope i sh Δ shifting [y]
    exact le_congr (embTerm w A.neg E.neg i (Syn.shift K.pos) y').eqSymm
      (embTerm w A.pos E.pos i (Syn.shift K.neg) y').eqSymm
      (embRow _ _ _ _ (h.allOpen.wk.impE hi))
  have out := le_congr (embSum _ _ _ _ _ _) (embSum _ _ _ _ _ _) cmp
  apply zle_of_comb (sl out) ?_ (nn_sl out)
  simp only [sl_def, total, weighted, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, ZB.toZ_sum]
  simp only [ZT.toZ, Q.mk_mul, Q.mk_add, map_mul, map_add]
  ring

theorem embedding_local_bound (A E : ZB) (w : PTm 2) (q F m p y : PTm n) (g : ZT n)
    (h : Γ ⊢[PRAAx] embeddingPacket A E w q F m p y g) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat (m * F) * value p q))
      (ZT.ofNat m * (total E w m y - ZT.ofNat (m * F) * g)) := by
  unfold embeddingPacket at h
  ipra_rcases h as ⟨mass, norm, tests⟩
  have cmp := embedding_averaged A E w m y _ tests
  have lower : Γ ⊢[PRAAx] zle (ZT.ofNat m * (ZT.ofNat F * g))
      (ZT.ofNat F * value p q + total E w m y) :=
    zle_congr (by simp only [ZT.toZ_mul, ZT.toZ_ofNat, natEq mass])
      (by rw [ZT.toZ_add, ZT.toZ_add, ZT.toZ_eq norm]) cmp
  ipra_zle 𝔞 m * zsl lower

def embeddingPackets (a A E : ZB) (w : PTm 2) (m F : PTm 1) (q N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    embeddingPacket A E w (Syn.shift q) (scalarAt F (Syn.shift x)) (scalarAt m (Syn.shift x))
      (var 0) (pairT (var 0) (Syn.shift x)) (a.val (var 0) (Syn.shift x)))

theorem valuation_nonneg_outside (p q : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (late : Γ ⊢[PRAAx] lt (denominatorOf q) p) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p q) :=
  value_nonnegative_of_lt hp late

theorem embedding_correctedGainTests (a A E : ZB) (w : PTm 2) (m F : PTm 1) (q N C x : PTm n)
    (cover : Γ ⊢[PRAAx] lt (denominatorOf q) N)
    (h : Γ ⊢[PRAAx] embeddingPackets a A E w m F q N x) :
    Γ ⊢[PRAAx] correctedGainTests a (fees E w m) (m * F)
      q (scalarAt (m * F) x) (scalarAt m x) N C x := by
  unfold correctedGainTests
  ipra_enter [_hi, hp] with [cover] using [subst_scalarAt, subst_denominatorOf]
  ipra_scope p sh Δ shifting [q, N, x]
  ipra_split
  · refine .impI ?_
    have bound := embedding_local_bound A E w q' (scalarAt F x') (scalarAt m x') p (pairT p x')
      (a.val p x') ((h.allOpen.wk.wk.wk.impE Prf.hyp0).impE hp.wk)
    rw [fees_at]
    simp only [scalarAt, PTm.subst_mul] at bound ⊢
    exact bound
  · exact .impI (valuation_nonneg_outside p q' hp.wk (le_trans cover.wk Prf.hyp0))

-- ============================================================================
-- Section 6: Blended three-charge embedding fees (`TerminalEmbeddingCost`)
-- ============================================================================

def embeddingAmount (u : PTm n) (i g z : ZT n) : ZT n := ZT.ofNat two * i + ZT.ofNat u * g + z

def embeddingBlend (I G Z : ZB) (u : PTm 1) : ZB :=
  net G (-(net I (-Z) two)) u

def embeddingLift (u : PTm 1) : PTm 1 := scalarAt u (sndT (var 0))

private theorem read_embLift (u : PTm 1) (p x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (embeddingLift u) (pairT p x) ≐ scalarAt u x := by
  simp only [embeddingLift, scalarAt, Syn.subst_subst, subst_sndT, Syn.subst_var]
  change Γ ⊢[PRAAx] scalarAt u (sndT (pairT p x)) ≐ scalarAt u x
  ipra_congr (scalarAt u (var 0) : PTm 1) with [snd_pair p x] using [subst_scalarAt]

private theorem emb_net_val (a E : ZB) (u : PTm 1) (p x : PTm n) :
    ZT.toZ Γ ((net a E u).val p x) =
      ZT.toZ Γ (ZT.ofNat (scalarAt u x) * a.val p x - E.val p x) :=
  ZT.toZ_eq (net_at a E u p x)

private theorem emb_neg_val (a : ZB) (p x : PTm n) :
    ZT.toZ Γ ((-a).val p x) = -ZT.toZ Γ (a.val p x) := by
  change ZT.toZ Γ (-(a.val p x)) = _
  rw [ZT.toZ_neg]

private theorem emb_neg_total (a : ZB) (w : PTm 2) (m y : PTm n) :
    ZT.toZ Γ (total (-a) w m y) = -ZT.toZ Γ (total a w m y) :=
  ZB.toZ_sum_neg (weighted a w) m y

theorem embeddingBlend_at (I G Z : ZB) (u : PTm 1) (p x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((embeddingBlend I G Z u).val p x)
      (embeddingAmount (scalarAt u x) (I.val p x) (G.val p x) (Z.val p x)) := by
  apply ZT.derive
  unfold embeddingBlend embeddingAmount
  have h2 : scalarAt two x = two := by simp only [scalarAt, two, one, PTm.subst_zero, PTm.subst_succ]
  simp only [emb_net_val, emb_neg_val, ZT.toZ_sub, ZT.toZ_add, h2]
  ring

theorem embeddingBlend_combined (I G Z : ZB) (u : PTm 1) (w : PTm 2) (m y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (total (embeddingBlend I G Z u) w m y)
      (embeddingAmount (scalarAt u y) (total I w m y) (total G w m y) (total Z w m y)) := by
  apply ZT.derive
  unfold embeddingBlend embeddingAmount total
  have h (a : ZB) := emb_neg_total (Γ := Γ) a w m y
  have h2 : scalarAt two y = two := by simp only [scalarAt, two, one, PTm.subst_zero, PTm.subst_succ]
  unfold total at h
  simp only [ZT.toZ_eq (aggregate (Γ := Γ) G (-(net I (-Z) two)) u w m y),
    ZT.toZ_eq (aggregate (Γ := Γ) I (-Z) two w m y), h, ZT.toZ_sub, ZT.toZ_add, h2]
  ring

theorem embeddingBlend_fees_at_prime (I G Z : ZB) (u m : PTm 1) (w : PTm 2) (p x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((fees (embeddingBlend I G Z (embeddingLift u)) w m).val p x)
      ((embeddingBlend (fees I w m) (fees G w m) (fees Z w m) u).val p x) := by
  apply ZT.derive
  rw [ZT.toZ_eq (embeddingBlend_at _ _ _ _ _ _), fees_at, fees_at, fees_at, fees_at,
    ZT.toZ_eq (embeddingBlend_combined _ _ _ _ _ _ _)]
  simp only [embeddingAmount, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, natEq (read_embLift (Γ := Γ) u p x)]

theorem embeddingBlend_paid (I G Z : ZB) (u m : PTm 1) (w : PTm 2) (N S D M L : PTm 1) (i g z δ : ZT 1)
    {Δ : List (Fm PTm 1)}
    (hi : Δ ⊢[PRAAx] correctedFeeCost (fees I w m) N S D M L i)
    (hg : Δ ⊢[PRAAx] correctedFeeCost (fees G w m) N S D M L g)
    (hz : Δ ⊢[PRAAx] correctedFeeCost (fees Z w m) N S D M L z)
    (fit : Δ ⊢[PRAAx] zle (embeddingAmount u i g z) δ) :
    Δ ⊢[PRAAx] correctedFeeCost (fees (embeddingBlend I G Z (embeddingLift u)) w m) N S D M L δ := by
  have sum := exchange (Γ := Δ) (fees (embeddingBlend I G Z (embeddingLift u)) w m)
    (embeddingBlend (fees I w m) (fees G w m) (fees Z w m) u) (column M L) N (var 0)
    (by ipra_enter [_hp]; exact embeddingBlend_fees_at_prime _ _ _ _ _ _ _ _)
  have eq := embeddingBlend_combined (Γ := Δ) (fees I w m) (fees G w m) (fees Z w m) u (column M L) N (var 0)
  rw [at_variable] at eq
  have combinedCost := sum.trans (ZT.toZ_eq eq)
  unfold total at combinedCost
  unfold correctedFeeCost at hi hg hz ⊢
  refine zle_congr ?_ rfl (u := ZT.ofNat D * embeddingAmount u
    ((weighted (fees I w m) (column M L)).sum N (var 0))
    ((weighted (fees G w m) (column M L)).sum N (var 0))
    ((weighted (fees Z w m) (column M L)).sum N (var 0))) ?_
  · rw [ZT.toZ_mul, ZT.toZ_mul, combinedCost]
  · unfold embeddingAmount at fit ⊢
    ipra_zle 𝔞 two * zsl hi + 𝔞 u * zsl hg + zsl hz + 𝔞 (S * fact L) * zsl fit

/-- Connect `exactFeeBudget` directly to the blended `correctedFeeCost` on
`fees (embeddingBlend I G Z (embeddingLift u)) w m`. -/
theorem exactFeeBudget_blended_paid (a_arch : ArchRates 1)
    (I G Z : ZB) (u m pwr : PTm 1) (w : PTm 2) (N D M L : PTm 1)
    {Δ : List (Fm PTm 1)}
    (hm : Δ ⊢[PRAAx] le one m) (hp : Δ ⊢[PRAAx] le one pwr) :
    let W_idx := (weighted (fees I w m) (column M L)).sum N (var 0)
    let W_gam := (weighted (fees G w m) (column M L)).sum N (var 0)
    let W_vol := (weighted (fees Z w m) (column M L)).sum N (var 0)
    let b := exactFeeBudget a_arch D (m * pwr) (fact L) W_idx W_gam W_vol
    Δ ⊢[PRAAx] b.fits ⋏
      correctedFeeCost (fees (embeddingBlend I G Z (embeddingLift u)) w m)
        N (m * pwr) D M L (b.finite u) := by
  intro W_idx W_gam W_vol b
  have hfees := exactFeeBudget_fits_and_paid a_arch D (m * pwr) (fact L) W_idx W_gam W_vol
    (Common.one_le_mul _ _ hm hp) (factorial_positive L)
  have hblend := embeddingBlend_paid I G Z u m w N (m * pwr) D M L
    b.index b.gammaFinite b.volumeFinite (b.finite u)
    hfees.andE₂.andE₁ hfees.andE₂.andE₂.andE₁ hfees.andE₂.andE₂.andE₂ (zle_refl _)
  exact .andI hfees.andE₁ hblend

#print axioms column_gain
#print axioms common_scale
#print axioms cleared_column_gain
#print axioms gain_price
#print axioms gain_from_column
#print axioms gain_paid
#print axioms floor_maximal
#print axioms optimalGainExponent_fits
#print axioms optimalGainExponent_greatest
#print axioms correctedGain_active
#print axioms correctedGain_signedBounds
#print axioms corrected_placeBalance_paid
#print axioms embedding_averaged
#print axioms embedding_local_bound
#print axioms valuation_nonneg_outside
#print axioms embedding_correctedGainTests
#print axioms embeddingBlend_at
#print axioms embeddingBlend_combined
#print axioms embeddingBlend_fees_at_prime
#print axioms embeddingBlend_paid
#print axioms exactFeeBudget_blended_paid

end LeanProofs.IPRA.Analysis.CorrectedGainAndEmbeddingFees
