import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinFlatGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTailIntegrand
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! One stored native polynomial approximates the full complex detector
grid uniformly over the permitted strip queries. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinPolynomialGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum finiteMaximum_at)
open GaussianAffineExponentialFold (polynomialFold value_at valueBody valueData valueFold polynomial_fold_evaluation)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerIntegrandName (coefficient)
open GaussianNameBounds (U)
open GaussianPositiveRationalLogarithm (logF data subst_data)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (evaluate qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes)
open TwistThetaDetectorGrid (panelCount subst_panelCount)
open TwistThetaLeftMellinFineCells (thetaRadius powerPrecision subst_thetaRadius subst_powerPrecision)
open TwistThetaLeftMellinFlatGrid (flatBody flatData subst_flatData flatIntegral flat_cell_at flat_prefix_readback)
open TwistThetaLeftMellinGrid (gridIntegral)
open TwistThetaLeftMellinPolynomial (fine_cell_polynomial_distance)
open TwistThetaMellinAffinePower (affineRow centered subst_centered)
open TwistThetaMellinFrozenPower (cutoff logSample subst_cutoff)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaRefinedPanelQuadrature (refinementData subst_refinementData)
open TwistThetaTailIntegrand (theta_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def logCapBody : PTm 2 := U logF (data (fstT (var 1)+var 0) (sndT (var 1)))
def logCap (K T R : PTm n) : PTm n :=
  finiteMaximum logCapBody (R*panelCount K T) (pairT (K*R) ((T*K)*R))

ipra_subst logCap [subst_panelCount]

private theorem log_at_le_cap (i K T R : PTm n) (hi : Γ ⊢[PRAAx] lt i (R*panelCount K T)) :
    Γ ⊢[PRAAx] le (U logF (data (K*R+i) ((T*K)*R))) (logCap K T R) := by
  let packet := pairT (K*R) ((T*K)*R)
  have top := finiteMaximum_at logCapBody (x := packet) hi
  have read : Γ ⊢[PRAAx] inst2 logCapBody i packet ≐ U logF (data (K*R+i) ((T*K)*R)) := by
    simp only [logCapBody, inst2, GaussianNameBounds.subst_U, subst_data, subst_fstT, subst_sndT, PTm.subst_add,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    ipra_congr (U logF (data (var 0+var 1) (var 2)) : PTm 3)
      with [fst_pair (K*R) ((T*K)*R), .eqRefl i, snd_pair (K*R) ((T*K)*R)]
  exact le_congr read (.eqRefl _) top

def polynomialRow (f : PTm 2) (i N prime K T R j p x z M L r : PTm n) : PTm n :=
  let a := K*R+i
  let b := (T*K)*R
  let w := qmul (radiusPoint one b) (thetaSum f N (succ prime) a b j p x z)
  affineRow w (logSample M L r a b)

ipra_subst polynomialRow [TwistThetaMellinAffinePower.subst_affineRow, TwistThetaMellinFrozenPower.subst_logSample,
  GaussianDominantPairAlgebra.subst_radiusPoint, GaussianRationalHorner.subst_qmul, TwistThetaOriginalTruncation.subst_thetaSum]

def polynomialData (N prime K T R j p x z M L r : PTm n) : PTm n :=
  pairT (refinementData N prime K T R j p x z zero) (pairT M (pairT L r))

def polynomialBody (f : PTm 2) : PTm 2 :=
  let packet := var 1
  let clocks := sndT packet
  let candidate := fstT (fstT packet)
  let grid := fstT (sndT (fstT packet))
  let refinement := sndT (sndT (fstT packet))
  let thetaClock := fstT (sndT refinement)
  let input := sndT (sndT refinement)
  polynomialRow f (var 0) (fstT candidate) (sndT candidate) (fstT grid) (sndT grid) (fstT refinement)
    (fstT thetaClock) (sndT thetaClock) (fstT (fstT input)) (sndT (fstT input)) (fstT clocks) (fstT (sndT clocks)) (sndT (sndT clocks))

ipra_subst polynomialData [subst_refinementData]

theorem polynomial_row_at (f : PTm 2) (i N prime K T R j p x z M L r : PTm n) :
    Γ ⊢[PRAAx] inst2 (polynomialBody f) i (polynomialData N prime K T R j p x z M L r) ≐
      polynomialRow f i N prime K T R j p x z M L r := by
  let packet := polynomialData N prime K T R j p x z M L r
  let clocks := sndT packet
  let candidate := fstT (fstT packet)
  let grid := fstT (sndT (fstT packet))
  let refinement := sndT (sndT (fstT packet))
  let thetaClock := fstT (sndT refinement)
  let input := sndT (sndT refinement)
  have readCutoff : Γ ⊢[PRAAx] fstT candidate ≐ N := by
    ipra_pair_simp using [packet, polynomialData, refinementData, candidate]
  have readPrime : Γ ⊢[PRAAx] sndT candidate ≐ prime := by
    ipra_pair_simp using [packet, polynomialData, refinementData, candidate]
  have readMesh : Γ ⊢[PRAAx] fstT grid ≐ K := by
    ipra_pair_simp using [packet, polynomialData, refinementData, grid]
  have readTimeCutoff : Γ ⊢[PRAAx] sndT grid ≐ T := by
    ipra_pair_simp using [packet, polynomialData, refinementData, grid]
  have readRefinement : Γ ⊢[PRAAx] fstT refinement ≐ R := by
    ipra_pair_simp using [packet, polynomialData, refinementData, refinement]
  have readParity : Γ ⊢[PRAAx] fstT thetaClock ≐ j := by
    ipra_pair_simp using [packet, polynomialData, refinementData, refinement, thetaClock]
  have readPrecision : Γ ⊢[PRAAx] sndT thetaClock ≐ p := by
    ipra_pair_simp using [packet, polynomialData, refinementData, refinement, thetaClock]
  have readAmplitude : Γ ⊢[PRAAx] fstT (fstT input) ≐ x := by
    ipra_pair_simp using [packet, polynomialData, refinementData, refinement, input]
  have readPi : Γ ⊢[PRAAx] sndT (fstT input) ≐ z := by
    ipra_pair_simp using [packet, polynomialData, refinementData, refinement, input]
  have readRadius : Γ ⊢[PRAAx] fstT clocks ≐ M := by
    ipra_pair_simp using [packet, polynomialData, refinementData, clocks]
  have readLogCap : Γ ⊢[PRAAx] fstT (sndT clocks) ≐ L := by
    ipra_pair_simp using [packet, polynomialData, refinementData, clocks]
  have readTaylorClock : Γ ⊢[PRAAx] sndT (sndT clocks) ≐ r := by
    ipra_pair_simp using [packet, polynomialData, refinementData, clocks]
  simp only [polynomialBody, inst2, subst_polynomialRow, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change Γ ⊢[PRAAx] polynomialRow f i (fstT candidate) (sndT candidate) (fstT grid) (sndT grid)
    (fstT refinement) (fstT thetaClock) (sndT thetaClock) (fstT (fstT input)) (sndT (fstT input))
    (fstT clocks) (fstT (sndT clocks)) (sndT (sndT clocks)) ≐ _
  ipra_congr (polynomialRow f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (var 8) (var 9) (var 10) (var 11) (var 12) : PTm 13) with
    [.eqRefl i, readCutoff, readPrime, readMesh, readTimeCutoff, readRefinement, readParity, readPrecision,
      readAmplitude, readPi, readRadius, readLogCap, readTaylorClock]

def gridPolynomial (f : PTm 2) (N prime K T R j p x z M L r : PTm n) : PTm n :=
  polynomialFold (polynomialBody f) (cutoff M L r) (R*panelCount K T)
    (polynomialData N prime K T R j p x z M L r)

private theorem flat_theta_radius (f : PTm 2) (i N prime K T R j p x z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hj : Γ ⊢[PRAAx] le j one) (coef : Γ ⊢[PRAAx] unitAmplitudes f N x) :
    Γ ⊢[PRAAx] bounded (thetaSum f N (succ prime) (K*R+i) ((T*K)*R) j p x z) (thetaRadius T) one := by
  let a := K*R+i
  let b := (T*K)*R
  have ha : Γ ⊢[PRAAx] le one a := by ipra_pos with [hK, hR] using [a]
  have hb : Γ ⊢[PRAAx] le one b := by ipra_pos with [hT, hK, hR] using [b]
  have time : Γ ⊢[PRAAx] le b (T*a) := le_congr (by dsimp only [b]; ipra_ring) (.eqRefl _)
    (mul_le_mul_left T (le_add_right (K*R) i))
  have scale : Γ ⊢[PRAAx] le ((two*(b*b))*one) (thetaRadius T*(a*a)) :=
    le_congr (by ipra_ring) (by dsimp only [thetaRadius]; ipra_ring) (mul_le_mul_left two (le_mul_mono time time))
  exact bounded_radius_mono _ _ _ _ _ (by ipra_pos with [ha]) (le_refl one) scale
    (theta_bound f N (succ prime) a b j p x z hN ha hb hj coef)

/-- The same Taylor rows approximate any initial segment of the actual
complex detector panels at the global compact clock and log cap. -/
theorem grid_prefix_polynomial_distance (f : PTm 2) (P N prime K T R j p x z H w B M L r : PTm n)
    (included : Γ ⊢[PRAAx] le P (panelCount K T))
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hj : Γ ⊢[PRAAx] le j one) (coef : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] bounded (coefficient w B) M one)
    (hL : Γ ⊢[PRAAx] le (logCap K T R) L) (late : Γ ⊢[PRAAx] le r (powerPrecision T H)) :
    Γ ⊢[PRAAx] distanceBounded
      (GaussianRationalFiniteSum.sum (TwistThetaLeftMellinGrid.gridBody f) P
        (TwistThetaLeftMellinGrid.gridData N prime K T R j p x z H w B))
      (evaluate (polynomialFold (polynomialBody f) (cutoff M L r) (R*P) (polynomialData N prime K T R j p x z M L r))
        (centered w B)) (num 80*thetaRadius T) (unit r) := by
  let C := thetaRadius T
  let count := R*P
  let V := (T*K)*R
  let s := flatData N prime K T R j p x z H w B
  let d := polynomialData N prime K T R j p x z M L r
  let k := cutoff M L r
  let q := centered w B
  let t := polynomialBody f
  have hV : Γ ⊢[PRAAx] le one V := by ipra_pos with [hT, hK, hR] using [V]
  have hu := unit_positive (Γ := Γ) r
  have den := positive_product _ _ hV hu
  have all : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift count) ⟶ distanceBounded
      (inst2 (flatBody f) (var 0) (Syn.shift s))
      (inst2 (valueBody t) (var 0) (Syn.shift (valueData k d q)))
      (Syn.shift (num 5*C)) (Syn.shift (V*unit r))) := by
    ipra_enter [hi] with [hN, hK, hT, hR, hj, coef, hB, hM, hL, late, hV, included]
      using [count, C, V, s, d, k, q, subst_panelCount, subst_thetaRadius, subst_flatData, subst_polynomialData,
        subst_cutoff, subst_centered, subst_unitAmplitudes, subst_logCap, subst_powerPrecision,
        GaussianAffineExponentialFold.subst_valueData, GaussianEulerIntegrandName.subst_coefficient]
    let sh (a : PTm n) := Syn.shift a
    let Δ := lt (var 0) (sh R*sh P) :: Γ.map Fm.shift
    let a := sh K*sh R+var 0
    let m := cutoff (sh M) (sh L) (sh r)
    let data' := polynomialData (sh N) (sh prime) (sh K) (sh T) (sh R) (sh j) (sh p) (sh x) (sh z) (sh M) (sh L) (sh r)
    let q' := centered (sh w) (sh B)
    have ha : Δ ⊢[PRAAx] le one a :=
      le_trans (positive_product (sh K) (sh R) hK hR) (le_add_right (sh K*sh R) (var 0))
    have full := le_trans hi (mul_le_mul_left (sh R) included)
    have logs := le_trans (log_at_le_cap (var 0) (sh K) (sh T) (sh R) full) hL
    have near := fine_cell_polynomial_distance f (var 0) (sh N) (sh prime) (sh K) (sh T*sh K) (sh R)
      (sh j) (sh p) (sh x) (sh z) (sh H) (sh T) (sh w) (sh B) (sh M) (sh L) (sh r)
      (thetaRadius (sh T)) hB ha hV hM logs late
      (flat_theta_radius f (var 0) (sh N) (sh prime) (sh K) (sh T) (sh R) (sh j) (sh p) (sh x) (sh z) hN hK hT hR hj coef)
    have right := (value_at (Γ := Δ) t m data' q' (var 0)).eqTrans
      (by ipra_congr (GaussianAffineExponentialFold.rowValue (var 0) (var 1) (var 2) : PTm 3)
            with [.eqRefl m, polynomial_row_at f (var 0) (sh N) (sh prime) (sh K) (sh T) (sh R)
              (sh j) (sh p) (sh x) (sh z) (sh M) (sh L) (sh r), .eqRefl q'])
    exact distance_congr (flat_cell_at f (var 0) (sh N) (sh prime) (sh K) (sh T) (sh R)
      (sh j) (sh p) (sh x) (sh z) (sh H) (sh w) (sh B)).eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) near
  have whole := QSumTactics.qsum_distance_bounded (flatBody f) (valueBody t) count s (valueData k d q) (num 5*C) (V*unit r) den all
  have panels : Γ ⊢[PRAAx] le count (num 16*V) :=
    le_trans (mul_le_mul_left R included) (le_congr (.eqRefl _) (by dsimp only [V]; ipra_ring)
      (mul_le_mul_left R (mul_le_mul_right K (Common.monus_le_self _ _))))
  have pay : Γ ⊢[PRAAx] le ((count*(num 5*C))*unit r) ((num 80*C)*(V*unit r)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (num 5*C*unit r) panels)
  exact distance_congr (flat_prefix_readback f P N prime K T R j p x z H w B)
    (polynomial_fold_evaluation t k count d q).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ den hu pay whole)

/-- The fixed polynomial on the centered query differs from the actual
finite complex detector integral by at most 80 times the theta radius
divided by the Taylor precision unit. -/
theorem grid_polynomial_distance (f : PTm 2) (N prime K T R j p x z H w B M L r : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hK : Γ ⊢[PRAAx] le one K) (hT : Γ ⊢[PRAAx] le one T)
    (hR : Γ ⊢[PRAAx] le one R) (hj : Γ ⊢[PRAAx] le j one) (coef : Γ ⊢[PRAAx] unitAmplitudes f N x)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] bounded (coefficient w B) M one)
    (hL : Γ ⊢[PRAAx] le (logCap K T R) L) (late : Γ ⊢[PRAAx] le r (powerPrecision T H)) :
    Γ ⊢[PRAAx] distanceBounded (gridIntegral f N prime K T R j p x z H w B)
      (evaluate (gridPolynomial f N prime K T R j p x z M L r) (centered w B)) (num 80*thetaRadius T) (unit r) :=
  grid_prefix_polynomial_distance f (panelCount K T) N prime K T R j p x z H w B M L r (le_refl _)
    hN hK hT hR hj coef hB hM hL late

#print axioms grid_prefix_polynomial_distance
#print axioms grid_polynomial_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinPolynomialGrid
