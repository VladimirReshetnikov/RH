import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistNonsquareReciprocalBudget
import IPRADerivations.Analysis.Euler.PositiveAxis.PositiveScaling.GaussianEulerInversePowerProduct

/-!
# Original samples of the nonsquare reciprocal majorant

The named value of (ab)^(-1-1/(2k)) differs from multiplication at
the common clock by the exact finite sample allowance. The allowance
is retained alongside the positive rectangular product majorant.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistNonsquareReciprocalSample

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (oneCode)
open GaussianDominantPairAlgebra (radiusNumerator)
open GaussianEulerPositiveScalingConstant (inverseF inverseData inverse_regular inverse_data_native_congr)
open GaussianEulerInversePowerProduct (original_observations)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameArithmetic (multiplyModulus)
open GaussianNameRingLaws (multiply_sample_error)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open TwistSquareFactorBoxSum (product_at)
open TwistReciprocalEnvelope (reciprocalRows)
open TwistNonsquareReciprocalBudget (baseData rawProductRows rawProductData)
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def radialNumerator (k : PTm n) : PTm n := shifted oneCode (two*k)
def rowParameter (k a : PTm n) : PTm n := inverseData (radialNumerator k) (two*k) a one
theorem theta_parameter_read (k a : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] inverseData (radiusNumerator (succ (two*k))) (two*k) a one ≐ rowParameter k a := by
  apply inverse_data_native_congr _ _ _ a one (Common.one_le_two_mul k hk)
  apply GaussianRootAlgebra.equal_of_values
  · simp only [radiusNumerator, radialNumerator, GaussianGammaEulerHeadShift.shifted,
      GaussianGammaEulerHeadLower.translated, ComplexLogarithmRemainder.eval_re_code, GaussianRootAlgebra.re_add,
      GaussianRootAlgebra.re_scale, GaussianRootAlgebra.re_one, ZT.toZ_ofNat]
    ipra_simps
    ring
  · simp only [radiusNumerator, radialNumerator, GaussianGammaEulerHeadShift.shifted,
      GaussianGammaEulerHeadLower.translated, ComplexLogarithmRemainder.eval_im_code, GaussianRootAlgebra.im_add,
      GaussianRootAlgebra.im_scale, GaussianRootAlgebra.im_one, ZT.toZ_ofNat, Q.mk_zero, map_zero]
    ring

def originalData (p k N : PTm n) : PTm n := pairT p (pairT k N)
def originalSample (p k N i : PTm n) : PTm n :=
  ap2 inverseF p (rowParameter k (succ (quo i N)*succ (rem i N)))
def originalRows : PTm 2 :=
  originalSample (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def sampleCost (k N i : PTm n) : PTm n :=
  two+(multiplyModulus inverseF inverseF (rowParameter k (succ (quo i N)))
    (rowParameter k (succ (rem i N)))+one)
def costRows : PTm 2 := sampleCost (fstT (var 1)) (sndT (var 1)) (var 0)

ipra_subst radialNumerator
ipra_subst rowParameter
ipra_subst originalData
ipra_subst originalSample
ipra_subst sampleCost

private theorem singleton_vec (x : PTm n) : (fun _ : Fin 1 => x) = ![x] := by
  funext j
  fin_cases j
  rfl

theorem original_at (p k N i : PTm n) :
    Γ ⊢[PRAAx] inst2 originalRows i (originalData p k N) ≐ originalSample p k N i := by
  let x := originalData p k N
  have right := snd_pair (Γ := Γ) p (pairT k N)
  have read := Prf.eqCongr (Γ := Γ) (originalSample (var 0) (var 1) (var 2) (var 3) : PTm 4)
    (σ := ![fstT x, fstT (sndT x), sndT (sndT x), i]) (σ' := ![p,k,N,i])
    (fun j => by
      fin_cases j
      · exact fst_pair p (pairT k N)
      · exact (congrFst right).eqTrans (fst_pair k N)
      · exact (congrSnd right).eqTrans (snd_pair k N)
      · exact .eqRefl i)
  simpa [originalRows, x, originalData, inst2, Syn.subst_subst, subst_vecCons, subst_vecEmpty, singleton_vec] using read

theorem cost_at (k N i : PTm n) :
    Γ ⊢[PRAAx] inst2 costRows i (pairT k N) ≐ sampleCost k N i := by
  simpa [costRows, inst2, inst3, Syn.subst_subst, subst_vecCons, subst_vecEmpty, singleton_vec] using
    congrInst3 (sampleCost (var 0) (var 1) (var 2)) (fst_pair (Γ := Γ) k N) (snd_pair k N) (.eqRefl i)

private theorem surrogate_at (p k N i : PTm n) :
    Γ ⊢[PRAAx] inst2 rawProductRows i (rawProductData p k N) ≐
      qmul (ap2 inverseF p (rowParameter k (succ (quo i N))))
        (ap2 inverseF p (rowParameter k (succ (rem i N)))) := by
  have l := TwistReciprocalEnvelope.row_at (Γ := Γ) p oneCode one (two*k) (two*k) (quo i N)
  have r := TwistReciprocalEnvelope.row_at (Γ := Γ) p oneCode one (two*k) (two*k) (rem i N)
  exact (product_at reciprocalRows reciprocalRows N (baseData p k) (baseData p k) i).eqTrans (qmul_congr l r)

theorem original_row_error (p k N i : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] distanceBounded (inst2 originalRows i (originalData p k N))
      (inst2 rawProductRows i (rawProductData p k N)) (inst2 costRows i (pairT k N)) (unit p) := by
  let z := radialNumerator k
  let a := succ (quo i N)
  let b := succ (rem i N)
  let D := unit p
  let x := rowParameter k a
  let y := rowParameter k b
  let mid := ap2 (GaussianEulerInversePowerProduct.productF) p
    (GaussianEulerInversePowerProduct.productData z (two*k) a one b one)
  have hB := Common.one_le_two_mul k hk
  have ha : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a one :=
    .andI (Common.one_le_succ _) (le_refl one)
  have hb : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source b one :=
    .andI (Common.one_le_succ _) (le_refl one)
  have hD : Γ ⊢[PRAAx] le one D := unit_positive p
  have cross := original_observations p p z (two*k) a one b one (.andI hB (.andI ha hb))
  have invRead : Γ ⊢[PRAAx] inverseData z (two*k) (a*b) (one*one) ≐ inverseData z (two*k) (a*b) one := by
    ipra_congr (inverseData (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl z, .eqRefl (two*k), .eqRefl (a*b), Common.mul_one_right one]
      using [GaussianEulerPositiveScalingConstant.subst_inverseData]
  have read := congrAp2 inverseF (.eqRefl p) invRead
  have first : Γ ⊢[PRAAx] distanceBounded (originalSample p k N i) mid two D :=
    distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_radius_mono _ _ _ _ two D (positive_product D D hD hD) hD
        (le_congr (by ipra_ring) (.eqRefl _) (le_refl _)) cross)
  have hA := inverse_regular z (two*k) a one (.andI hB ha)
  have hC := inverse_regular z (two*k) b one (.andI hB hb)
  have second := multiply_sample_error inverseF inverseF x y p hA hC
  have h := distance_triangle_same _ mid _ _ _ _ hD first second
  exact distance_congr (original_at p k N i).eqSymm (surrogate_at p k N i).eqSymm
    (cost_at k N i).eqSymm (.eqRefl _) h

def discrepancy (k N : PTm n) : PTm n := finiteMaximum costRows (N*N) (pairT k N)
def rowAllowance (k N : PTm n) : PTm n := discrepancy k N+num 3
def errorCost (k N : PTm n) : PTm n := (N*N)*rowAllowance k N
ipra_subst discrepancy
ipra_subst rowAllowance
def clock (k N p : PTm n) : PTm n := GaussianFastValueCut.exponent (num 5*N+errorCost k N) p

#print axioms theta_parameter_read
#print axioms original_row_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistNonsquareReciprocalSample
