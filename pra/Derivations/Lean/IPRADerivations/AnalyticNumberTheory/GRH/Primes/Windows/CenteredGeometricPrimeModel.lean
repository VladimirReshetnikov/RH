import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeSource
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalFold
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricRowPayment
import IPRADerivations.Core.BinderTactics

/-! Read the literal signed physical model as the original prime
series, the linear logarithmic charge, and the two center parts. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeModel

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (Data common hData momentScale)
open CenteredGeometricPrimeSource (primeBody sourceNeg sourcePos source_neg_at source_pos_at)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qadd qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (commute_nested)
open GaussianRationalRoundedPower (distance_mul_left multiplication_difference)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative)
open PrimeRemainderGeometricHinge (lastCutoff primeHinge)
open PrimeRemainderRationalFold (entryBody largeBaseAt normalizedSeries original_prime_series_terminal_error terminalCostBody)
open SignedGammaGeometricAmplitudeBound (weightDenominator)
open SignedGammaGeometricPowerSeries
  (nodeScale powerSeries power_series_add power_series_coefficients_congr power_series_scale scaledColumn)
open SignedGammaGeometricRowPayment (modelValue)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def totient (data : Data) (x : PTm n) : PTm n := phi (scalarAt data.arithmetic.modulus x)

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt f x) = scalarAt f (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem common_at (data : Data) (x : PTm n) : scalarAt (common data (var 0)) x = common data x := by
  let a := (primeHinge data.grid data.horizon zero).largeBase
  let K := lastCutoff data.grid data.horizon
  change scalarAt (fact (scalarAt K (var 0))*pw (scalarAt a (var 0)) (scalarAt data.horizon (var 0))) x =
    fact (scalarAt K x)*pw (scalarAt a x) (scalarAt data.horizon x)
  simp only [scalarAt,PTm.subst_mul,fact,pw,subst_ap2,PTm.subst_zero,Syn.subst_subst,Syn.subst_var]

private theorem totient_at (data : Data) (x : PTm n) : scalarAt (totient data (var 0)) x = totient data x := by
  simp only [totient,phi,scalarAt,subst_ap2,Syn.subst_subst,Syn.subst_var]

private theorem scalar_read (f : PTm 1) (x : PTm n) : scalarAt (scalarAt f (var 0)) x = scalarAt f x := by
  simp only [scalarAt,Syn.subst_subst,Syn.subst_var]

private theorem scalar_product (s t : PTm 1) (x : PTm n) : scalarAt (s*t) x = scalarAt s x*scalarAt t x :=
  PTm.subst_mul (fun _ => x) s t

private theorem scaled_add_at (s t : PTm 1) (f g : PTm 2) (i x : PTm n) :
    inst2 (scaledColumn s f+scaledColumn t g) i x = scalarAt s x*inst2 f i x+scalarAt t x*inst2 g i x := by
  simp only [inst2,scaledColumn,PTm.subst_add,PTm.subst_mul,subst_scalarAt,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

/-- The original positive series separates the finite prime body and
its constant center credit at any numerical base. -/
theorem source_positive_series (data : Data) (x z : PTm n) :
    let N := scalarAt data.horizon x
    let B := common data x
    let T := totient data x
    Γ ⊢[PRAAx] powerSeries (sourcePos data) N x z ≐
      qadd (qmul (radiusPoint T one) (powerSeries (primeBody data) N x z))
        (qmul (radiusPoint (B*T*scalarAt data.centerNeg x) one) (powerSeries one N x z)) := by
  intro N B T
  let s : PTm 1 := totient data (var 0)
  let t : PTm 1 := common data (var 0)*s*scalarAt data.centerNeg (var 0)
  let f := primeBody data
  let g : PTm 2 := one
  have read {k : ℕ} (y : PTm k) : scalarAt t y = common data y*totient data y*scalarAt data.centerNeg y := by
    simp only [t,s,scalar_product,common_at,totient_at,scalar_read]
  have source : Γ ⊢[PRAAx] powerSeries (sourcePos data) N x z ≐
      powerSeries (scaledColumn s f+scaledColumn t g) N x z := by
    apply power_series_coefficients_congr
    ipra_enter [index]
    have ts {k : ℕ} (y : PTm k) : scalarAt s y = totient data y := totient_at data y
    rw [scaled_add_at,read,ts]
    simp only [g,inst2,PTm.subst_zero,PTm.subst_succ]
    exact (source_pos_at data (var 0) (Syn.shift x)).eqTrans
      (congrAdd (.eqRefl _) (Common.mul_one_right _).eqSymm)
  have combine := source.eqTrans ((power_series_add (scaledColumn s f) (scaledColumn t g) N x z).eqTrans
    (qadd_congr (power_series_scale s f N x z) (power_series_scale t g N x z)))
  simpa only [s,read,totient_at,B,T] using combine

/-- The original negative series separates the index and constant
powers with the original finite charge numerators. -/
theorem source_negative_series (data : Data) (x z : PTm n) :
    let N := scalarAt data.horizon x
    let B := common data x
    let T := totient data x
    Γ ⊢[PRAAx] powerSeries (sourceNeg data) N x z ≐
      qadd (qmul (radiusPoint (B*scalarAt data.logSlope x) one) (powerSeries (var 0) N x z))
        (qmul (radiusPoint (B*T*scalarAt data.centerPos x) one) (powerSeries one N x z)) := by
  intro N B T
  let s : PTm 1 := common data (var 0)*scalarAt data.logSlope (var 0)
  let t : PTm 1 := common data (var 0)*totient data (var 0)*scalarAt data.centerPos (var 0)
  let f : PTm 2 := var 0
  let g : PTm 2 := one
  have read {k : ℕ} (y : PTm k) : scalarAt s y = common data y*scalarAt data.logSlope y := by
    simp only [s,scalar_product,common_at,scalar_read]
  have carry {k : ℕ} (y : PTm k) : scalarAt t y = common data y*totient data y*scalarAt data.centerPos y := by
    simp only [t,scalar_product,common_at,totient_at,scalar_read]
  have source : Γ ⊢[PRAAx] powerSeries (sourceNeg data) N x z ≐
      powerSeries (scaledColumn s f+scaledColumn t g) N x z := by
    apply power_series_coefficients_congr
    ipra_enter [index]
    rw [scaled_add_at,read,carry]
    simp only [f,g,inst2,Syn.subst_var,Matrix.cons_val_zero,PTm.subst_zero,PTm.subst_succ]
    let i : PTm (n+1) := var 0
    let y := Syn.shift x
    change (lt i (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] inst2 (sourceNeg data) i y ≐
      common data y*scalarAt data.logSlope y*i+common data y*totient data y*scalarAt data.centerPos y*one
    have literal : (lt i (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] inst2 (sourceNeg data) i y ≐
        common data y*(scalarAt data.logSlope y*i+totient data y*scalarAt data.centerPos y) := source_neg_at data i y
    exact literal.eqTrans (by ipra_ring)
  have combine := source.eqTrans ((power_series_add (scaledColumn s f) (scaledColumn t g) N x z).eqTrans
    (qadd_congr (power_series_scale s f N x z) (power_series_scale t g N x z)))
  simpa only [read,carry,B,T] using combine

/-- The common denominator of the actual finite prime, pole, and
center rows before adding the outer geometric amplitude. -/
def sourceDenominator (data : Data) (x : PTm n) : PTm n :=
  common data x*totient data x*fact (scalarAt data.arithmetic.horizon x)

/-- The integer amplitude multiplying both unsigned source series. -/
def amplitudeScale (data : Data) (x : PTm n) : PTm n :=
  momentScale data x*weightDenominator (scalarAt data.grid.denominator x) (scalarAt data.horizon x)

/-- The original unweighted prime series over its cutoff and harmonic
factorials and the exact integer growth denominator. -/
def primeComponent (data : Data) (x z : PTm n) : PTm n :=
  let F := fact (scalarAt data.arithmetic.horizon x)
  qmul (radiusPoint one (common data x*F)) (powerSeries (primeBody data) (scalarAt data.horizon x) x z)

/-- Exact prime, logarithmic, and center terms in the centered physical
model on the common factorial and totient normalization. -/
def normalizedModel (data : Data) (x z : PTm n) : PTm n :=
  let N := scalarAt data.horizon x
  let F := fact (scalarAt data.arithmetic.horizon x)
  let P := primeComponent data x z
  let L := qmul (radiusPoint (scalarAt data.logSlope x) (totient data x*F)) (powerSeries (var 0) N x z)
  let G := powerSeries one N x z
  let M := qmul (radiusPoint (scalarAt data.centerNeg x) F) G
  let C := qmul (radiusPoint (scalarAt data.centerPos x) F) G
  qsub (qadd P M) (qadd L C)

private theorem rescale_monomial (A M D C R y : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] le one R)
    (hA : Γ ⊢[PRAAx] A ≐ D*R) (hM : Γ ⊢[PRAAx] M ≐ C*R) :
    Γ ⊢[PRAAx] qmul (radiusPoint one A) (qmul (radiusPoint M one) y) ≐ qmul (radiusPoint C D) y := by
  have q := (radius_multiply one (D*R) (C*R) one (positive_product _ _ hD hR) (le_refl one)).eqTrans
    ((radius_congr (one_mul _) (Common.mul_one_right _)).eqTrans (radius_rescale C D R hD hR))
  exact (qmul_associative _ _ y).eqSymm.eqTrans
    (qmul_congr ((qmul_congr (radius_congr (.eqRefl _) hA) (radius_congr hM (.eqRefl _))).eqTrans q) (.eqRefl y))

/-- The actual signed model uses one explicit amplitude, cutoff scale,
totient, and harmonic factorial. Removing that scale gives exactly
the original prime, pole, and unsigned center charge series. -/
theorem original_model_normalized (data : Data) (x z : PTm n)
    (hScale : Γ ⊢[PRAAx] le one (amplitudeScale data x))
    (hCommon : Γ ⊢[PRAAx] le one (common data x))
    (hTotient : Γ ⊢[PRAAx] le one (totient data x)) :
    Γ ⊢[PRAAx] qmul (radiusPoint one (amplitudeScale data x*sourceDenominator data x))
      (modelValue data.grid data.horizon (sourcePos data) (sourceNeg data) x z) ≐ normalizedModel data x z := by
  let N := scalarAt data.horizon x
  let A := amplitudeScale data x
  let B := common data x
  let T := totient data x
  let F := fact (scalarAt data.arithmetic.horizon x)
  let D := sourceDenominator data x
  let U := radiusPoint one D
  let p := powerSeries (sourcePos data) N x z
  let n := powerSeries (sourceNeg data) N x z
  let I := powerSeries (var 0) N x z
  let G := powerSeries one N x z
  let P := powerSeries (primeBody data) N x z
  let L := scalarAt data.logSlope x
  let M := scalarAt data.centerNeg x
  let C := scalarAt data.centerPos x
  have hF : Γ ⊢[PRAAx] le one F := factorial_positive _
  have hBT : Γ ⊢[PRAAx] le one (B*T) := positive_product _ _ hCommon hTotient
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hBT hF
  have scale : Γ ⊢[PRAAx] qmul (radiusPoint one (A*D)) (nodeScale data.grid data.horizon x) ≐ U := by
    change Γ ⊢[PRAAx] qmul (radiusPoint one (A*D)) (radiusPoint A one) ≐ U
    exact (radius_multiply one (A*D) A one (positive_product _ _ hScale hD) (le_refl one)).eqTrans
      ((radius_congr (.eqRefl (one*A))
        ((Common.mul_one_right (A*D)).eqTrans (mul_comm A D))).eqTrans (radius_rescale one D A hD hScale))
  have prime : Γ ⊢[PRAAx] qmul U (qmul (radiusPoint T one) P) ≐ qmul (radiusPoint one (B*F)) P :=
    rescale_monomial D T (B*F) one T P (positive_product _ _ hCommon hF) hTotient
      (by unfold D sourceDenominator B T F; ipra_ring) (one_mul T).eqSymm
  have credit : Γ ⊢[PRAAx] qmul U (qmul (radiusPoint (B*T*M) one) G) ≐ qmul (radiusPoint M F) G :=
    rescale_monomial D (B*T*M) F M (B*T) G hF hBT
      (by unfold D sourceDenominator B T F; ipra_ring) (mul_comm _ _)
  have pole : Γ ⊢[PRAAx] qmul U (qmul (radiusPoint (B*L) one) I) ≐ qmul (radiusPoint L (T*F)) I :=
    rescale_monomial D (B*L) (T*F) L B I (positive_product _ _ hTotient hF) hCommon
      (by unfold D sourceDenominator B T F; ipra_ring) (mul_comm _ _)
  have charge : Γ ⊢[PRAAx] qmul U (qmul (radiusPoint (B*T*C) one) G) ≐ qmul (radiusPoint C F) G :=
    rescale_monomial D (B*T*C) F C (B*T) G hF hBT
      (by unfold D sourceDenominator B T F; ipra_ring) (mul_comm _ _)
  have pos := (qmul_congr (.eqRefl U) (source_positive_series data x z)).eqTrans
    ((GaussianRationalCoefficientScaling.qmul_add _ _ _).eqTrans (qadd_congr prime credit))
  have neg := (qmul_congr (.eqRefl U) (source_negative_series data x z)).eqTrans
    ((GaussianRationalCoefficientScaling.qmul_add _ _ _).eqTrans (qadd_congr pole charge))
  exact (qmul_associative (radiusPoint one (A*D)) (nodeScale data.grid data.horizon x) (qsub p n)).eqSymm.eqTrans
    ((qmul_congr scale (.eqRefl _)).eqTrans ((multiplication_difference U p n).eqSymm.eqTrans (qsub_congr pos neg)))

/-- The prime term of the centered model, multiplied by the common
geometric mass, is exactly the normalized original integer-prefix fold
on the cutoff and harmonic factorials. -/
theorem prime_component_on_common_mass (data : Data) (U V : PTm 1) (x : PTm n) :
    let u := scalarAt U x
    let v := scalarAt V x
    let C := fact (scalarAt (lastCutoff data.grid data.horizon) x)*fact (scalarAt data.arithmetic.horizon x)
    Γ ⊢[PRAAx] qmul (radiusPoint (monus v u) v) (primeComponent data x (radiusPoint u v)) ≐
      qmul (radiusPoint one C) (normalizedSeries data.grid data.horizon U V (hData data) x) := by
  intro u v C
  let N := scalarAt data.horizon x
  let F := fact (scalarAt data.arithmetic.horizon x)
  let J := fact (scalarAt (lastCutoff data.grid data.horizon) x)
  let R := pw (largeBaseAt data.grid x) N
  let P := powerSeries (primeBody data) N x (radiusPoint u v)
  let m := radiusPoint (monus v u) v
  let a := radiusPoint one C
  let b := radiusPoint one R
  have hC : Γ ⊢[PRAAx] le one C := positive_product J F (factorial_positive _) (factorial_positive _)
  have hR : Γ ⊢[PRAAx] le one R := pw_one_le (pw_one_le (Common.one_le_succ _) _) N
  have shared : common data x = J*R := by
    change fact (scalarAt (lastCutoff data.grid data.horizon) x)*
      pw (scalarAt (primeHinge data.grid data.horizon zero).largeBase x) N = _
    simp only [J,R,largeBaseAt,primeHinge,scalarAt,PTm.subst_succ,PTm.subst_num,pw,subst_ap2]
  have factor : Γ ⊢[PRAAx] qmul a b ≐ radiusPoint one (common data x*F) :=
    (radius_multiply one C one R hC hR).eqTrans
      (radius_congr (one_mul one) (show Γ ⊢[PRAAx] C*R ≐ common data x*F from by rw [shared]; unfold C J; ipra_ring))
  exact (qmul_congr (.eqRefl m) (qmul_congr factor.eqSymm (.eqRefl P))).eqTrans
    ((qmul_congr (.eqRefl m) (qmul_associative a b P)).eqTrans (commute_nested m a (qmul b P)))

/-- The complete finite prime component of the model admits the
terminal-free entry fold estimate on exactly its original normalization. -/
theorem prime_component_terminal_error (data : Data) (U V : PTm 1) (x B r : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one (scalarAt V x))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U x) (scalarAt V x))
    (gap : Γ ⊢[PRAAx] le (scalarAt V x) (succ B*monus (scalarAt V x) (scalarAt U x)))
    (hN : Γ ⊢[PRAAx] le (B*r) (scalarAt data.horizon x)) :
    let u := scalarAt U x
    let v := scalarAt V x
    let d := hData data
    let K := scalarAt (succ d.cutoff) x
    let E := ap2 (sumF (terminalCostBody data.grid data.horizon d)) K x
    let C := fact (scalarAt (lastCutoff data.grid data.horizon) x)*fact (scalarAt data.arithmetic.horizon x)
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint (monus v u) v) (primeComponent data x (radiusPoint u v)))
      (qmul (radiusPoint one C) (sum (entryBody data.grid data.horizon U V d) K x)) (K*E) (C*unit r) := by
  intro u v d K E C
  have hC : Γ ⊢[PRAAx] le one C := positive_product _ _ (factorial_positive _) (factorial_positive _)
  have near := original_prime_series_terminal_error data.grid data.horizon U V d x B r hB hV huv gap hN
  exact distance_congr (prime_component_on_common_mass data U V x).eqSymm (.eqRefl _)
    (one_mul (K*E)) (.eqRefl _) (distance_mul_left hC (unit_positive r) (radius_bounded one C hC) near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeModel
