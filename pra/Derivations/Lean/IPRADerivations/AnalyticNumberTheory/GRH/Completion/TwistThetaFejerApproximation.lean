import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerGridMass
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianKernelAverageError

/-! A finite approximate identity for the original sampled Fejér kernel.
The row premises express a uniform oscillation bound and either local
continuity or a small kernel weight. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerApproximation

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (fraction fraction_represents subst_fraction)
open GaussianPositiveRealArithmetic (sign sign_multiply)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFejerKernel (normalizedSquare)
open GaussianRationalFiniteSum (sum multiplyBody)
open GaussianRationalHorner (canonical positive_product qmul subst_qmul qmul_canonical)
open GaussianRationalKernelMajorant (kernel_row_majorant)
open GaussianRationalMetric (bounded distanceBounded qsub qnormSq qnormSq_represents subst_qsub subst_bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone qone_bounded)
open GaussianRationalRiemannRefinement (weight)
open GaussianRationalRoundedPower (distance_mul_left multiplication_difference)
open GaussianRationalSumMajorant (termsMajorized majorized_congr)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianReconstructionRoots (distance_triangle norm_from_distance)
open QSumTactics (qsum_compile_sub qsum_compile_mul_left qsum_read_sub qsum_read_mul_left)
open RationalAlgebra (add_congr multiply_commutative)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalGaussianEmbedding (embed subst_embed)
open TwistThetaFejerGridMass (realKernelBody kernelBody real_kernel_at kernel_at gridMass grid_mass_mean)
open TwistThetaFejerNativeFar (nativeKernel)
open TwistThetaFejerWeightedErrors (average majorantBody majorant_at average_majorized_error)
open TwistThetaGaussParseval (gramBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def weights (p P M : PTm n) : PTm n := TwistThetaFejerGridMass.data p P M
ipra_subst weights [TwistThetaFejerGridMass.subst_data]

private theorem shift_weights (p P M : PTm n) : Syn.shift (weights p P M) =
    weights (Syn.shift p) (Syn.shift P) (Syn.shift M) := by simp only [Syn.shift, subst_weights]

def weightedBody (f : PTm 2) : PTm 2 :=
  qmul (inst2 kernelBody (var 0) (fstT (var 1))) (inst2 f (var 0) (sndT (var 1)))

def data (p P M x : PTm n) : PTm n := pairT (weights p P M) x
ipra_subst data

def convolution (f : PTm 2) (p P M x : PTm n) : PTm n := average (weightedBody f) P (data p P M x)

theorem weighted_at (f : PTm 2) (p P M x i : PTm n) : Γ ⊢[PRAAx]
    inst2 (weightedBody f) i (data p P M x) ≐ qmul (embed (nativeKernel p P M i)) (inst2 f i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,data p P M x] (weightedBody f) ≐ _
  simp only [weightedBody, subst_inst2, subst_qmul, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact qmul_congr ((congrInst2 kernelBody (.eqRefl i) (fst_pair (weights p P M) x)).eqTrans (kernel_at p P M i))
    (congrInst2 f (.eqRefl i) (snd_pair (weights p P M) x))

private def centerBody : PTm 2 := multiplyBody kernelBody
private def errorBody (f : PTm 2) : PTm 2 :=
  GaussianInverseBinomialRows.pairAddBody (weightedBody f) (GaussianRationalMatrixFiniteSums.negativeBody centerBody)
private def errorData (p P M x v : PTm n) : PTm n := pairT (data p P M x) (pairT v (weights p P M))
ipra_subst errorData

private theorem error_at (f : PTm 2) (p P M x v i : PTm n) : Γ ⊢[PRAAx]
    inst2 (errorBody f) i (errorData p P M x v) ≐ qmul (embed (nativeKernel p P M i)) (qsub (inst2 f i x) v) := by
  let K := embed (nativeKernel p P M i)
  have fixed := (qsum_read_mul_left kernelBody v i (weights p P M) (kernel_at (Γ := Γ) p P M i)).eqTrans
    (qmul_commutative v K)
  exact (qsum_read_sub (weightedBody f) centerBody i (data p P M x) (pairT v (weights p P M))
    (weighted_at f p P M x i) fixed).eqTrans (multiplication_difference K (inst2 f i x) v)

private theorem average_difference (f : PTm 2) (p P M x v : PTm n) : Γ ⊢[PRAAx]
    average (errorBody f) P (errorData p P M x v) ≐ qsub (convolution f p P M x) (qmul v (gridMass p P M)) := by
  let D := data p P M x
  let K := weights p P M
  let w := weight one one P
  let S := sum (weightedBody f) P D
  let T := sum kernelBody P K
  have exactSum := (qsum_compile_sub (Γ := Γ) (weightedBody f) centerBody P D (pairT v K) (.eqRefl S)
    (qsum_compile_mul_left v kernelBody P K (.eqRefl T))).eqSymm
  exact (qmul_congr (.eqRefl w) exactSum).eqTrans
    ((multiplication_difference w S (qmul v T)).eqSymm.eqTrans
      (qsub_congr (.eqRefl _) ((qmul_associative _ _ _).eqSymm.eqTrans
        ((qmul_congr (qmul_commutative w v) (.eqRefl _)).eqTrans (qmul_associative _ _ _)))))

private theorem sign_kernel (p P M i : PTm n) (hM : Γ ⊢[PRAAx] le one M) : Γ ⊢[PRAAx] sign (nativeKernel p P M i) := by
  let S := CharacterAdditivePrefixCancellation.prefixSum p P i M
  let D := GaussianRationalL1.rawDen S
  have hD := GaussianRationalL1.raw_den_positive (Γ := Γ) S
  have rep := qnormSq_represents S (GaussianRationalL1.rawGaussian S) D hD (GaussianRationalL1.raw_represents S)
  exact sign_multiply _ _ (GaussianRationalL1.nonnegative_of_representation _ _ _ hM (fraction_represents one M hM))
    (GaussianRationalL1.nonnegative_of_representation _ _ _ (positive_product _ _ hD hD) rep)

/-- Each grid position either gives a small oscillation or has small
kernel weight. All positions share the same bound on oscillation. -/
def rowControls (f : PTm 2) (p P M x v E B A D F N : PTm n) : Fm PTm n :=
  let sh := fun t : PTm n => Syn.shift t
  let u := qsub (inst2 f (var 0) (sh x)) (sh v)
  .all (lt (var 0) (sh P) ⟶ bounded u (sh A) (sh D) ⋏
    (bounded u (sh E) (sh B) ⋎ rationalLE (inst2 realKernelBody (var 0) (sh (weights p P M))) (fraction (sh F) (sh N))))
ipra_subst rowControls [Syn.subst_shift, Syn.shift_subst, subst_fraction, subst_weights, shift_weights]

private theorem controls_at (f : PTm 2) (p P M x v E B A D F N i : PTm n)
    (h : Γ ⊢[PRAAx] rowControls f p P M x v E B A D F N) (hi : Γ ⊢[PRAAx] lt i P) :
    let u := qsub (inst2 f i x) v
    Γ ⊢[PRAAx] bounded u A D ⋏ (bounded u E B ⋎ rationalLE (nativeKernel p P M i) (fraction F N)) := by
  intro u
  have control : Γ ⊢[PRAAx] lt i P ⟶ bounded u A D ⋏
      (bounded u E B ⋎ rationalLE (inst2 realKernelBody i (weights p P M)) (fraction F N)) := by
    simpa only [rowControls, Fm.subst_imp, Fm.subst_and, Fm.subst_or, subst_lt, subst_bounded, subst_qsub,
      subst_rationalLE, subst_fraction, subst_inst2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, u] using h.allE i
  have facts := control.impE hi
  refine .andI facts.andE₁ ?_
  ipra_rcases facts.andE₂ as near | far
  · exact .orI₁ near
  · exact .orI₂ (RationalArgmin.rationalLE_congr (real_kernel_at p P M i) (.eqRefl _) far)

private theorem errors_majorized (f : PTm 2) (p P M x v E B A D F N : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hN : Γ ⊢[PRAAx] le one N)
    (row : Γ ⊢[PRAAx] rowControls f p P M x v E B A D F N) : Γ ⊢[PRAAx]
    termsMajorized (errorBody f) (majorantBody realKernelBody) P (errorData p P M x v)
      (TwistThetaFejerWeightedErrors.data (weights p P M) (fraction E B) (fraction (F*A) (N*D))) := by
  ipra_enter [hi] with [hM, hB, hD, hN, row] using [Syn.shift, subst_rowControls, subst_errorData,
    TwistThetaFejerWeightedErrors.subst_data, subst_weights, subst_fraction, PTm.subst_mul]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let W := nativeKernel (sh p) (sh P) (sh M) i
  let a := fraction (sh E) (sh B)
  let b := fraction (sh F*sh A) (sh N*sh D)
  have h := controls_at f (sh p) (sh P) (sh M) (sh x) (sh v) (sh E) (sh B) (sh A) (sh D) (sh F) (sh N) i row hi
  have rowBound := kernel_row_majorant W (qsub (inst2 f i (sh x)) (sh v)) (sh E) (sh B) (sh A) (sh D) (sh F) (sh N)
    hB hD hN (sign_kernel (sh p) (sh P) (sh M) i hM) h.andE₁ h.andE₂
  let Δ := lt i (sh P) :: Γ.map Fm.shift
  have major := (majorant_at (Γ := Δ) realKernelBody i (weights (sh p) (sh P) (sh M)) a b).eqTrans
    (add_congr (RationalAlgebra.multiply_congr (.eqRefl _) (real_kernel_at (sh p) (sh P) (sh M) i)) (.eqRefl b))
  exact majorized_congr (error_at f (sh p) (sh P) (sh M) (sh x) (sh v) i).eqSymm
    ((add_congr (multiply_commutative W a) (.eqRefl b)).eqTrans major.eqSymm) rowBound

/-- The finite sampled Fejér convolution approaches the value at the
seam. The three charges come from local continuity, the far kernel
bound, and the explicit discrepancy of the total kernel mass. -/
theorem convolution_approximation (f : PTm 2) (p P M x v s E B A D F N J V : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (small : Γ ⊢[PRAAx] le M P)
    (hs : Γ ⊢[PRAAx] le (separationPrecision P) s) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hN : Γ ⊢[PRAAx] le one N)
    (hV : Γ ⊢[PRAAx] le one V) (hv : Γ ⊢[PRAAx] canonical v) (size : Γ ⊢[PRAAx] bounded v J V)
    (row : Γ ⊢[PRAAx] rowControls f p P M x v E B A D F N) :
    let U := (M*P)*unit s
    let L := (M*M)*gramBudget P
    let C := (E*(L+U))*(N*D)+(F*A)*(B*U)
    let T := (B*U)*(N*D)
    Γ ⊢[PRAAx] distanceBounded (convolution f p P M x) v (C*(V*U)+(J*L)*T) (T*(V*U)) := by
  intro U L C T
  have hU : Γ ⊢[PRAAx] le one U := positive_product _ _ (positive_product _ _ hM hP) (unit_positive s)
  have hND := positive_product (Γ := Γ) N D hN hD
  have hT : Γ ⊢[PRAAx] le one T := positive_product _ _ (positive_product _ _ hB hU) hND
  have rho := grid_mass_mean p P M s hP hM small hs hp
  have mass : Γ ⊢[PRAAx] bounded (gridMass p P M) (L+U) U :=
    GaussianRationalReciprocal.bound_congr (.eqRefl _) (by ipra_ring) (Common.mul_one_right U)
      (norm_from_distance _ _ L U one one hU (le_refl one) rho qone_bounded)
  have errors := average_majorized_error (errorBody f) realKernelBody P (weights p P M) (errorData p P M x v)
    E B (F*A) (N*D) (L+U) U hP hB hND hU mass (errors_majorized f p P M x v E B A D F N hM hB hD hN row)
  have first : Γ ⊢[PRAAx] distanceBounded (convolution f p P M x) (qmul v (gridMass p P M)) C T :=
    GaussianRationalReciprocal.bound_congr (average_difference f p P M x v) (.eqRefl _) (.eqRefl _) errors
  have second := distance_congr (.eqRefl _) (qmul_one_right v hv) (.eqRefl _) (.eqRefl _)
    (distance_mul_left hV hU size rho)
  exact distance_triangle _ _ _ C T (J*L) (V*U) hT (positive_product _ _ hV hU) first second

#print axioms convolution_approximation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerApproximation
