import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDualClassFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPhaseTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPrimitiveClassFold

/-! Uniform tails for the actual sampled Gaussian lattice kernels in the
bilateral theta transform. These estimates hold for every appended finite
length, at unchanged original Gaussian and phase clocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPoissonKernelTails

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open CharacterRootObservation (rootSample)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn scaled_tail_bound_on)
open TwistThetaDualClassFold (gaussianBody gaussian_at_parameter)
open TwistThetaFiniteFourierFubini (phaseBody phaseSum phase_at)
open TwistThetaGaussianParityVariation renaming sample → gaussianWeight, subst_sample → subst_gaussianWeight
open TwistThetaOriginalCoefficients (originalData subst_originalData)
open TwistThetaPhaseTransfer (gaussian_inverse_square)
open TwistThetaPrimitiveClassFold (kernelBody kernelSum kernel_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cutoff_from_rows (f : PTm 2) (N L C D x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (rows : Γ ⊢[PRAAx] scaledRowsBoundedOn (offB f) N L C D (pairT N x)) :
    Γ ⊢[PRAAx] distanceBounded (sum f (N+L) x) (sum f N x) C (D*N) := by
  have tail := scaled_tail_bound_on (offB f) N L C D (pairT N x) hN hD rows
  have split := GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) f N L x
  have read := (qsub_congr split (.eqRefl _)).eqTrans
    (qadd_sub_cancel _ _ (sum_canonical (offB f) L (pairT N x)))
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) tail

private theorem affine_gaussian_bound (P a b U V j p z : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U)
    (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one) :
    Γ ⊢[PRAAx] bounded (gaussianWeight ((P*b+succ a)*U) V j z p) (V*V) (U*U*(succ b*succ b)) := by
  let m := P*b+succ a
  have hm : Γ ⊢[PRAAx] le (succ b) m :=
    le_congr (by ipra_ring) (.eqRefl m) (add_le_add₂
      (le_congr (one_mul b) (.eqRefl _) (mul_le_mul_right b hP)) (Common.one_le_succ a))
  have mb := Common.pos_of_one_le (le_trans (Common.one_le_succ b) hm)
  have e : Γ ⊢[PRAAx] gaussianWeight (succ (pred m)*U) V j z p ≐ gaussianWeight (m*U) V j z p := by
    ipra_congr (gaussianWeight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [congrMul mb.eqSymm (.eqRefl U), .eqRefl V, .eqRefl j, .eqRefl z, .eqRefl p] using [subst_gaussianWeight]
  have raw := bound_congr e (Prf.eqRefl (V*V))
    (congrMul (.eqRefl (U*U)) (congrMul mb.eqSymm mb.eqSymm)) (gaussian_inverse_square (pred m) U V j p z hU hV hj)
  have denom : Γ ⊢[PRAAx] le (U*U*(succ b*succ b)) (U*U*(m*m)) :=
    mul_le_mul_left _ (Common.mul_le_mul hm hm)
  have hSmall : Γ ⊢[PRAAx] le one (U*U*(succ b*succ b)) := by ipra_pos with [hU]
  have hBig := le_trans hSmall denom
  exact bounded_radius_mono _ _ _ _ _ hBig hSmall (mul_le_mul_left (V*V) denom) raw

/-- Appending any number of rows to a positive shifted Gaussian lattice
kernel incurs a reciprocal-linear tail, uniform in the residue. -/
theorem spatial_kernel_cutoff (P a N L U V j p z : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hN : Γ ⊢[PRAAx] le one N) (hU : Γ ⊢[PRAAx] le one U)
    (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one) :
    Γ ⊢[PRAAx] distanceBounded (kernelSum P a (N+L) U V j p z) (kernelSum P a N U V j p z)
      (V*V) (U*U*N) := by
  let x := pairT P (pairT a (originalData U V j p zero z))
  have hD : Γ ⊢[PRAAx] le one (U*U) := by ipra_pos with [hU]
  apply cutoff_from_rows kernelBody N L (V*V) (U*U) x hN hD
  unfold scaledRowsBoundedOn
  ipra_enter [_live] with [hP, hU, hV, hj] using [x, subst_pairT, subst_originalData, PTm.subst_zero]
  let sh (w : PTm n) := Syn.shift w
  let b : PTm (n+1) := sh N+var 0
  let x' := pairT (sh P) (pairT (sh a) (originalData (sh U) (sh V) (sh j) (sh p) zero (sh z)))
  have sample := affine_gaussian_bound (sh P) (sh a) b (sh U) (sh V) (sh j) (sh p) (sh z) hP hU hV hj
  have read := (inst2_offB_pair (Γ := lt (var 0) (sh L) :: Γ.map Fm.shift) kernelBody (var 0) (sh N) x').eqTrans
    (kernel_at (sh P) (sh a) b (sh U) (sh V) (sh j) (sh p) (sh z))
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) sample

private theorem phase_row_bound (index : PTm 2) (H l a i U V j p xArg z : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hU : Γ ⊢[PRAAx] le one U)
    (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one) :
    let x := originalData U V j p xArg z
    let y := pairT (pairT H l) (pairT a x)
    Γ ⊢[PRAAx] bounded (inst2 (phaseBody index gaussianBody) i y)
      (pw (num 3) (num 8)*(V*V)) (U*U*(succ i*succ i)) := by
  intro x y
  let aIndex := rem (inst2 index i x*a) H
  have phase := root_sample_bounded (Γ := Γ) l H aIndex hH
    (le_of_lt (rem_lt' (Common.pos_of_one_le hH) (inst2 index i x*a)))
  have weight := gaussian_inverse_square i U V j p z hU hV hj
  have hD : Γ ⊢[PRAAx] le one (U*U*(succ i*succ i)) := by ipra_pos with [hU]
  have read : Γ ⊢[PRAAx] inst2 (phaseBody index gaussianBody) i y ≐
      qmul (rootSample l H aIndex) (gaussianWeight (succ i*U) V j z p) :=
    (phase_at index gaussianBody H l a i x).eqTrans
      (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (gaussian_at_parameter i U V j p xArg z))
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (bounded_product_one_left hD phase weight)

/-- Appending any finite frequency suffix to the original phase-weighted
Gaussian kernel changes it by the same explicit uniform tail for either
frequency sign and all residue shifts. -/
theorem phase_kernel_cutoff (index : PTm 2) (H l a N L U V j p xArg z : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hN : Γ ⊢[PRAAx] le one N) (hU : Γ ⊢[PRAAx] le one U)
    (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one) :
    let x := originalData U V j p xArg z
    Γ ⊢[PRAAx] distanceBounded (phaseSum index gaussianBody H l a (N+L) x) (phaseSum index gaussianBody H l a N x)
      (pw (num 3) (num 8)*(V*V)) (U*U*N) := by
  intro x
  let y := pairT (pairT H l) (pairT a x)
  let f := phaseBody index gaussianBody
  have hD : Γ ⊢[PRAAx] le one (U*U) := by ipra_pos with [hU]
  change Γ ⊢[PRAAx] distanceBounded (sum f (N+L) y) (sum f N y) _ _
  apply cutoff_from_rows f N L _ (U*U) y hN hD
  unfold scaledRowsBoundedOn
  ipra_enter [_live] with [hH, hU, hV, hj] using [y, x, subst_pairT, subst_originalData, pw, subst_ap2, PTm.subst_num]
  let sh (w : PTm n) := Syn.shift w
  let b : PTm (n+1) := sh N+var 0
  let y' := pairT (pairT (sh H) (sh l))
    (pairT (sh a) (originalData (sh U) (sh V) (sh j) (sh p) (sh xArg) (sh z)))
  have sample := phase_row_bound index (sh H) (sh l) (sh a) b (sh U) (sh V) (sh j) (sh p) (sh xArg) (sh z) hH hU hV hj
  exact bound_congr (inst2_offB_pair f (var 0) (sh N) y').eqSymm (.eqRefl _) (.eqRefl _) sample

#print axioms spatial_kernel_cutoff
#print axioms phase_kernel_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPoissonKernelTails
