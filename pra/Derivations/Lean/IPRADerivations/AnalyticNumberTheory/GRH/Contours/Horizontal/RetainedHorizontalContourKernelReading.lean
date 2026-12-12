import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourClearanceReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterStandardReading
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourKernelReading
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourFoldReading

/-! # Quantitative standard-model reading of the actual horizontal kernel -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourKernelReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic (holds_le eval_add eval_mul eval_monus eval_two eval_zero eval_pw)
open StandardGaussian (readGaussian readGaussian_represented_model readInteger_nat read_code)
open StandardGaussianFiniteFolds (eval_numeral)
open ComplexPhaseReading (read_qmul)
open StandardGaussianCoefficientError (read_qsub)
open ComplexQuarticTableReading (imaginaryArgument exactPhase observedPhase observedPhase_error readPhase_terms
  roundedWeight rounded_weight_bound)
open OneSidedHorizontalError (smoothingKernel)
open RawCharacterStandardReading (read_weight)
open RetainedRightContourKernelReading (read_natScale)
open RetainedRightContourFoldReading (read_reciprocal)
open RetainedHorizontalContourGeometry (point kernelDenominator)
open RetainedHorizontalContourKernel (rowWeight kernel powerSample)
open scoped Fm

variable {n : ℕ}

/-- The ordinary complex point of the exact horizontal query. -/
noncomputable def horizontalPoint (x S tpos tneg : ℕ) : ℂ :=
  ⟨(x : ℝ)/S,imaginaryArgument tpos tneg S⟩

theorem read_point (x S tpos tneg : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    readGaussian (point x S tpos tneg) e =
      horizontalPoint (termValue x e) (termValue S e) (termValue tpos e) (termValue tneg e) := by
  let z := ComplexLogarithmRemainder.code (ZT.ofNat x) (⟨tpos,tneg⟩ : ZT n)
  have rep := GaussianRationalHorner.ofGaussian_represents z S (Prf.hyp0 : [le one S] ⊢[PRAAx] le one S)
  change readGaussian (GaussianRationalHorner.ofGaussian z S) e = _
  rw [readGaussian_represented_model _ _ _ e (naturalTerms_sound rep e fun φ hm => by
    obtain rfl : φ = le one S := by simpa only [List.mem_singleton] using hm
    exact (holds_le _ _ e).2 hS) hS]
  dsimp only [z]
  rw [(read_code (ZT.ofNat x) (⟨tpos,tneg⟩ : ZT n) e).1,
    (read_code (ZT.ofNat x) (⟨tpos,tneg⟩ : ZT n) e).2, readInteger_nat]
  rfl

private noncomputable def roundedPower (p N x S a b : ℕ) : ℂ :=
    (N : ℂ)^3*(roundedWeight p (2*S-x) S N : ℂ)*observedPhase p N b a S

private theorem read_power (p N x S a b : PTm n) (e : Fin n → ℕ) :
    readGaussian (powerSample p N x S a b) e =
      roundedPower (termValue p e) (termValue N e) (termValue x e) (termValue S e)
        (termValue a e) (termValue b e) := by
  rw [powerSample,read_natScale,ComplexQuarticVariation.weightedPhase,read_qmul,
    read_weight,readPhase_terms,eval_pw,eval_numeral,eval_monus,eval_mul,eval_two,Nat.cast_pow]
  unfold roundedPower; ring

private theorem phase_norm (N b a S : ℕ) : ‖exactPhase N b a S‖ = 1 := by
  rw [exactPhase, Complex.norm_exp,
    (show ∀ u v : ℝ, ((-Complex.I)*(u : ℂ)*(v : ℂ)).re = 0 from fun _ _ => by simp [Complex.mul_re, Complex.mul_im]),
    Real.exp_zero]

private theorem power_factorization (N x S a b : ℕ) (hN : 0 < N) (hS : 0 < S) (hx : x ≤ 2*S) :
    (N : ℂ)^(horizontalPoint x S a b+1) =
      (N : ℂ)^3*(((N : ℝ)^(-(((2*S-x : ℕ) : ℝ)/S)) : ℝ) : ℂ)*exactPhase N b a S := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have hs : (S : ℝ) ≠ 0 := by positivity
  have add : horizontalPoint x S a b+1 =
      (3 : ℂ)+((-(((2*S-x : ℕ) : ℝ)/S) : ℝ) : ℂ)+(imaginaryArgument a b S : ℂ)*Complex.I := by
    apply Complex.ext
    · simpa [horizontalPoint, Complex.add_re, Complex.mul_re, _root_.sub_eq_add_neg] using
        (show (3 : ℝ)-((2*S-x : ℕ) : ℝ)/S = (x : ℝ)/S+1 by
          rw [Nat.cast_sub hx, Nat.cast_mul, Nat.cast_ofNat]; field_simp; ring).symm
    · simp [horizontalPoint, Complex.add_im, Complex.mul_im]
  rw [add, Complex.cpow_add _ _ hn, Complex.cpow_add _ _ hn,
    show (3 : ℂ) = ((3 : ℕ) : ℂ) from rfl, Complex.cpow_natCast,
    ← Complex.ofReal_natCast N, ← Complex.ofReal_cpow (by positivity)]
  congr 1
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)),
    ← Complex.ofReal_log (by positivity), exactPhase,
    show imaginaryArgument b a S = -imaginaryArgument a b S by unfold imaginaryArgument; ring,
    Complex.ofReal_neg]
  congr 1; ring

private theorem power_error (p N x S a b : ℕ) (hN : 0 < N) (hS : 0 < S) (hx : x ≤ 2*S) :
    ‖(N : ℂ)^(horizontalPoint x S a b+1)-roundedPower p N x S a b‖ ≤
      2*(N : ℝ)^3/(2 : ℝ)^p := by
  let w := (N : ℝ)^(-(((2*S-x : ℕ) : ℝ)/S))
  let w' := roundedWeight p (2*S-x) S N
  let v := exactPhase N b a S
  let v' := observedPhase p N b a S
  let D := (2 : ℝ)^p
  have rounded := RootWeightReading.rootWeight_encloses p (2*S-x) S N hS hN
  have dw : ‖(w : ℂ)-(w' : ℂ)‖ ≤ 1/D := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (show w' ≤ w from rounded.1))]
    linarith [show w < w'+1/D by simpa only [w', roundedWeight, D, _root_.add_div] using rounded.2]
  have hp : ‖(w : ℂ)*v-(w' : ℂ)*v'‖ ≤ 2/D := by
    rw [show (w : ℂ)*v-(w' : ℂ)*v' = ((w : ℂ)-(w' : ℂ))*v+(w' : ℂ)*(v-v') by ring]
    calc
      _ ≤ ‖((w : ℂ)-(w' : ℂ))*v‖+‖(w' : ℂ)*(v-v')‖ := norm_add_le _ _
      _ ≤ (1/D)*1+1*(1/D) := by
        rw [norm_mul, norm_mul]
        exact add_le_add
          (mul_le_mul dw (le_of_eq (phase_norm N b a S)) (norm_nonneg _) (by positivity))
          (mul_le_mul (rounded_weight_bound p (2*S-x) S N)
            (observedPhase_error p hN le_rfl (ComplexQuarticTableReading.phaseLimits_compiled N b a S hS))
            (norm_nonneg _) zero_le_one)
      _ = _ := by ring
  rw [power_factorization N x S a b hN hS hx]
  change ‖(N : ℂ)^3*(w : ℂ)*v-(N : ℂ)^3*(w' : ℂ)*v'‖ ≤ _
  rw [_root_.mul_assoc, _root_.mul_assoc, ← mul_sub, norm_mul, norm_pow, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by dsimp only [D]; ring)

private theorem point_add_one (x S a b : ℕ) (hS : 0 < S) :
    horizontalPoint (x+S) S a b = horizontalPoint x S a b+1 := by
  apply Complex.ext
  · simp only [horizontalPoint, Nat.cast_add, Complex.add_re, Complex.one_re, add_div,
      div_self (by positivity : (S : ℝ) ≠ 0)]
  · simp [horizontalPoint]

private theorem read_denominator (h x S a b : PTm n) (e : Fin n → ℕ)
    (hS : 0 < termValue S e) :
    let z := horizontalPoint (termValue x e) (termValue S e) (termValue a e) (termValue b e)
    readGaussian (kernelDenominator h x S a b) e = (termValue h e : ℂ)*z*(z+1) := by
  have readNat : readGaussian (point h one zero zero) e = (termValue h e : ℂ) := by
    rw [read_point h one zero zero e Nat.one_pos, show termValue (one : PTm n) e = 1 from rfl, eval_zero]
    exact Complex.ext (by simp [horizontalPoint]) (by simp [horizontalPoint, imaginaryArgument])
  rw [kernelDenominator, read_qmul, read_qmul, readNat, read_point _ _ _ _ e hS,
    read_point (x+S) S a b e hS, eval_add, point_add_one _ _ _ _ hS]

private theorem read_step (S : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    readGaussian (point one S zero zero) e = ((1/(termValue S e : ℝ) : ℝ) : ℂ) := by
  rw [read_point _ _ _ _ e hS, show termValue (one : PTm n) e = 1 from rfl, eval_zero]
  exact Complex.ext (by simp [horizontalPoint]) (by simp [horizontalPoint, imaginaryArgument])

/-- The kernel is sampled at the exact rational point. A lower bound
on the norm of its denominator converts the numerator error into the
kernel error, including at real points away from the poles. -/
theorem kernel_error_of_denominator (p y h x S a b : PTm n) (e : Fin n → ℕ)
    (hy : 0 < termValue y e) (hS : 0 < termValue S e)
    (hx : termValue x e ≤ 2*termValue S e) (d : ℝ) (hd₀ : 0 < d)
    (hd : let z := horizontalPoint (termValue x e) (termValue S e) (termValue a e) (termValue b e)
      d ≤ ‖(termValue h e : ℂ)*z*(z+1)‖) :
    let z := horizontalPoint (termValue x e) (termValue S e) (termValue a e) (termValue b e)
    let Y := termValue y e+termValue h e
    ‖smoothingKernel (termValue y e) Y (termValue h e) z-readGaussian (kernel p y h x S a b) e‖ ≤
      2*((Y : ℝ)^3+(termValue y e : ℝ)^3)/(d*(2 : ℝ)^(termValue p e)) := by
  let s := termValue S e
  let z := horizontalPoint (termValue x e) s (termValue a e) (termValue b e)
  let Y := termValue y e+termValue h e
  let D := (termValue h e : ℂ)*z*(z+1)
  let P := fun N => roundedPower (termValue p e) N (termValue x e) s (termValue a e) (termValue b e)
  have hn : readGaussian (kernelDenominator h x S a b) e ≠ 0 := by
    rw [read_denominator _ _ _ _ _ e hS]; exact norm_pos_iff.1 (hd₀.trans_le hd)
  have numBound :
      ‖((Y : ℂ)^(z+1)-(termValue y e : ℂ)^(z+1))-(P Y-P (termValue y e))‖ ≤
      2*((Y : ℝ)^3+(termValue y e : ℝ)^3)/(2 : ℝ)^(termValue p e) := by
    rw [show ((Y : ℂ)^(z+1)-(termValue y e : ℂ)^(z+1))-(P Y-P (termValue y e)) =
        ((Y : ℂ)^(z+1)-P Y)-((termValue y e : ℂ)^(z+1)-P (termValue y e)) by ring]
    exact (norm_sub_le _ _).trans ((add_le_add
      (power_error _ Y _ s _ _ (Nat.add_pos_left hy _) hS hx)
      (power_error _ (termValue y e) _ s _ _ hy hS hx)).trans_eq (by ring))
  dsimp only
  rw [kernel, read_qmul, read_qsub, read_reciprocal _ e hn,
    read_denominator _ _ _ _ _ e hS, read_power, read_power, eval_add, smoothingKernel, ← div_eq_mul_inv]
  change ‖((Y : ℂ)^(z+1)-(termValue y e : ℂ)^(z+1))/D-(P Y-P (termValue y e))/D‖ ≤ _
  rw [← sub_div, norm_div]
  exact (div_le_div_of_nonneg_right numBound (norm_nonneg D)).trans
    ((div_le_div_of_nonneg_left (by positivity) hd₀ hd).trans_eq (by ring))

/-- The real-part bound for a crossed report root also pays the kernel
error when that root lies on the real axis. -/
theorem kernel_error_of_real_lower (p y h x S a b : PTm n) (e : Fin n → ℕ)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hx : termValue x e ≤ 2*termValue S e) (hlo : (1 : ℝ)/4 ≤ (termValue x e : ℝ)/termValue S e) :
    let z := horizontalPoint (termValue x e) (termValue S e) (termValue a e) (termValue b e)
    let Y := termValue y e+termValue h e
    ‖smoothingKernel (termValue y e) Y (termValue h e) z-readGaussian (kernel p y h x S a b) e‖ ≤
      8*((Y : ℝ)^3+(termValue y e : ℝ)^3)/((termValue h e : ℝ)*(2 : ℝ)^(termValue p e)) := by
  let z := horizontalPoint (termValue x e) (termValue S e) (termValue a e) (termValue b e)
  have hz : (1 : ℝ)/4 ≤ ‖z‖ := hlo.trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
  have hz₁ : (1 : ℝ) ≤ ‖z+1‖ :=
    (show (1 : ℝ) ≤ (z+1).re by change (1 : ℝ)/4 ≤ z.re at hlo; rw [Complex.add_re, Complex.one_re]; linarith only [hlo]).trans
      ((le_abs_self (z+1).re).trans (Complex.abs_re_le_norm (z+1)))
  refine (kernel_error_of_denominator p y h x S a b e hy hS hx ((termValue h e : ℝ)/4) (by positivity) ?_).trans_eq (by ring)
  dsimp only
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  exact (show (termValue h e : ℝ)/4 = (termValue h e : ℝ)*(1/4*1) by ring).le.trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul hz hz₁ zero_le_one (norm_nonneg z)) (Nat.cast_nonneg _)).trans_eq (by ring))

/-- The actual horizontal cell weight is within the dyadic sampling
error of the smoothing kernel at the same rational query, multiplied by
the real contour step. Both signs of the nonzero height are covered. -/
theorem row_weight_error (p y h x S a b : PTm n) (e : Fin n → ℕ)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hx : termValue x e ≤ 2*termValue S e) (ht : termValue a e ≠ termValue b e) :
    let s := termValue S e
    let t := imaginaryArgument (termValue a e) (termValue b e) s
    let z := horizontalPoint (termValue x e) s (termValue a e) (termValue b e)
    let Y := termValue y e+termValue h e
    ‖((1/(s : ℝ) : ℝ) : ℂ)*smoothingKernel (termValue y e) Y (termValue h e) z-
      readGaussian (rowWeight p y h x S a b) e‖ ≤
      2*((Y : ℝ)^3+(termValue y e : ℝ)^3)/
        ((termValue h e : ℝ)*s*t^2*(2 : ℝ)^(termValue p e)) := by
  intro s t z
  let d := (termValue h e : ℝ)*t^2
  have hd₀ : 0 < d := mul_pos (by positivity) (sq_pos_of_ne_zero
    (div_ne_zero (sub_ne_zero.2 (by exact_mod_cast ht : (termValue a e : ℝ) ≠ termValue b e)) (by positivity)))
  have hd : d ≤ ‖(termValue h e : ℂ)*z*(z+1)‖ := by
    rw [show d = (termValue h e : ℝ)*(|t| *|t|) by dsimp only [d]; rw [← pow_two, sq_abs],
      norm_mul, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (Complex.abs_im_le_norm z)
      (show |t| ≤ ‖z+1‖ by
        simpa only [z, horizontalPoint, t, Complex.add_im, Complex.one_im, _root_.add_zero] using Complex.abs_im_le_norm (z+1))
      (abs_nonneg _) (norm_nonneg _)) (by positivity)).trans_eq (by ring)
  dsimp only
  rw [rowWeight, read_qmul, read_step _ e hS, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (kernel_error_of_denominator p y h x S a b e hy hS hx d hd₀ hd)
    (by positivity)).trans_eq (by dsimp only [d]; ring)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourKernelReading
