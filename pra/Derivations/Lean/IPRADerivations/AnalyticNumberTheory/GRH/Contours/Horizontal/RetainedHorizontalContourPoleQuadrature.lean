import IPRADerivations.Analysis.Complex.Contours.OneSidedKernelVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourQuadrature

/-! # Explicit horizontal kernel and returned-pole quadrature bounds -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourPoleQuadrature

open Set
open OneSidedHorizontalError (smoothingKernel)
open LeanProofs.IPRA.Analysis.NormedRingEstimates (norm_mul_sub_mul_le_of_change)
open scoped BigOperators Interval

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (holds_le eval_mul eval_two)
open StandardGaussian (readGaussian)
open ComplexQuarticTableReading (imaginaryArgument)
open RetainedHorizontalContourFoldReading (horizontalPoleSum sampledHorizontal read_retained_horizontal_quotientFold)
open RetainedHorizontalContourQuadrature (sampled_horizontal_error)
open GeneratedExponentTables (block)
open NonprincipalExponentTaylorSplit (roots status)
open RetainedTaylorRightEdgeSplitMargin (buffer)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedHorizontalContourFold (queryRows weightRows)
open RetainedRightContourRootSum (quotientFold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pole_cap (R J a b S : PTm n) (e : Fin n → ℕ) (x η : ℝ) (hη : 0 < η)
    (hc : ∀ i < termValue (length R) e,
      η ≤ |imaginaryArgument (termValue a e) (termValue b e) (termValue S e)-
        (readGaussian (entry R (num i)) e).im|) :
    ‖horizontalPoleSum R J a b S e x‖ ≤ (termValue (length R) e : ℝ)/η := by
  let T := imaginaryArgument (termValue a e) (termValue b e) (termValue S e)
  let A := QuarticTaylorApproximation.anchor (termValue J e)
  let r := fun i => readGaussian (entry R (num i)) e+(A : ℂ)
  let N := termValue (length R) e
  simpa only [horizontalPoleSum, OneSidedPoleSums.poleSum, N, T, r, A, Finset.card_range] using
    OneSidedPoleSums.pole_sum_cap (Finset.range N) r η ⟨x,T⟩ hη
      (fun i hi => OneSidedPoleSums.horizontal_clearance x A (hc i (Finset.mem_range.1 hi)))

theorem pole_change (R J a b S : PTm n) (e : Fin n → ℕ) (x u η : ℝ) (hη : 0 < η)
    (hc : ∀ i < termValue (length R) e,
      η ≤ |imaginaryArgument (termValue a e) (termValue b e) (termValue S e)-
        (readGaussian (entry R (num i)) e).im|) :
    ‖horizontalPoleSum R J a b S e x-horizontalPoleSum R J a b S e u‖ ≤
      ((termValue (length R) e : ℝ)/η^2)*|x-u| := by
  let T := imaginaryArgument (termValue a e) (termValue b e) (termValue S e)
  let A := QuarticTaylorApproximation.anchor (termValue J e)
  let r := fun i => readGaussian (entry R (num i)) e+(A : ℂ)
  let N := termValue (length R) e
  simpa only [horizontalPoleSum, OneSidedPoleSums.poleSum, N, T, r, A, Finset.card_range,
    OneSidedPoleSums.horizontal_sub_norm] using
    OneSidedPoleSums.pole_sum_change (Finset.range N) r η ⟨x,T⟩ ⟨u,T⟩ hη
      (fun i hi => OneSidedPoleSums.horizontal_clearance x A (hc i (Finset.mem_range.1 hi)))
      (fun i hi => OneSidedPoleSums.horizontal_clearance u A (hc i (Finset.mem_range.1 hi)))

/-- The standard horizontal pole quadrature inherits explicit amplitude
and Lipschitz bounds from the absolute root clearance. -/
theorem sampled_horizontal_poles_error (p y h R J S L a b : PTm n) (e : Fin n → ℕ)
    (η : ℝ) (hη : 0 < η)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hL : termValue L e ≤ 2*termValue S e) (ht : termValue a e ≠ termValue b e)
    (hex : ∀ i < termValue (length R) e,
      η ≤ |imaginaryArgument (termValue a e) (termValue b e) (termValue S e)-
        (readGaussian (entry R (num i)) e).im|) :
    let s := termValue S e
    let left := (termValue L e : ℝ)/s
    let t := imaginaryArgument (termValue a e) (termValue b e) s
    let N := termValue (rowCount S L) e
    let Y := termValue y e+termValue h e
    let g := horizontalPoleSum R J a b S e
    let F := fun x => smoothingKernel (termValue y e) Y (termValue h e) ⟨x,t⟩*g x
    let P := (termValue (length R) e : ℝ)/η
    let C := kernelSlope (termValue y e) (termValue h e) t*P+
      kernelCap (termValue y e) (termValue h e) t*((termValue (length R) e : ℝ)/η^2)
    ‖(∫ x in left..2, F x)-sampledHorizontal p y h S L a b e g‖ ≤
      (N : ℝ)*(C/(s : ℝ)^2+
        2*P*((Y : ℝ)^3+(termValue y e : ℝ)^3)/
          ((termValue h e : ℝ)*s*t^2*(2 : ℝ)^(termValue p e))) := by
  intro s left t
  let Y := termValue y e+termValue h e
  let K := fun x => smoothingKernel (termValue y e) Y (termValue h e) ⟨x,t⟩
  let g := horizontalPoleSum R J a b S e
  let F := fun x => K x*g x
  let P := (termValue (length R) e : ℝ)/η
  let c := kernelSlope (termValue y e) (termValue h e) t
  let d := kernelCap (termValue y e) (termValue h e) t
  let C := c*P+d*((termValue (length R) e : ℝ)/η^2)
  have ht' : t ≠ 0 := div_ne_zero (sub_ne_zero.2 (by exact_mod_cast ht)) (by positivity)
  have hc : 0 ≤ c := by dsimp only [c,kernelSlope]; positivity
  have hd : 0 ≤ d := by dsimp only [d,kernelCap]; positivity
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hc (div_nonneg (Nat.cast_nonneg _) hη.le))
    (mul_nonneg hd (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
  have hleft : 0 ≤ left := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hg (x : ℝ) (_ : x ∈ Icc left 2) : ‖g x‖ ≤ P := pole_cap R J a b S e x η hη hex
  have lip (x : ℝ) (hx : x ∈ Icc left 2) (u : ℝ) (hu : u ∈ Icc left 2) :
      ‖F x-F u‖ ≤ C*|x-u| :=
    norm_mul_sub_mul_le_of_change
      (kernel_change _ _ hy t x u ht' ⟨hleft.trans hx.1, hx.2⟩ ⟨hleft.trans hu.1, hu.2⟩)
      (pole_change R J a b S e x u η hη hex) (hg x hx) (kernel_cap _ _ hy t u ht' hu.2)
  exact sampled_horizontal_error p y h S L a b e g P C hy hh hS hL ht hC
    ((lipschitzOnWith_iff_dist_le_mul (K := ⟨C, hC⟩).2 fun x hx u hu => by
      change dist (F x) (F u) ≤ C*dist x u; simpa only [dist_eq_norm, Real.norm_eq_abs] using lip x hx u hu).continuousOn)
    lip hg

/-- The actual horizontal quotient fold approximates the smoothing
integral of the returned pole sum. The signed height clearance pays both
the pole amplitude and its variation along the exact edge. -/
theorem horizontal_quotient_error (p y h q ordinal J k S L a b A B : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (ht : termValue a e ≠ termValue b e)
    (hex : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      ∀ i < termValue (length R) e, (termValue A e : ℝ)/termValue B e ≤
        |imaginaryArgument (termValue a e) (termValue b e) (termValue S e)-
          (readGaussian (entry R (num i)) e).im|) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let s := termValue S e
    let left := (termValue L e : ℝ)/s
    let t := imaginaryArgument (termValue a e) (termValue b e) s
    let N := termValue (rowCount S L) e
    let Y := termValue y e+termValue h e
    let η := (termValue A e : ℝ)/termValue B e
    let F := fun x => smoothingKernel (termValue y e) Y (termValue h e) ⟨x,t⟩*
      horizontalPoleSum R J a b S e x
    let W := weightRows p y h S L a b
    let V := queryRows J S L a b
    let P := (termValue (length R) e : ℝ)/η
    let C := kernelSlope (termValue y e) (termValue h e) t*P+
      kernelCap (termValue y e) (termValue h e) t*((termValue (length R) e : ℝ)/η^2)
    ‖(∫ x in left..2, F x)-readGaussian (quotientFold (buffer q ordinal J k) V W (rowCount S L)) e‖ ≤
      (N : ℝ)*(C/(s : ℝ)^2+
        2*P*((Y : ℝ)^3+(termValue y e : ℝ)^3)/
          ((termValue h e : ℝ)*s*t^2*(2 : ℝ)^(termValue p e))) := by
  intro T R
  have read := read_retained_horizontal_quotientFold p y h q ordinal J k S L a b A B e valid hS hA hB hs hex
  dsimp only at read ⊢
  rw [read]
  exact sampled_horizontal_poles_error p y h R J S L a b e ((termValue A e : ℝ)/termValue B e)
    (div_pos (Nat.cast_pos.2 ((holds_le _ _ e).1 (naturalTerms_sound hA e valid)))
      (Nat.cast_pos.2 ((holds_le _ _ e).1 (naturalTerms_sound hB e valid))))
    hy hh ((holds_le _ _ e).1 (naturalTerms_sound hS e valid))
    (by simpa only [eval_mul, eval_two] using (holds_le _ _ e).1 (naturalTerms_sound hL e valid)) ht hex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourPoleQuadrature
