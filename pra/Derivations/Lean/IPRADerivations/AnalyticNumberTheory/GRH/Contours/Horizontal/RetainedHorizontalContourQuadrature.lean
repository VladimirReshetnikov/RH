import IPRADerivations.Analysis.Integration.Quadrature.EqualMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourFoldReading

/-! # Quantitative quadrature on the literal horizontal mesh -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourQuadrature

open_ipra
open Set MeasureTheory
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardArithmetic (eval_add eval_mul eval_monus eval_two)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open ComplexQuarticTableReading (imaginaryArgument)
open OneSidedHorizontalError (smoothingKernel)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedHorizontalContourKernel (rowWeight)
open RetainedHorizontalContourKernelReading (horizontalPoint row_weight_error)
open RetainedHorizontalContourFoldReading (sampledHorizontal)
open LeanProofs.IPRA.Analysis.EqualMesh (sampled_error)
open scoped BigOperators Interval

variable {n : ℕ}

/-- Combine the literal horizontal kernel error with the left-endpoint
quadrature error on the exact interval from `L/S` to `2`. -/
theorem sampled_horizontal_error (p y h S L a b : PTm n) (e : Fin n → ℕ)
    (g : ℝ → ℂ) (B C : ℝ)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hL : termValue L e ≤ 2*termValue S e) (ht : termValue a e ≠ termValue b e) (hC : 0 ≤ C) :
    let s := termValue S e
    let left := (termValue L e : ℝ)/s
    let T := imaginaryArgument (termValue a e) (termValue b e) s
    let N := termValue (rowCount S L) e
    let Y := termValue y e+termValue h e
    let F := fun x => smoothingKernel (termValue y e) Y (termValue h e) ⟨x,T⟩*g x
    (∀ x ∈ Icc left 2, ∀ u ∈ Icc left 2, ‖F x-F u‖ ≤ C*|x-u|) →
    (∀ x ∈ Icc left 2, ‖g x‖ ≤ B) →
    ‖(∫ x in left..2, F x)-sampledHorizontal p y h S L a b e g‖ ≤
      (N : ℝ)*(C/(s : ℝ)^2+
        2*B*((Y : ℝ)^3+(termValue y e : ℝ)^3)/
          ((termValue h e : ℝ)*s*T^2*(2 : ℝ)^(termValue p e))) := by
  intro s left T N Y F hLip hBound
  let δ : ℝ := 1/s
  let E : ℝ := 2*((Y : ℝ)^3+(termValue y e : ℝ)^3)/
    ((termValue h e : ℝ)*s*T^2*(2 : ℝ)^(termValue p e))
  let x := fun j : ℕ => ((termValue L e : ℝ)+(j : ℝ))/s
  have hδ : 0 ≤ δ := by positivity
  have count : N = 2*s-termValue L e := by simp only [N,rowCount,s,eval_monus,eval_mul,eval_two]
  have hs : (s : ℝ) ≠ 0 := by positivity
  have last : left+(N : ℝ)*δ = 2 := by
    rw [count,Nat.cast_sub hL,Nat.cast_mul,Nat.cast_ofNat]
    dsimp only [left,δ]
    field_simp
    ring
  have first (j : ℕ) : left+(j : ℝ)*δ = x j := by
    dsimp only [left,δ,x]
    ring
  let K := fun u => smoothingKernel (termValue y e) Y (termValue h e) ⟨u,T⟩
  let weight := fun j => readGaussian (rowWeight p y h (L+num j) S a b) e
  have row (j : ℕ) (hj : j < N) : ‖(δ : ℂ)*K (x j)-weight j‖ ≤ E := by
    have hidx : termValue (L+num j) e ≤ 2*s := by
      rw [eval_add,eval_numeral]
      rw [count] at hj
      omega
    have phase := row_weight_error p y h (L+num j) S a b e hy hh hS hidx ht
    simpa only [K, weight, δ, T, x, s, E, Y, eval_add, eval_numeral, horizontalPoint, Nat.cast_add]
      using phase
  exact (sampled_error K g weight x hδ last first hC hLip hBound row).trans_eq
    (by dsimp only [E,δ]; ring)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourQuadrature
