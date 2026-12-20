import IPRADerivations.Analysis.RationalArithmetic.StandardModel.StandardGaussianNormSquare
import IPRADerivations.AnalyticNumberTheory.Zeta.DirichletRightBoxGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticTaylorScheduledTable

/-!
# The finite quadratic right-box certificate

Use the same rational rectangular mesh as for the principal factor. At
each vertex compare squared rational norms of the actual Horner value.
The scheduled Taylor precision and a Cauchy derivative cap transfer
those finite checks to a margin for the quadratic L-function.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticRightBoxGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open StandardArithmetic
open StandardGaussian (readGaussian readInteger)
open StandardGaussianNormSquare (read_normalized_pair)
open StandardGaussianFiniteFolds (eval_numeral)
open RationalIntegerNormalization (normalize)
open RationalArgmin (rationalLE)
open QuarticTaylorApproximation (anchor)
open QuadraticCharacterReading (character character_ne_principal)
open QuadraticTaylorScheduledTable (scheduledTableF read_scheduled_program)
open QuadraticTaylorComputedApproximation (computedApproximant computedApproximant_error)
open PrincipalRightBoxGrid (denominator first vertex mesh_pos)
open ComplexQuarticBoxCover (InBox)
open QuarticSplitLogDerivative (comparisonPrecision comparison_payment)

variable {n : ℕ}

/-- Translate the rational vertex into the centered Horner coordinate. -/
def centeredVertex (J S H i j : PTm n) : PTm n :=
  pairT (normalize (⟨i,S*QuarticTaylorCoefficientProgram.anchor J⟩ : ZT n) S)
    (normalize (⟨j,S*H⟩ : ZT n) S)

export StandardGaussianNormSquare (normSquare read_normalize read_normSquare read_vertexGuard_iff)

/-- A single bounded test on the output of the actual coefficient table. -/
def vertexGuard (q J k D S H i j : PTm n) : Fm PTm n :=
  rationalLE (normalize (ZT.ofNat one) (D*D))
    (normSquare (GaussianRationalHorner.evaluate
      (ConciseIPRA.PTm.app scheduledTableF ![q,J,k]) (centeredVertex J S H i j)))

/-- All indices of these literal rational tests are bounded by the mesh. -/
def GridCertified (q J L H D : ℕ) : Prop :=
  let S := denominator q L H D
  ∀ i : Fin (4*S+1), ∀ j : Fin (2*H*S+1), first q L H D ≤ i.val →
    naturalTerms.Holds (vertexGuard (num q) (num J) (num (comparisonPrecision q J D 0))
      (num D) (num S) (num H) (num i.val) (num j.val)) (Fin.elim0 : Fin 0 → ℕ)

theorem read_centeredVertex (J S H i j : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    readGaussian (centeredVertex J S H i j) e =
      vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e) -
        (anchor (termValue J e) : ℂ) := by
  rw [centeredVertex, read_normalized_pair _ _ S e hS]
  have hSn : (termValue S e : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS.ne'
  apply Complex.ext <;>
    simp only [readInteger, eval_mul, QuarticTaylorCoefficientReading.eval_anchor, vertex,
      Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im, Nat.cast_mul,
      _root_.sub_zero, sub_div, mul_div_cancel_left₀ _ hSn]

theorem vertex_margin (q J k D S H i j : ℕ) (hD : 0 < D) (hS : 0 < S)
    (hc : naturalTerms.Holds (vertexGuard (num q) (num J) (num k) (num D)
      (num S) (num H) (num i) (num j)) (Fin.elim0 : Fin 0 → ℕ)) :
    1/(D : ℝ) ≤ ‖(computedApproximant q J k).eval (vertex S H i j)‖ := by
  have h := (read_vertexGuard_iff _ (num D) (Fin.elim0 : Fin 0 → ℕ) (by rwa [eval_numeral])).1 hc
  rw [read_scheduled_program,read_centeredVertex _ _ _ _ _ _ (by rwa [eval_numeral]),sub_add_cancel] at h
  simpa only [eval_numeral] using h

/-- The finite rational checks on the actual quadratic polynomial give
the original uniform margin for its L-function throughout the box. -/
theorem LFunction_box_margin (q J L H D : ℕ) (hq : Nat.Prime q) (hq₂ : q ≠ 2)
    (hL : 0 < L) (hD : 0 < D) (hHJ : H ≤ J+8) (hc : GridCertified q J L H D)
    {z : ℂ} (hz : InBox L H z) :
    letI : NeZero q := ⟨hq.ne_zero⟩
    1/(2*(D : ℝ)) ≤ ‖(character q hq).LFunction z‖ := by
  let : NeZero q := ⟨hq.ne_zero⟩
  let S := denominator q L H D
  let k := comparisonPrecision q J D 0
  have hS : 0 < S := mesh_pos q L H D hq.pos hL hD
  refine nonprincipal_box_margin_of_vertices (character q hq) (character_ne_principal q hq hq₂)
    L H D hL hD (computedApproximant q J k).eval
    (fun w hw => (computedApproximant_error q J k hq hq₂ (hw.mem_inner_disk hHJ)).trans
      (comparison_payment q J D 0 hD).1)
    (fun i j hi => vertex_margin q J k D S H i.val j.val hD hS (hc i j hi)) hz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticRightBoxGrid
