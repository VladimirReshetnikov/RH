import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightBoxGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticTaylorScheduledTable
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticSplitLogDerivative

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
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic
open StandardGaussian (readGaussian readRational readInteger readInteger_nat read_represented_model
  readRational_congr)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardGaussianCoefficientError (read_add read_multiply read_rationalLE_iff)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalArgmin (rationalLE)
open QuarticTaylorApproximation (anchor mem_inner_disk_of_rectangle)
open QuadraticCharacterReading (character character_ne_principal)
open QuadraticTaylorScheduledTable (scheduledTableF read_scheduled_program)
open QuadraticTaylorComputedApproximation (computedApproximant computedApproximant_error)
open PrincipalRightBoxGrid (denominator first vertex convex_inBox mesh_payment_of_cap_le box_margin_of_vertices)
open ComplexQuarticBoxCover (InBox left)
open QuarticSplitLogDerivative (comparisonPrecision comparison_payment)
open Set

variable {n : ℕ}

/-- Translate the rational vertex into the centered Horner coordinate. -/
def centeredVertex (J S H i j : PTm n) : PTm n :=
  pairT (normalize (⟨i,S*QuarticTaylorCoefficientProgram.anchor J⟩ : ZT n) S)
    (normalize (⟨j,S*H⟩ : ZT n) S)

def normSquare (z : PTm n) : PTm n :=
  RationalArithmetic.add
    (RationalArithmetic.multiply (fstT z) (fstT z))
    (RationalArithmetic.multiply (sndT z) (sndT z))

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

theorem read_normalize (a : ZT n) (S : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    readRational (normalize a S) e = readInteger a e / (termValue S e : ℝ) := by
  have h := normalize_preserves_value (Γ := [le one S]) a S Prf.hyp0
  have hp : naturalTerms.Holds (le one S) e := (holds_le _ _ e).2 (by change 1 ≤ termValue S e; omega)
  exact read_represented_model _ _ _ e (naturalTerms_sound h e (by simpa using hp)) hS

theorem read_centeredVertex (J S H i j : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    readGaussian (centeredVertex J S H i j) e =
      vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e) -
        (anchor (termValue J e) : ℂ) := by
  have hSn : (termValue S e : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  apply Complex.ext
  · change readRational (fstT (centeredVertex J S H i j)) e = _
    rw [centeredVertex,readRational_congr e (fst_pair _ _),read_normalize _ _ _ hS]
    simp only [readInteger,eval_mul,QuarticTaylorCoefficientReading.eval_anchor,Complex.sub_re,
      vertex,Complex.natCast_re,Nat.cast_mul]
    rw [sub_div,mul_div_cancel_left₀ _ hSn]
  · change readRational (sndT (centeredVertex J S H i j)) e = _
    rw [centeredVertex,readRational_congr e (snd_pair _ _),read_normalize _ _ _ hS]
    simp only [readInteger,eval_mul,Complex.sub_im,vertex,Complex.natCast_im,Nat.cast_mul,sub_zero]
    rw [sub_div,mul_div_cancel_left₀ _ hSn]

theorem read_normSquare (v : PTm n) (e : Fin n → ℕ) :
    readRational (normSquare v) e = ‖readGaussian v e‖^2 := by
  rw [normSquare,read_add,read_multiply,read_multiply,Complex.sq_norm]
  change _ = readRational (fstT v) e*readRational (fstT v) e+
    readRational (sndT v) e*readRational (sndT v) e
  rfl

theorem read_vertexGuard_iff (v D : PTm n) (e : Fin n → ℕ) (hD : 0 < termValue D e) :
    naturalTerms.Holds (rationalLE (normalize (ZT.ofNat one) (D*D)) (normSquare v)) e ↔
      1/(termValue D e : ℝ) ≤ ‖readGaussian v e‖ := by
  have hd : 0 < termValue (D*D) e := by rw [eval_mul]; exact Nat.mul_pos hD hD
  have hOne : termValue (one : PTm n) e = 1 := rfl
  rw [read_rationalLE_iff,read_normalize _ _ _ hd,readInteger_nat,read_normSquare,
    hOne,eval_mul,Nat.cast_one,Nat.cast_mul]
  have hsq : (1/(termValue D e : ℝ))^2 = 1/((termValue D e : ℝ)*termValue D e) := by
    rw [div_pow,one_pow,pow_two]
  rw [← hsq]
  exact ⟨fun h => le_of_sq_le_sq h (by positivity),fun h => pow_le_pow_left₀ (by positivity) h _⟩

theorem vertex_margin (q J k D S H i j : ℕ) (hD : 0 < D) (hS : 0 < S)
    (hc : naturalTerms.Holds (vertexGuard (num q) (num J) (num k) (num D)
      (num S) (num H) (num i) (num j)) (Fin.elim0 : Fin 0 → ℕ)) :
    1/(D : ℝ) ≤ ‖(computedApproximant q J k).eval (vertex S H i j)‖ := by
  have h := (read_vertexGuard_iff _ (num D) (Fin.elim0 : Fin 0 → ℕ) (by rwa [eval_numeral])).1 hc
  rw [read_scheduled_program,read_centeredVertex _ _ _ _ _ _ (by rwa [eval_numeral]),sub_add_cancel] at h
  simpa only [eval_numeral] using h

theorem re_box_lower {L H : ℕ} {z : ℂ} (hz : InBox L H z) : 1/32 ≤ z.re := by
  have hh := hz.1
  unfold left at hh
  linarith only [hh, show (0 : ℝ) ≤ 1/(16*(L : ℝ)) by positivity]

theorem norm_box_change {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (L H : ℕ) {z w : ℂ} (hz : InBox L H z) (hw : InBox L H w) :
    ‖χ.LFunction z-χ.LFunction w‖ ≤ (QuarticSplitLogDerivative.derivativeCap q H : ℝ)*‖z-w‖ := by
  have hd := DirichletCharacter.differentiable_LFunction hχ
  refine (convex_inBox L H).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivAt.hasDerivWithinAt) (fun x hx => ?_) hw hz
  exact QuarticSplitLogDerivative.norm_nonprincipal_derivative_le χ hχ H
    (re_box_lower hx) hx.2.1 (hx.2.2.trans (by linarith))

theorem mesh_payment (q L H D : ℕ) (hq : 0 < q) (hL : 0 < L) (hD : 0 < D) :
    (QuarticSplitLogDerivative.derivativeCap q H : ℝ)*(2/(denominator q L H D : ℝ))
      ≤ 1/(4*(D : ℝ)) := by
  have hcap : (QuarticSplitLogDerivative.derivativeCap q H : ℝ) ≤
      (PrincipalApproximantBounds.derivativeCap q H : ℝ) := by
    unfold QuarticSplitLogDerivative.derivativeCap PrincipalApproximantBounds.derivativeCap
    push_cast
    have hs : (256 : ℝ)*(1+128*((H : ℝ)+14)) ≤ 2^18*((H : ℝ)+14)^2 := by
      norm_num
      nlinarith only [sq_nonneg (H : ℝ),Nat.cast_nonneg (α := ℝ) H]
    nlinarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) q)]
  exact mesh_payment_of_cap_le q L H D (QuarticSplitLogDerivative.derivativeCap q H) hq hL hD hcap

/-- The finite rational checks on the actual quadratic polynomial give
the original uniform margin for its L-function throughout the box. -/
theorem LFunction_box_margin (q J L H D : ℕ) (hq : Nat.Prime q) (hq₂ : q ≠ 2)
    (hL : 0 < L) (hD : 0 < D) (hHJ : H ≤ J+8) (hc : GridCertified q J L H D)
    {z : ℂ} (hz : InBox L H z) :
    letI : NeZero q := ⟨hq.ne_zero⟩
    1/(2*(D : ℝ)) ≤ ‖(character q hq).LFunction z‖ := by
  letI : NeZero q := ⟨hq.ne_zero⟩
  let S := denominator q L H D
  let k := comparisonPrecision q J D 0
  have hS : 0 < S := by
    have _ := hq.pos
    unfold S denominator PrincipalRightBoxGrid.meshBase PrincipalApproximantBounds.derivativeCap
    positivity
  refine box_margin_of_vertices q L H D hL hD (character q hq).LFunction (computedApproximant q J k).eval
    (fun w hw => (computedApproximant_error q J k hq hq₂
      (mem_inner_disk_of_rectangle J (re_box_lower hw) hw.2.1 (hw.2.2.trans (by exact_mod_cast hHJ)))).trans
      (comparison_payment q J D 0 hD).1)
    (fun z w hz hw hdist =>
      (norm_box_change (character q hq) (character_ne_principal q hq hq₂) L H hz hw).trans
        ((mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg _)).trans (mesh_payment q L H D hq.pos hL hD)))
    (fun i j hi => vertex_margin q J k D S H i.val j.val hD hS (hc i j hi)) hz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticRightBoxGrid
