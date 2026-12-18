import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexQuadraticField
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairCalibration

/-! Certify the substitution X ↦ −X at either of the two labels.
The monic relation is exact at i. On every observed mesh the
quadratic residual already bounds the conjugation discrepancy. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianArctangentCayleyValues (imaginaryPoint)
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianRationalCartesian (conjugate)
open GaussianRationalConjugation (point_congr point_zero)
open GaussianRationalHorner (evaluate qzero horner_canonical)
open GaussianRationalMonicReduction (reduction_evaluation evaluate_congr)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qzero_add)
open RationalGaussianQuadratic (modulus reflection reflection_value zero_coefficients conjugation_bound)
open RationalPolynomialGaussianEmbedding (coefficients_length)
open TerminalEulerQuotient (original)
open TerminalGeneratorReadback (value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i u D : PTm n}

theorem reflected_root : Γ ⊢[PRAAx]
    evaluate (original (modulus : PTm n) two) (value reflection two imaginaryPoint) ≐ qzero :=
  (evaluate_congr (.eqRefl _) ((reflection_value _).eqTrans conjugate.eqSymm)).eqTrans
    ((original_point _ _ _).eqSymm.eqTrans
      ((point_congr RationalGaussianQuadratic.root).eqTrans point_zero))

theorem quadratic_preserves : Γ ⊢[PRAAx] preserves modulus reflection two := by
  let F := (modulus : PTm n)
  let C := (reflection : PTm n)
  let T := composite F C two
  let z := (imaginaryPoint : PTm n)
  have cv : Γ ⊢[PRAAx] value C (succ (pred two)) z ≐ value C two z :=
    evaluate_congr (RationalPolynomialDeterminantTermsGaussianEmbedding.coefficients_congr
      (.eqRefl _) (congrSucc (pred_succ one))) (.eqRefl _)
  have e : Γ ⊢[PRAAx] value T (succ (degree two)) z ≐ qzero :=
    (substitution (monic F two) C (pred two) (succ two) z).eqTrans
      ((evaluate_congr (monic_coeffs _ _) cv).eqTrans reflected_root)
  apply zero_coefficients
  refine (evaluate_congr (reduce_coeffs F T two (degree two) Common.one_le_two) (.eqRefl _)).eqTrans ?_
  have div := reduction_evaluation (Γ := Γ) (original F two) (coeffs T (succ (degree two)))
    two (degree two) z Common.one_le_two (monic_length _ _ _) (monic_head _ _ _) (coefficients_length _ _)
  have vanish := (qmul_congr (Γ := Γ) RationalGaussianQuadratic.root
    (.eqRefl (evaluate (multiplier F C two) z))).eqTrans (qmul_zero_left _)
  exact (div.eqTrans ((qadd_congr vanish (.eqRefl _)).eqTrans
    (qzero_add _ (horner_canonical _ _ _)))).eqSymm.eqTrans e

theorem quadratic_conjugates (hi : Γ ⊢[PRAAx] lt i two)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le D u) :
    Γ ⊢[PRAAx] conjugates modulus reflection two u i D :=
  conjugation_bound hd (root_bounds _ _ _ _ _ hi quadratic_rank hd hu).andE₂

theorem quadratic_certified (hi : Γ ⊢[PRAAx] lt i two) :
    Γ ⊢[PRAAx] certified modulus reflection two i := by
  have hd : Γ ⊢[PRAAx] le one (threshold modulus two) :=
    le_trans (Common.one_le_succ _) (le_add_left _ _)
  exact .andI quadratic_preserves (quadratic_conjugates hi hd (le_add_left _ _))

#print axioms quadratic_preserves
#print axioms quadratic_certified

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
