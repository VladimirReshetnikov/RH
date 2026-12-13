import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealColumn

/-! Discard all series entries whose determinant coefficient vanishes.
The test uses the full Gaussian code and the replacement is the
canonical scalar zero, allowing the empty exponential expansion. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qmul subst_qzero subst_qmul)
open GaussianRationalNaturalScale (natScale natScale_as_product)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalFiniteSum (sum termsEqual)
open RationalGaussianEmbedding (embed scalarZero subst_scalarZero subst_embed)
open RationalArithmetic (select subst_select select_zero select_one)
open TerminalJetDivisibility (coefficient subst_coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def supportedScalar (q g : PTm n) :=
  select (eqb q qzero) g scalarZero
ipra_subst supportedScalar

def supportedSeries (F d T : PTm 1) (G : PTm 2) :=
  supportedScalar (coefficient (inst1 F (var 1)) (inst1 d (var 1)) (inst1 T (var 1)) (var 0)) G

theorem supported_series_at (F d T : PTm 1) (G : PTm 2) (i y : PTm n) :
    inst2 (supportedSeries F d T G) i y =
      supportedScalar (coefficient (inst1 F y) (inst1 d y) (inst1 T y) i) (inst2 G i y) := by
  simp only [supportedSeries,inst2,subst_supportedScalar,subst_coefficient,subst_inst1,
    Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem supported_scalar_zero {q : PTm n} (h : Γ ⊢[PRAAx] q ≐ qzero) (g : PTm n) :
    Γ ⊢[PRAAx] supportedScalar q g ≐ scalarZero :=
  select_one _ _ _ (eqb_of_eq h)

theorem supported_scalar_live {q : PTm n} (h : Γ ⊢[PRAAx] neg (q ≐ qzero)) (g : PTm n) :
    Γ ⊢[PRAAx] supportedScalar q g ≐ g :=
  select_zero _ _ _ (eqb_of_ne h)

theorem supported_term (q t g : PTm n) :
    Γ ⊢[PRAAx] qmul (natScale t q) (embed (supportedScalar q g)) ≐ qmul (natScale t q) (embed g) := by
  ipra_cases (eq_or_ne q qzero) as [off,live]
  · have z := (natScale_as_product t q).eqTrans
      ((qmul_congr (.eqRefl _) off).eqTrans (qmul_zero_right _))
    ipra_rw [z] using [subst_qmul]
    exact (qmul_zero_left _).eqTrans (qmul_zero_left _).eqSymm
  · ipra_rw [supported_scalar_live live g] using [subst_qmul,subst_embed]

theorem supported_sum (F d T : PTm 1) (c G : PTm 2) (m y : PTm n) :
    Γ ⊢[PRAAx] sum (gaussianJetBody F d T c (supportedSeries F d T G)) m y ≐
      sum (gaussianJetBody F d T c G) m y := by
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold termsEqual
  ipra_enter [hi]
  rw [gaussian_jet_at,gaussian_jet_at,supported_series_at]
  exact supported_term _ _ _

#print axioms supported_series_at
#print axioms supported_scalar_zero
#print axioms supported_scalar_live
#print axioms supported_term
#print axioms supported_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
