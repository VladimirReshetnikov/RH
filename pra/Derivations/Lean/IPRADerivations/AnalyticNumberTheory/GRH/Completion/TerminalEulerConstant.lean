import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicSameDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalEulerQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalQuotientDomain

/-! The constant coefficient of X C′ reduced modulo the monic
polynomial C is −m C(0). Thus the nonvanishing needed for the
Euler rank test reduces to a single original coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEulerConstant

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (monic_head monic_tail monic_length values_lookup row_shape_at)
open GaussianRationalEulerDerivative (eulerCoefficients euler_length euler_coefficient)
open GaussianRationalHorner (qzero qmul qmul_canonical represents_congr zero_represents ofGaussian_canonical)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianRationalMetric (qsub)
open GaussianRationalMonicSameDegree (coefficient)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents natScale_congr natScale_zero natScale_as_product)
open GaussianRationalPolynomialProductDegree (multiply_nonzero)
open GaussianRationalSyntheticCoefficientValues (singleton_evaluation)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_congr qzero_canonical)
open GaussianReciprocalHorner (qmul_one_right qadd_zero_right numerator_unique)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalGaussianEmbedding (embed embed_canonical scalarZero)
open RationalIntegerNormalization (positive_form)
open RationalMonicScalarRemainderSpecialization (scalarRows scalar_remainder)
open RationalMonicVandermondeResidual (coefficientRows)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalCrossScalar (rows read)
open TerminalEulerQuotient (original)
open TerminalEulerRows (element euler ready)
open TerminalQuotientKernel (zeroAt at_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem last (P m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] entry (original P m) m ≐ embed (entry P (pred m)) := by
  have h := positive_form hm
  have hi : Γ ⊢[PRAAx] lt (pred m) m := le_congr h (.eqRefl _) (le_refl m)
  have tail := monic_tail (coefficientRows (rows P m) m) m (embed scalarZero) (pred m) hi
  exact (entry_congr (.eqRefl _) h).eqTrans (tail.eqTrans
    ((values_lookup _ _ _ _ hi).eqSymm.eqTrans (read P m (pred m) hi)))

theorem lead (P m : PTm n) :
    Γ ⊢[PRAAx] entry (eulerCoefficients (original P m) m) zero ≐ naturalPoint m := by
  have head := monic_head (Γ := Γ) (coefficientRows (rows P m) m) m (embed scalarZero)
  exact (euler_coefficient _ _ _ (Common.one_le_succ m)).eqTrans
    ((natScale_congr (monus_zero m) head).eqTrans ((natScale_as_product _ _).eqTrans
      (qmul_one_right _ (ofGaussian_canonical _ _ (le_refl one)))))

private theorem read_at (G m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] embed (cell G i zero) ≐ entry (scalarRows G m) i := by
  have len := row_shape_at _ _ _ i (embedded_row_shape G m zero) hi
  exact ((values_lookup _ _ _ _ hi).eqTrans ((singleton_evaluation _ _ len).eqSymm.eqTrans
    ((recode_congr (matrix_lookup G m one i zero hi (le_refl one))).eqTrans
      (recode_eq _ (embed_canonical _))))).eqSymm

theorem constant (P m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] embed (cell (element P m) (pred m) zero) ≐
      qsub qzero (qmul (naturalPoint m) (embed (entry P (pred m)))) := by
  let C := original P m
  let E := eulerCoefficients C m
  have eq := positive_form hm
  have hi : Γ ⊢[PRAAx] lt (pred m) m := le_congr eq (.eqRefl _) (le_refl m)
  have rem := scalar_remainder _ _ _ _ (ready P m hm)
  ipra_rw [euler P m] at rem
  have step := coefficient C E m (pred m) hm (monic_length _ _ _) (monic_head _ _ _) (euler_length _ _) hi
  have tail := (euler_coefficient C m m (le_refl (succ m)) (Γ := Γ)).eqTrans
    ((natScale_congr (monus_self m) (.eqRefl _)).eqTrans (natScale_zero _))
  exact (read_at (element P m) m (pred m) hi).eqTrans ((entry_congr rem (.eqRefl _)).eqTrans
    (step.eqTrans (qsub_congr ((entry_congr (.eqRefl E) eq.eqSymm).eqTrans tail)
      (qmul_congr (lead P m) ((entry_congr (.eqRefl C) eq.eqSymm).eqTrans (last P m hm))))))

private theorem natural_ne (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] neg (naturalPoint m ≐ qzero) := by
  refine .impI ?_
  let Δ := (naturalPoint m ≐ qzero) :: Γ
  have eq := numerator_unique qzero _ _ one
    (represents_congr (Prf.hyp0 : Δ ⊢[PRAAx] _) (GaussianRootAlgebra.equal_refl _)
      (.eqRefl _) (natural_point_represents m)) (zero_represents _)
  have re := GaussianRootAlgebra.equal_re eq
  have h : Δ ⊢[PRAAx] m ≐ zero := by
    ipra_lc [GaussianRootAlgebra.re_scale,GaussianRootAlgebra.re_one,GaussianRootAlgebra.re_zero] re
  exact (Common.ne_of_lt hm.wk).impE h.eqSymm

theorem nonzero (P m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] neg (embed (entry P (pred m)) ≐ qzero)) :
    Γ ⊢[PRAAx] neg (zeroAt (element P m) m) := by
  let x := qmul (naturalPoint m) (embed (entry P (pred m)))
  have prod := multiply_nonzero _ _ (ofGaussian_canonical _ _ (le_refl one))
    (embed_canonical _) (natural_ne m hm) h
  have hi : Γ ⊢[PRAAx] lt (pred m) m := le_congr (positive_form hm) (.eqRefl _) (le_refl m)
  refine .impI (prod.wk.impE ?_)
  have e := (constant P m hm).eqSymm.wk.eqTrans (at_cell _ _ _ Prf.hyp0 hi.wk)
  exact (qadd_zero_right x (qmul_canonical _ _)).eqSymm.eqTrans
    ((qadd_congr (.eqRefl x) e.eqSymm).eqTrans (add_sub_right x qzero qzero_canonical))

#print axioms constant
#print axioms nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEulerConstant
