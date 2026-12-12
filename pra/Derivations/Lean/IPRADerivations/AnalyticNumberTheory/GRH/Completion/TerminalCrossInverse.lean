import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossCoprime
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalEulerDerivative
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Verify the two Bézout identities by finite polynomial remainder
tests. A right inverse modulo the monic polynomial determines
the other cofactor by the very same division. For separability
use an inverse of X times the derivative. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossInverse

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientL1 (subCoefficients subst_subCoefficients)
open GaussianExactMonicSampleSeparation (bezoutIdentity)
open GaussianRationalEulerDerivative (eulerCoefficients euler_length euler_evaluation subst_eulerCoefficients)
open GaussianRationalHorner (evaluate qzero qadd qmul subst_qzero subst_evaluate subst_qadd subst_qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalMonicCompanion (difference_evaluation)
open GaussianRationalMonicReduction (reducedRemainder reducedQuotient reduction_evaluation
  constant constant_evaluation evaluate_congr subst_reducedQuotient subst_reducedRemainder subst_constant)
open GaussianRationalPolynomialBuffers
  (zeros zeros_length zeros_evaluation subst_zeros appendZero subst_appendZero append_evaluation)
open GaussianRationalPolynomialProduct (product product_length product_evaluation subst_product)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr qadd_congr qsub_congr subst_qone)
open GaussianTranslatedNonconstant (recode_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverse (C m U s G d : PTm n) :=
  reducedRemainder C (product U G s d) m (s+d) ≐ constant qone m

def cofactor (C m U s G d : PTm n) :=
  let H := reducedQuotient C (product U G s d) m (s+d)
  subCoefficients (zeros (length H)) H (length H)

ipra_subst inverse [subst_reducedRemainder,subst_product,subst_constant,subst_qone]
ipra_subst cofactor [subst_reducedQuotient,subst_product,subst_subCoefficients,subst_zeros,subst_length]

private theorem cancel (x y : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul (qsub qzero y) x) (qadd (qmul x y) qone) ≐ qone := by
  ipra_gauss_eq

theorem at_point (C m U s G d z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] length C ≐ succ m)
    (monic : Γ ⊢[PRAAx] entry C zero ≐ qone)
    (hU : Γ ⊢[PRAAx] length U ≐ succ s) (hG : Γ ⊢[PRAAx] length G ≐ succ d)
    (h : Γ ⊢[PRAAx] inverse C m U s G d) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate (cofactor C m U s G d) z) (evaluate C z))
      (qmul (evaluate U z) (evaluate G z)) ≐ qone := by
  let P := product U G s d
  let H := reducedQuotient C P m (s+d)
  have div := reduction_evaluation C P m (s+d) z hm hC monic (product_length U G s d)
  have r : Γ ⊢[PRAAx] evaluate (reducedRemainder C P m (s+d)) z ≐ qone :=
    (evaluate_congr h (.eqRefl z)).eqTrans
      ((constant_evaluation qone m z).eqTrans (recode_eq _ qone_canonical))
  have left := (difference_evaluation (Γ := Γ) (zeros (length H)) H (length H) z (zeros_length _) (.eqRefl _)).eqTrans
    (qsub_congr (zeros_evaluation _ _) (.eqRefl _))
  have right := (product_evaluation U G s d z hU hG).eqSymm.eqTrans
    (div.eqTrans (qadd_congr (.eqRefl _) r))
  exact (qadd_congr (qmul_congr left (.eqRefl _)) right).eqTrans (cancel _ _)

theorem identity (C m U s G d : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] length C ≐ succ m)
    (monic : Γ ⊢[PRAAx] entry C zero ≐ qone)
    (hU : Γ ⊢[PRAAx] length U ≐ succ s) (hG : Γ ⊢[PRAAx] length G ≐ succ d)
    (h : Γ ⊢[PRAAx] inverse C m U s G d) :
    Γ ⊢[PRAAx] TerminalCrossCoprime.identity C G (cofactor C m U s G d) U := by
  unfold TerminalCrossCoprime.identity
  ipra_enter with [hm,hC,monic,hU,hG,h] using [subst_length,subst_entry,subst_qone,subst_inverse,subst_cofactor]
  exact at_point _ _ _ _ _ _ _ hm hC monic hU hG h

theorem separable (C m U s : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] length C ≐ succ m)
    (monic : Γ ⊢[PRAAx] entry C zero ≐ qone)
    (hU : Γ ⊢[PRAAx] length U ≐ succ s)
    (h : Γ ⊢[PRAAx] inverse C m U s (eulerCoefficients C m) m) :
    Γ ⊢[PRAAx] bezoutIdentity C (cofactor C m U s (eulerCoefficients C m) m) (appendZero U) := by
  unfold bezoutIdentity
  ipra_enter with [hm,hC,monic,hU,h] using [subst_length,subst_entry,subst_qone,
    subst_inverse,subst_cofactor,subst_eulerCoefficients,subst_appendZero]
  ipra_scope z sh Δ shifting [C,m,U,s]
  have eq := at_point C' m' U' s' _ m' z hm hC monic hU (euler_length _ _) h
  refine Prf.eqTrans (qadd_congr (.eqRefl _) ?_) eq
  have read := append_evaluation (Γ := Δ) U' z
  have mul := euler_evaluation C' m' z hC
  exact (qmul_congr read (.eqRefl _)).eqTrans
    ((GaussianReciprocalHorner.qmul_associative _ _ _).eqTrans (qmul_congr (.eqRefl _) mul.eqSymm))

#print axioms identity
#print axioms separable

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossInverse
