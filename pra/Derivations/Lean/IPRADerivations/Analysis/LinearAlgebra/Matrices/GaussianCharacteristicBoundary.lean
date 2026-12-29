import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianCharacteristicCoefficients
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianPolynomialPrefixZero
import IPRADerivations.Core.Chain

/-! # The last step of the characteristic coefficient recurrence

At zero the indeterminate kills the whole variation. On the other side
the constant terms of the two polynomial tables survive. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalCharacteristicPolynomial (polynomial polynomial_length polynomial_canonical
  polynomial_evaluation)
open GaussianRationalGridCoefficientEquality (bounded_coefficient_range)
open GaussianRationalHorner (evaluate qzero qadd qmul)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianRationalMatrixTrace (trace)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (canonicalCoefficients canonical_coefficient_at qadd_congr
  qmul_congr qmul_zero_left qzero_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem read_constant {P m : PTm n} (len : Γ ⊢[PRAAx] length P ≐ succ m)
    (ok : Γ ⊢[PRAAx] canonicalCoefficients P) :
    Γ ⊢[PRAAx] evaluate P qzero ≐ entry P m :=
  (GaussianPolynomialLowPrefix.evaluate_zero P m len).eqTrans
    (qzero_add _ (canonical_coefficient_at P m ok (bounded_coefficient_range P m m len (le_refl m))))

theorem coefficient_end (A B m : PTm n) :
    Γ ⊢[PRAAx] qzero ≐ qadd (entry (buffer A (matrixProduct A B m) m) m)
      (qmul (trace B m) (entry (polynomial A m) m)) := by
  have v := (buffer_evaluation (Γ := Γ) A (matrixProduct A B m) m qzero).eqSymm.eqTrans
    (read_constant (buffer_length _ _ _) (buffer_canonical _ _ _))
  have c := (polynomial_evaluation (Γ := Γ) A m qzero).eqSymm.eqTrans
    (read_constant (polynomial_length _ _) (polynomial_canonical _ _))
  exact ipra_chain [← qmul_zero_left _, recurrence A B m qzero,
    qadd_congr v ((qmul_congr c (.eqRefl _)).eqTrans (qmul_commutative _ _))]

#print axioms coefficient_end

end LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation
