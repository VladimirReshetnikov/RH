import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianCharacteristicDerivative
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianCharacteristicVariationBuffer
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalEulerDerivative
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalGridCoefficientEquality

/-! # Coefficient recurrences for the characteristic determinant

Read the column identity on the finite grid, correcting for the shift of
one position caused by multiplication by the indeterminate. At the identity
direction, the Euler derivative keeps the original polynomial width. -/

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianRationalCharacteristicPolynomial (polynomial polynomial_length polynomial_evaluation
  subst_polynomial shiftedTable)
open GaussianRationalCoefficientScaling (scaled scaled_lookup scaled_length evaluation_linearity)
open GaussianRationalEulerDerivative (eulerCoefficients euler_coefficient euler_length
  euler_evaluation subst_eulerCoefficients)
open GaussianRationalGridCoefficientEquality (coefficient_recode_equal bounded_coefficient_range gridEqual)
open GaussianRationalHorner (evaluate qmul qadd qzero qadd_canonical canonical)
open GaussianRationalLinearProduct (padded_inside)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianRationalMatrixTrace (trace)
open GaussianRationalNaturalScale (natScale natScale_canonical)
open GaussianRationalPolynomialBuffers (added added_lookup added_length added_evaluation leftPad
  pad_length pad_evaluation pad_leading pad_tail appendZero append_length append_lookup
  append_evaluation subst_appendZero subst_leftPad)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qzero_canonical canonical_coefficient_at)
open GaussianScalarIdentityDeterminant (identityTable subst_identityTable)
open GaussianTranslatedNonconstant (recode_congr recode_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i m : PTm n}

def rhs (A B m : PTm n) := added (buffer A (matrixProduct A B m) m)
  (scaled (polynomial A m) (trace B m)) (succ m)
ipra_subst rhs

private theorem rhs_length (A B m : PTm n) :
    Γ ⊢[PRAAx] length (rhs A B m) ≐ succ m := added_length _ _ _

private theorem rhs_entry (A B : PTm n) (hi : Γ ⊢[PRAAx] le i m) : Γ ⊢[PRAAx]
    entry (rhs A B m) i ≐ qadd (entry (buffer A (matrixProduct A B m) m) i)
      (qmul (trace B m) (entry (polynomial A m) i)) :=
  (added_lookup _ _ _ _ ((succ_monus_succ _ _).eqTrans hi)).eqTrans
    (qadd_congr (.eqRefl _) (scaled_lookup _ _ _ (bounded_coefficient_range _ _ _
      (polynomial_length _ _) hi)))

private theorem rhs_evaluation (A B m z : PTm n) : Γ ⊢[PRAAx]
    evaluate (rhs A B m) z ≐ qmul z (variation (shiftedTable A m z) B m) := by
  refine (added_evaluation _ _ _ _ (buffer_length A (matrixProduct A B m) m)
    ((scaled_length _ (trace B m)).eqTrans (polynomial_length A m))).eqTrans
      (Prf.eqTrans ?_ (recurrence A B m z).eqSymm)
  exact qadd_congr (buffer_evaluation _ _ _ _) ((evaluation_linearity _ _ _).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_congr (polynomial_evaluation _ _ _) (.eqRefl _))))

private theorem grid (A B m : PTm n) :
    Γ ⊢[PRAAx] gridEqual (appendZero (buffer A B m)) (leftPad (rhs A B m) one) (succ m) := by
  unfold gridEqual
  ipra_enter [hi] using [subst_appendZero,subst_buffer,subst_leftPad,subst_rhs]
  exact (append_evaluation _ _).eqTrans ((qmul_commutative _ _).eqTrans
    ((qmul_congr (.eqRefl _) (buffer_evaluation _ _ _ _)).eqTrans
      ((rhs_evaluation _ _ _ _).eqSymm.eqTrans (pad_evaluation _ _ _).eqSymm)))

private theorem grid_euler (A m : PTm n) :
    Γ ⊢[PRAAx] gridEqual (eulerCoefficients (polynomial A m) m) (rhs A (identityTable m) m) m := by
  unfold gridEqual
  ipra_enter [hi] using [subst_eulerCoefficients,subst_polynomial,subst_rhs,subst_identityTable]
  exact (euler_evaluation _ _ _ (polynomial_length _ _)).eqTrans
    ((qmul_congr (.eqRefl _) (polynomial_derivative _ _ _)).eqTrans (rhs_evaluation _ _ _ _).eqSymm)

private theorem read_grid {C D a b : PTm n} (hC : Γ ⊢[PRAAx] length C ≐ succ m)
    (hD : Γ ⊢[PRAAx] length D ≐ succ m) (h : Γ ⊢[PRAAx] gridEqual C D m)
    (hi : Γ ⊢[PRAAx] le i m) (ec : Γ ⊢[PRAAx] entry C i ≐ a)
    (ed : Γ ⊢[PRAAx] entry D i ≐ b) (ha : Γ ⊢[PRAAx] canonical a) (hb : Γ ⊢[PRAAx] canonical b) :
    Γ ⊢[PRAAx] a ≐ b :=
  (recode_eq _ ha).eqSymm.eqTrans ((recode_congr ec.eqSymm).eqTrans
    ((coefficient_recode_equal _ _ _ _ hC hD h hi).eqTrans
      ((recode_congr ed).eqTrans (recode_eq _ hb))))

private theorem read_shift (A B : PTm n) {b : PTm n} (hi : Γ ⊢[PRAAx] le i m)
    (ed : Γ ⊢[PRAAx] entry (leftPad (rhs A B m) one) i ≐ b) (hb : Γ ⊢[PRAAx] canonical b) :
    Γ ⊢[PRAAx] entry (buffer A B m) i ≐ b := by
  have hr := bounded_coefficient_range _ _ _ (buffer_length A B m) hi
  exact read_grid ((append_length _).eqTrans (congrSucc (buffer_length A B m)))
    ((pad_length _ _).eqTrans ((congrAdd (.eqRefl one) (rhs_length A B m)).eqTrans (by ipra_ring)))
    (grid A B m) (le_trans hi (le_succ_self _))
    ((append_lookup _ _ (le_trans (le_succ_self _) hr)).eqTrans (padded_inside _ _ _ hr))
    ed (canonical_coefficient_at _ _ (buffer_canonical _ _ _) hr) hb

theorem coefficient_zero (A B m : PTm n) :
    Γ ⊢[PRAAx] entry (buffer A B m) zero ≐ qzero :=
  read_shift _ _ (zero_le _) (pad_leading _ _ _ (le_refl _)) qzero_canonical

theorem coefficient_step (A B : PTm n) (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx]
    entry (buffer A B m) (succ i) ≐ qadd (entry (buffer A (matrixProduct A B m) m) i)
      (qmul (trace B m) (entry (polynomial A m) i)) := by
  have h := le_trans (le_succ_self _) hi
  refine read_shift A B hi ?_ (qadd_canonical _ _)
  exact (entry_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] succ i ≐ one+i)).eqTrans
    ((pad_tail _ _ _ (bounded_coefficient_range _ _ _ (rhs_length A B m) h)).eqTrans
      (rhs_entry _ _ h))

theorem euler_step (A : PTm n) (hi : Γ ⊢[PRAAx] le i m) : Γ ⊢[PRAAx]
    natScale (monus m i) (entry (polynomial A m) i) ≐
      qadd (entry (buffer A (matrixProduct A (identityTable m) m) m) i)
        (qmul (trace (identityTable m) m) (entry (polynomial A m) i)) :=
  read_grid (euler_length _ _) (rhs_length _ _ _) (grid_euler _ _) hi
    (euler_coefficient _ _ _ ((succ_monus_succ _ _).eqTrans hi)) (rhs_entry _ _ hi)
    (natScale_canonical _ _) (qadd_canonical _ _)

#print axioms coefficient_zero
#print axioms coefficient_step
#print axioms euler_step

end LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation
