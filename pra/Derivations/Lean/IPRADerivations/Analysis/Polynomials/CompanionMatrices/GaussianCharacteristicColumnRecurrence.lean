import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianCharacteristicCoefficients
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianPolynomialPrefixZero

/-! # Coefficient recurrence for a single column replacement

Without summing over the replaced column `s`, the polynomial
`replacement A B m s = det(insertColumn (zI - A) B m s)` satisfies:
* `entry (replacement A B m s) 0 ≐ qzero`
* `entry (replacement A B m s) (i + 1) ≐
    entry (replacement A (A B) m s) i + B_{s,s} * entry (polynomial A m) i`
  for `i < m`
* `entry (replacement A (A B) m s) m + B_{s,s} * entry (polynomial A m) m ≐ qzero`
  at the constant slot `i = m`. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianPolynomialDeterminant (determinant_canonical)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalCharacteristicPolynomial (polynomial polynomial_length polynomial_evaluation
  subst_polynomial shiftedTable)
open GaussianRationalCoefficientScaling (scaled scaled_lookup scaled_length evaluation_linearity)
open GaussianRationalGridCoefficientEquality (coefficient_recode_equal bounded_coefficient_range gridEqual)
open GaussianRationalHorner (evaluate qmul qadd qzero qadd_canonical canonical)
open GaussianRationalLinearProduct (padded_inside)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct)
open GaussianRationalPolynomialBuffers (added added_lookup added_length added_evaluation leftPad
  pad_length pad_evaluation pad_leading pad_tail appendZero append_length append_lookup
  append_evaluation subst_appendZero subst_leftPad)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qzero_canonical qzero_add
  qmul_zero_left canonicalCoefficients canonical_coefficient_at)
open GaussianTranslatedNonconstant (recode_congr recode_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i m s : PTm n}

theorem replacement_canonical (A B m s : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (replacement A B m s) :=
  determinant_canonical (mixed A B m s) m one

def columnRhs (A B m s : PTm n) :=
  added (replacement A (matrixProduct A B m) m s) (scaled (polynomial A m) (cell B s s)) (succ m)

ipra_subst columnRhs

theorem columnRhs_length (A B m s : PTm n) :
    Γ ⊢[PRAAx] length (columnRhs A B m s) ≐ succ m := added_length _ _ _

theorem columnRhs_entry (A B : PTm n) (hi : Γ ⊢[PRAAx] le i m) : Γ ⊢[PRAAx]
    entry (columnRhs A B m s) i ≐ qadd (entry (replacement A (matrixProduct A B m) m s) i)
      (qmul (cell B s s) (entry (polynomial A m) i)) :=
  (added_lookup _ _ _ _ ((succ_monus_succ _ _).eqTrans hi)).eqTrans
    (qadd_congr (.eqRefl _) (scaled_lookup _ _ _ (bounded_coefficient_range _ _ _
      (polynomial_length _ _) hi)))

theorem columnRhs_evaluation (A B z : PTm n) (hs : Γ ⊢[PRAAx] lt s m) : Γ ⊢[PRAAx]
    evaluate (columnRhs A B m s) z ≐
      qmul z (GaussianScalarDeterminant.scalarDet (GaussianColumnLinearity.insertColumn (shiftedTable A m z) B m s) m) := by
  refine (added_evaluation _ _ _ _ (replacement_length A (matrixProduct A B m) m s)
    ((scaled_length _ (cell B s s)).eqTrans (polynomial_length A m))).eqTrans
      (Prf.eqTrans ?_ (column_step A B z hs).eqSymm)
  exact qadd_congr (replacement_evaluation _ _ _ hs) ((evaluation_linearity _ _ _).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_congr (polynomial_evaluation _ _ _) (.eqRefl _))))

theorem column_grid (A B : PTm n) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] gridEqual (appendZero (replacement A B m s)) (leftPad (columnRhs A B m s) one) (succ m) := by
  unfold gridEqual
  ipra_enter [hi] with [hs] using [subst_appendZero,subst_replacement,subst_leftPad,subst_columnRhs]
  exact (append_evaluation _ _).eqTrans ((qmul_commutative _ _).eqTrans
    ((qmul_congr (.eqRefl _) (replacement_evaluation _ _ _ hs)).eqTrans
      ((columnRhs_evaluation _ _ _ hs).eqSymm.eqTrans (pad_evaluation _ _ _).eqSymm)))

private theorem read_col_grid {C D a b : PTm n} (hC : Γ ⊢[PRAAx] length C ≐ succ m)
    (hD : Γ ⊢[PRAAx] length D ≐ succ m) (h : Γ ⊢[PRAAx] gridEqual C D m)
    (hi : Γ ⊢[PRAAx] le i m) (ec : Γ ⊢[PRAAx] entry C i ≐ a)
    (ed : Γ ⊢[PRAAx] entry D i ≐ b) (ha : Γ ⊢[PRAAx] canonical a) (hb : Γ ⊢[PRAAx] canonical b) :
    Γ ⊢[PRAAx] a ≐ b :=
  (recode_eq _ ha).eqSymm.eqTrans ((recode_congr ec.eqSymm).eqTrans
    ((coefficient_recode_equal _ _ _ _ hC hD h hi).eqTrans
      ((recode_congr ed).eqTrans (recode_eq _ hb))))

private theorem read_col_shift (A B : PTm n) {b : PTm n} (hs : Γ ⊢[PRAAx] lt s m)
    (hi : Γ ⊢[PRAAx] le i m) (ed : Γ ⊢[PRAAx] entry (leftPad (columnRhs A B m s) one) i ≐ b)
    (hb : Γ ⊢[PRAAx] canonical b) :
    Γ ⊢[PRAAx] entry (replacement A B m s) i ≐ b := by
  have hr := bounded_coefficient_range _ _ _ (replacement_length A B m s) hi
  exact read_col_grid ((append_length _).eqTrans (congrSucc (replacement_length A B m s)))
    ((pad_length _ _).eqTrans ((congrAdd (.eqRefl one) (columnRhs_length A B m s)).eqTrans (by ipra_ring)))
    (column_grid A B hs) (le_trans hi (le_succ_self _))
    ((append_lookup _ _ (le_trans (le_succ_self _) hr)).eqTrans (padded_inside _ _ _ hr))
    ed (canonical_coefficient_at _ _ (replacement_canonical _ _ _ _) hr) hb

theorem replacement_zero (A B : PTm n) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] entry (replacement A B m s) zero ≐ qzero :=
  read_col_shift _ _ hs (zero_le _) (pad_leading _ _ _ (le_refl _)) qzero_canonical

theorem replacement_coeff_step (A B : PTm n) (hs : Γ ⊢[PRAAx] lt s m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (replacement A B m s) (succ i) ≐
      qadd (entry (replacement A (matrixProduct A B m) m s) i)
        (qmul (cell B s s) (entry (polynomial A m) i)) := by
  have h := le_trans (le_succ_self _) hi
  refine read_col_shift A B hs hi ?_ (qadd_canonical _ _)
  exact (entry_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] succ i ≐ one+i)).eqTrans
    ((pad_tail _ _ _ (bounded_coefficient_range _ _ _ (columnRhs_length A B m s) h)).eqTrans
      (columnRhs_entry _ _ h))

theorem replacement_terminal (A B : PTm n) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] qadd (entry (replacement A (matrixProduct A B m) m s) m)
      (qmul (cell B s s) (entry (polynomial A m) m)) ≐ qzero := by
  have ev0 := (GaussianPolynomialLowPrefix.evaluate_zero (columnRhs A B m s) m (columnRhs_length A B m s)).eqSymm.eqTrans
    ((columnRhs_evaluation A B qzero hs).eqTrans (qmul_zero_left _))
  exact (columnRhs_entry A B (le_refl m)).eqSymm.eqTrans
    ((qzero_add _ (canonical_coefficient_at _ _ (GaussianRationalMonicReduction.added_canonical _ _ _)
      (bounded_coefficient_range _ _ _ (columnRhs_length A B m s) (le_refl m)))).eqSymm.eqTrans ev0)

#print axioms replacement_canonical
#print axioms columnRhs_length
#print axioms columnRhs_entry
#print axioms columnRhs_evaluation
#print axioms column_grid
#print axioms replacement_zero
#print axioms replacement_coeff_step
#print axioms replacement_terminal

end LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation
