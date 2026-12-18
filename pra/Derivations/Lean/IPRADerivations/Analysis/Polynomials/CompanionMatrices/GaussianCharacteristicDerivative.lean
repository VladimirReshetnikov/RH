import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianCharacteristicWordDerivative

/-! # Derivative of the characteristic polynomial by column replacement

Across a prefix of the signed words, interchange the order of the sums
over the columns and the words. At the full length this computes the
derivative without dividing by the determinant at any argument. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count)
open GaussianColumnLinearity (insertColumn subst_insertColumn)
open GaussianPolynomialDeterminant (wordCode subst_wordCode partialDeterminant
  subst_partialDeterminant prefix_zero prefix_succ prefix_length)
open GaussianPolynomialDeterminantTerms (signPoint subst_signPoint term_length)
open GaussianRationalCharacteristicPolynomial (characteristicTable subst_characteristicTable
  shiftedTable subst_shiftedTable polynomial)
open GaussianRationalDerivativeBuffers (zeros_derivative added_derivative)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianScalarDeterminant (scalar_leibniz signedBody signed_body_at)
open GaussianScalarIdentityDeterminant (identityTable subst_identityTable)

local notation "derivative" => GaussianRationalHornerDerivative.evaluate

variable {n : ℕ} {Γ : List (Fm PTm n)}

def prefixColumn : PTm 2 :=
  let Z := fstT (var 1)
  let m := fstT (sndT (var 1))
  let t := sndT (sndT (var 1))
  sum signedBody t (pairT (insertColumn Z (identityTable m) m (var 0)) m)

def replacements (Z m t : PTm n) := sum prefixColumn m (data Z m t)
ipra_subst replacements

theorem prefix_column_at (Z m t j : PTm n) :
    Γ ⊢[PRAAx] inst2 prefixColumn j (data Z m t) ≐
      sum signedBody t (pairT (insertColumn Z (identityTable m) m j) m) := by
  ipra_eval [prefixColumn,data]

theorem replacement_step (Z m t : PTm n) : Γ ⊢[PRAAx]
    replacements Z m (succ t) ≐ qadd (replacements Z m t)
      (qmul (signPoint m (wordCode m t)) (wordSum Z m (wordCode m t) m)) := by
  ipra_qsum_congr [hj] using [replacements,wordSum,subst_data,subst_wordData,
    subst_signPoint,subst_wordCode]
  ipra_scope j sh Δ shifting [Z,m,t]
  exact (prefix_column_at _ _ _ _).eqTrans ((GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans
    (qadd_congr (prefix_column_at _ _ _ _).eqSymm
      ((signed_body_at _ _ _).eqTrans (qmul_congr (.eqRefl _) (word_body_at _ _ _ _ _).eqSymm))))

theorem prefix_derivative (A m z t : PTm n) : Γ ⊢[PRAAx]
    derivative (partialDeterminant (characteristicTable A m) m one t) z ≐
      replacements (shiftedTable A m z) m t := by
  ipra_induct_upto t (trivial) using [GaussianRationalHornerDerivative.subst_evaluate,
    subst_partialDeterminant,subst_characteristicTable,subst_replacements,subst_shiftedTable]
  · refine (derivative_congr _ (prefix_zero _ _ _)).eqTrans ((zeros_derivative _ _).eqTrans
      (Prf.eqSymm ?_))
    unfold replacements
    ipra_qsum_zero [hj] using [subst_data,subst_shiftedTable]
    exact (prefix_column_at _ _ _ _).eqTrans (GaussianRationalFiniteSum.sum_zero _ _)
  · ipra_step [ih,ht] using [GaussianRationalHornerDerivative.subst_evaluate,
      subst_partialDeterminant,subst_characteristicTable,subst_replacements,subst_shiftedTable]
    ipra_scope i sh Δ shifting [A,m,z]
    let C := characteristicTable A' m'
    exact (derivative_congr z' (prefix_succ C m' one i)).eqTrans
      ((added_derivative _ _ _ _ (prefix_length C m' one i) (term_length C m' one (wordCode m' i))).eqTrans
        ((qadd_congr ih (term_derivative A' m' (wordCode m' i) z')).eqTrans
          (replacement_step _ _ _).eqSymm))

theorem polynomial_derivative (A m z : PTm n) : Γ ⊢[PRAAx]
    derivative (polynomial A m) z ≐ variation (shiftedTable A m z) (identityTable m) m := by
  refine (prefix_derivative A m z (count m)).eqTrans ?_
  ipra_qsum_congr [hj] using [replacements,variation,subst_data,subst_shiftedTable,
    subst_identityTable,Foundations.RuntimePermutationWords.subst_count]
  exact (prefix_column_at _ _ _ _).eqTrans
    ((scalar_leibniz _ _).eqSymm.eqTrans (body_at _ _ _ _).eqSymm)

#print axioms replacement_step
#print axioms prefix_derivative
#print axioms polynomial_derivative

end LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation
