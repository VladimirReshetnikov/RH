import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantDeficiency
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianCompletedVandermondeProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! Right multiplication by the identity with column s replaced by v
replaces that column by the product with v. Its determinant is the
original determinant times v_s. This includes v_s = 0. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.Analysis.GaussianScalarColumnReplacement

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (count retained_bound retained_valid checker_reflection)
open GaussianCompletedVandermondeProduct (right_delta_dot)
open GaussianPolynomialDeterminant (wordCode)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiniteProduct
  (qprod product_index_congr product_split product_succ offset_at raw_one_left)
open GaussianRationalHorner (qmul)
open GaussianRationalLagrangeCardinals (delta_equal)
open GaussianRationalMatrixFiniteSums (matrixProduct product_lookup scalar_body_at scalarDot)
open GaussianRationalProductAlgebra (product_one_of_terms)
open GaussianRationalRowElimination (rowDot dot_body_at)
open GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_right)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDeterminant
  (scalarDet scalar_leibniz signedTerm signed_body_at scalarSum)
open GaussianScalarDeterminantDeficiency (changeColumn lookup other)
open GaussianScalarIdentityDeterminant
  (identityWord identityTable identity_det selected_term_one different_word_product_zero)
open GaussianScalarTriangularDeterminant
  (diagonalProduct diagonalBody diagonal_body_at selected_term)
open GaussianTranslatedNonconstant (recode recode_canonical)
open RationalArithmetic (select_one select_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def replaced (A v m s : PTm n) := matrixProduct A (changeColumn v m s) m

ipra_subst replaced

private theorem one_at (v m s i : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hne : Γ ⊢[PRAAx] neg (i ≐ s)) :
    Γ ⊢[PRAAx] inst2 diagonalBody i (changeColumn v m s) ≐ qone := by
  rw [diagonal_body_at]
  exact (lookup v m s i i hi hi).eqTrans
    ((select_zero _ _ _ (eqb_of_ne hne)).eqTrans (delta_equal _ _ (.eqRefl _)))

private theorem tail_index (s i m : PTm n) (hs : Γ ⊢[PRAAx] lt s m)
    (hi : Γ ⊢[PRAAx] lt i (monus m (succ s))) :
    Γ ⊢[PRAAx] lt (succ s+i) m :=
  le_congr (by ipra_ring) (eq_add_of_le hs).eqSymm (add_le_add₂ (le_refl (succ s)) hi)

theorem diagonal (v m s : PTm n) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] diagonalProduct (changeColumn v m s) m ≐ recode (entry v s) := by
  let X := changeColumn v m s
  have l : Γ ⊢[PRAAx] qprod diagonalBody s X ≐ qone := by
    refine product_one_of_terms _ _ _ ?_
    dsimp only [X]
    ipra_enter [hi] with [hs]
    simpa only [diagonal_body_at,Syn.shift] using one_at (Syn.shift v) _ _ _ (le_trans hi (le_of_lt hs)) (Common.ne_of_lt hi)
  have r : Γ ⊢[PRAAx] qprod (offB diagonalBody) (monus m (succ s)) (pairT (succ s) X) ≐ qone := by
    refine product_one_of_terms _ _ _ ?_
    dsimp only [X]
    ipra_enter [hi] with [hs]
    ipra_scope i sh Δ shifting [v,m,s]
    refine (offset_at diagonalBody (succ s') i _).eqTrans (one_at _ _ _ _ (tail_index s' i m' hs hi) ?_)
    exact .impI ((Common.ne_of_lt (le_add_right (succ s') i)).impE Prf.hyp0.eqSymm)
  have e : Γ ⊢[PRAAx] inst2 diagonalBody s X ≐ entry v s := by
    rw [diagonal_body_at]
    exact (lookup v m s s s hs hs).eqTrans (select_one _ _ _ (eqb_of_eq (.eqRefl _)))
  have a := (product_succ diagonalBody s X).eqTrans
    ((qmul_congr l e).eqTrans (raw_one_left (entry v s)))
  exact (product_index_congr diagonalBody (eq_add_of_le hs) (.eqRefl X)).eqTrans
    ((product_split _ _ _ _).eqTrans ((qmul_congr a r).eqTrans
      (qmul_one_right _ (recode_canonical _))))

theorem term (v m s t : PTm n) (hs : Γ ⊢[PRAAx] lt s m)
    (ht : Γ ⊢[PRAAx] lt t (count m)) :
    Γ ⊢[PRAAx] signedTerm (changeColumn v m s) m t ≐
      qmul (recode (entry v s)) (signedTerm (identityTable m) m t) := by
  have hw := retained_bound m t ht
  have hp := (checker_reflection m (wordCode m t)).iffMpr (retained_valid m t ht)
  ipra_cases (eq_or_ne (wordCode m t) (identityWord m)) as [eq,ne] with [hs,hw,hp]
  · exact (selected_term _ _ _ eq).eqTrans ((diagonal v m s hs).eqTrans
      ((qmul_congr (.eqRefl _) (selected_term_one _ _ eq)).eqTrans
        (qmul_one_right _ (recode_canonical _))).eqSymm)
  · have a := (qmul_congr (.eqRefl (GaussianPolynomialDeterminantTerms.signPoint m (wordCode m t)))
      (other v m s _ hw hp ne)).eqTrans (qmul_zero_right _)
    have b := (qmul_congr (.eqRefl (GaussianPolynomialDeterminantTerms.signPoint m (wordCode m t)))
      (different_word_product_zero _ _ hw ne)).eqTrans (qmul_zero_right _)
    exact a.eqTrans ((qmul_congr (.eqRefl _) b).eqTrans (qmul_zero_right _)).eqSymm

theorem factor (v m s : PTm n) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] scalarDet (changeColumn v m s) m ≐ recode (entry v s) := by
  have e := (scalar_leibniz (Γ := Γ) (identityTable m) m).eqSymm.eqTrans (identity_det m)
  refine (scalar_leibniz _ _).eqTrans (Prf.eqTrans ?_
    ((qmul_congr (.eqRefl _) e).eqTrans (qmul_one_right _ (recode_canonical _))))
  unfold scalarSum
  ipra_qsum_congr [ht] with [hs]
  ipra_scope t sh Δ shifting [v,m,s]
  exact (signed_body_at _ _ _).eqTrans
    ((term v' m' s' t hs ht).eqTrans (qmul_congr (.eqRefl _) (signed_body_at _ _ _).eqSymm))

theorem determinant (A v m s : PTm n) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] scalarDet (replaced A v m s) m ≐ qmul (scalarDet A m) (recode (entry v s)) :=
  (GaussianScalarDeterminantMultiplication.scalar_det_multiply _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (factor v m s hs))

theorem selected (A v m s i : PTm n) (hs : Γ ⊢[PRAAx] lt s m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (replaced A v m s) i s ≐ rowDot A m v i := by
  refine (product_lookup _ _ _ _ _ hi hs).eqTrans ?_
  unfold scalarDot rowDot
  ipra_qsum_congr [hj] with [hs]
  ipra_scope j sh Δ shifting [v,m,s]
  refine (scalar_body_at _ _ _ _ _).eqTrans (Prf.eqTrans (qmul_congr (.eqRefl _) ?_)
    (dot_body_at _ _ _ _).eqSymm)
  exact (lookup v' m' s' j s' hj hs).eqTrans (select_one _ _ _ (eqb_of_eq (.eqRefl _)))

theorem unchanged (A v m s i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hne : Γ ⊢[PRAAx] neg (j ≐ s)) :
    Γ ⊢[PRAAx] cell (replaced A v m s) i j ≐ recode (cell A i j) := by
  refine (product_lookup _ _ _ _ _ hi hj).eqTrans (right_delta_dot _ _ _ _ _ hj ?_)
  ipra_enter [hk] with [hj,hne]
  exact (lookup _ _ _ _ _ hk hj).eqTrans (select_zero _ _ _ (eqb_of_ne hne))

#print axioms determinant
#print axioms selected
#print axioms unchanged

end LeanProofs.IPRA.Analysis.GaussianScalarColumnReplacement
