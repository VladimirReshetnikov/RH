import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarTriangularDeterminant
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankNullityCriterion
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics

/-! A deficient pivot count forces the scalar determinant to vanish.
Replace column s of the identity by the computed annihilator. Its
s-th entry is one, so this replacement preserves the determinant.
Indeed, every nonidentity permutation has a digit above and a digit
below its index. At least one of these misses the changed column.
Right multiplication now leaves an entire column of zeros. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.GaussianScalarDeterminantDeficiency

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (count digit digit_bound permutationBit retained_bound retained_valid checker_reflection)
open GaussianPolynomialDeterminant (wordCode)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup delta)
open GaussianRationalHorner (qzero)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMatrixFiniteSums
  (matrixProduct product_lookup scalarBody scalarData scalar_body_at sum_zero_of_terms)
open GaussianRationalRankNullityCriterion (rank rank_bound)
open GaussianRationalRowElimination (shape nullRows null_at dot_body_at dotData dotBody)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_canonical qmul_congr qmul_zero_right)
open GaussianScalarDeterminant
  (scalarDet scalar_leibniz signedTerm signed_body_at signedBody rawProduct scalar_det_canonical)
open GaussianScalarIdentityDeterminant
  (identityWord identityTable identity_det selected_term_one different_word_product_zero)
open GaussianScalarTriangularDeterminant
  (excess_found deficit_found excessIndex deficitIndex zero_factor_product
   diagonalOnes diagonal_unit_product selected_term)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq)
open RationalArithmetic (select select_one select_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 3 :=
  select (eqb (var 1) (sndT (var 2))) (delta (var 0) (var 1)) (entry (fstT (var 2)) (var 0))

def changeColumn (v m s : PTm n) := table body m m (pairT v s)

ipra_subst changeColumn

theorem lookup (v m s i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (changeColumn v m s) i j ≐ select (eqb j s) (delta i j) (entry v i) := by
  refine (table_lookup body m m (pairT v s) i j hi hj).eqTrans ?_
  ipra_eval [body]

theorem diagonal (v m s : PTm n) (hv : Γ ⊢[PRAAx] entry v s ≐ qone) :
    Γ ⊢[PRAAx] diagonalOnes (changeColumn v m s) m := by
  unfold diagonalOnes
  ipra_enter [hi] with [hv]
  ipra_scope i sh Δ shifting [v,m,s]
  refine Prf.eqTrans (recode_congr ((lookup v' m' s' i i hi hi).eqTrans ?_)) (recode_eq _ qone_canonical)
  ipra_cases (eq_or_ne i s') as [eq,ne] with [hv]
  · exact (select_one _ _ _ (eqb_of_eq eq)).eqTrans
      ((Foundations.SequenceComposition.entry_congr (.eqRefl _) eq).eqTrans hv)
  · exact (select_zero _ _ _ (eqb_of_ne ne)).eqTrans (delta_equal _ _ (.eqRefl _))

private theorem miss (v m s w j : PTm n) (hj : Γ ⊢[PRAAx] lt j m)
    (hne : Γ ⊢[PRAAx] neg (j ≐ s)) (off : Γ ⊢[PRAAx] neg (digit m w j ≐ j)) :
    Γ ⊢[PRAAx] rawProduct (changeColumn v m s) m w ≐ qzero := by
  have e := (lookup v m s _ j (digit_bound m w j hj) hj).eqTrans
    ((select_zero _ _ _ (eqb_of_ne hne)).eqTrans (delta_unequal _ _ off))
  exact zero_factor_product _ _ _ _ hj ((recode_congr e).eqTrans (recode_eq _ qzero_canonical))

private theorem other (v m s w : PTm n)
    (hw : Γ ⊢[PRAAx] lt w (Foundations.RuntimePermutationWords.horizon m))
    (hp : Γ ⊢[PRAAx] permutationBit m w ≐ one) (hn : Γ ⊢[PRAAx] neg (w ≐ identityWord m)) :
    Γ ⊢[PRAAx] rawProduct (changeColumn v m s) m w ≐ qzero := by
  have a := excess_found m w hw hp hn
  have b := deficit_found m w hw hp hn
  ipra_cases (eq_or_ne (excessIndex m w) s) as [eq,ne] with [a,b]
  · refine miss v m s w _ b.andE₁ ?_ (Common.ne_of_lt b.andE₂)
    refine .impI ?_
    ipra_branch h with [a,b,eq]
    have ha := a.andE₂
    ipra_rw [eq.eqTrans h.eqSymm] at ha
    exact le_lt_absurd _ (le_of_lt b.andE₂) ha
  · exact miss v m s w _ a.andE₁ ne (.impI ((Common.ne_of_lt a.andE₂.wk).impE Prf.hyp0.eqSymm))

theorem term (v m s r : PTm n) (hv : Γ ⊢[PRAAx] entry v s ≐ qone)
    (hr : Γ ⊢[PRAAx] lt r (count m)) :
    Γ ⊢[PRAAx] signedTerm (changeColumn v m s) m r ≐ signedTerm (identityTable m) m r := by
  have hw := retained_bound m r hr
  have hp := (checker_reflection m (wordCode m r)).iffMpr (retained_valid m r hr)
  ipra_cases (eq_or_ne (wordCode m r) (identityWord m)) as [eq,ne] with [hv,hw,hp]
  · exact (selected_term _ _ _ eq).eqTrans
      ((diagonal_unit_product _ _ (diagonal v m s hv)).eqTrans (selected_term_one _ _ eq).eqSymm)
  · exact qmul_congr (.eqRefl _) ((other v m s _ hw hp ne).eqTrans
      (different_word_product_zero _ _ hw ne).eqSymm)

theorem determinant (v m s : PTm n) (hv : Γ ⊢[PRAAx] entry v s ≐ qone) :
    Γ ⊢[PRAAx] scalarDet (changeColumn v m s) m ≐ qone := by
  refine (scalar_leibniz _ _).eqTrans (Prf.eqTrans ?_ ((scalar_leibniz _ _).eqSymm.eqTrans (identity_det m)))
  refine GaussianRationalFiniteSum.sum_congr_bounded signedBody signedBody (count m)
    (pairT (changeColumn v m s) m) (pairT (identityTable m) m) ?_
  ipra_enter [hr] with [hv]
  ipra_scope r sh Δ shifting [v,m,s]
  exact (signed_body_at _ _ _).eqTrans
    ((term v' m' s' r hv hr).eqTrans (signed_body_at _ _ _).eqSymm)

theorem null_column (A v m s i : PTm n) (hs : Γ ⊢[PRAAx] lt s m) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] nullRows A m m v) :
    Γ ⊢[PRAAx] cell (matrixProduct A (changeColumn v m s) m) i s ≐ qzero := by
  refine (product_lookup _ _ _ _ _ hi hs).eqTrans (Prf.eqTrans ?_ (null_at _ _ _ _ _ h hi))
  refine GaussianRationalFiniteSum.sum_congr_bounded scalarBody dotBody m
    (scalarData A (changeColumn v m s) i s) (dotData A v i) ?_
  ipra_enter [hj] with [hs]
  ipra_scope j sh Δ shifting [v,m,s]
  refine (scalar_body_at _ _ _ _ _).eqTrans (Prf.eqTrans (qmul_congr (.eqRefl _) ?_)
    (dot_body_at _ _ _ _).eqSymm)
  exact (lookup v' m' s' j s' hj hs).eqTrans (select_one _ _ _ (eqb_of_eq (.eqRefl _)))

theorem zero_of_null (A v m s : PTm n) (hs : Γ ⊢[PRAAx] lt s m)
    (hv : Γ ⊢[PRAAx] entry v s ≐ qone) (h : Γ ⊢[PRAAx] nullRows A m m v) :
    Γ ⊢[PRAAx] scalarDet A m ≐ qzero := by
  have e := (GaussianScalarDeterminantMultiplication.scalar_det_multiply A (changeColumn v m s) m).eqTrans
    ((qmul_congr (.eqRefl _) (determinant v m s hv)).eqTrans
      (GaussianReciprocalHorner.qmul_one_right _ (scalar_det_canonical _ _)))
  refine e.eqSymm.eqTrans ((scalar_leibniz _ _).eqTrans
    (sum_zero_of_terms signedBody (count m) (pairT (matrixProduct A (changeColumn v m s) m) m) ?_))
  ipra_enter [_hr] with [hs,h]
  ipra_scope r sh Δ shifting [A,v,m,s]
  have z := null_column A' v' m' s' _ hs (digit_bound m' (wordCode m' r) s' hs) h
  exact (signed_body_at _ _ _).eqTrans ((qmul_congr (.eqRefl _)
    (zero_factor_product _ _ _ _ hs ((recode_congr z).eqTrans (recode_eq _ qzero_canonical)))).eqTrans
      (qmul_zero_right _))

theorem scalar_det_zero_of_deficit (A m : PTm n) (ha : Γ ⊢[PRAAx] shape A m m)
    (hd : Γ ⊢[PRAAx] lt (rank A m m) m) : Γ ⊢[PRAAx] scalarDet A m ≐ qzero := by
  have h : Γ ⊢[PRAAx] GaussianRationalAnnihilatorVector.input A m m := .andI ha hd
  exact zero_of_null A (GaussianRationalAnnihilatorVector.vector A m m) m
    (GaussianRationalAnnihilatorVector.freeColumn A m m)
    (GaussianRationalAnnihilatorVector.free_correct _ _ _ h).andE₁
    (GaussianRationalAnnihilatorVector.selected_one _ _ _ h)
    (GaussianRationalAnnihilatorVector.original_null_rows _ _ _ h)

theorem full_rank_of_nonzero (A m : PTm n) (ha : Γ ⊢[PRAAx] shape A m m)
    (h : Γ ⊢[PRAAx] neg (scalarDet A m ≐ qzero)) : Γ ⊢[PRAAx] rank A m m ≐ m := by
  ipra_cases (lt_or_eq_of_le (rank_bound A m m)) as [hd,eq] with [h,ha]
  · exact .botE _ (h.impE (scalar_det_zero_of_deficit A m ha hd))
  · exact eq

#print axioms determinant
#print axioms scalar_det_zero_of_deficit
#print axioms full_rank_of_nonzero

end LeanProofs.IPRA.Analysis.GaussianScalarDeterminantDeficiency
