import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRadix
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingDiagramGrid
import IPRADerivations.Analysis.Polynomials.Determinants.ErrorBounds.GaussianPolynomialDeterminantNorm
import IPRADerivations.Analysis.Polynomials.Determinants.ErrorBounds.GaussianPolynomialDeterminantStageNorm
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.SingleTerm
import IPRADerivations.Core.InductTactics

/-! # Coefficient mass of products of labelled minors

Each signed permutation contributes a single unit coefficient. Summing
these masses and multiplying the bounds over the columns controls the
entire coefficient buffer independently of the radix and its horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count count_bound)
open GaussianCoefficientL1 (coefficientNorm subst_coefficientNorm normBody norm_body_at qL1_congr)
open GaussianCoefficientNormOrder (coefficientNorm_congr coefficient_numerator_nonnegative)
open GaussianPolynomialDeterminant (summand subst_summand wordCode subst_wordCode)
open GaussianPolynomialDeterminantNorm (summandBounds determinant_count_bound)
open GaussianPolynomialDeterminantStageNorm (sign_norm singleton_norm)
open GaussianPolynomialDeterminantTerms (term_coefficient term_length)
open GaussianRationalL1 (qL1 qL1_guard)
open GaussianRationalLinearProduct (qzero_norm norm_length)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_order natCode_nonnegative
  natCode_congr natCode_multiply qL1_qone)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr reflexive transitive)
open RationalSumSingle (sum_single supportedAt)
open TerminalDiagramRadix (diagramDegree diagramRadix markingDegree subst_markingDegree marked_degree_eq)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingDiagramRows (increasingFillings)
open TerminalFillingPolynomialMinor (termAddress subst_termAddress exponentBound subst_exponentBound
  leibniz_term_coefficient signedTermAtDegree signed_term_at_matching_degree signed_term_at_other_degree
  term_address_bound polynomialMinor horizon minor_length horizon_covers)
open TerminalFillingPolynomialProduct (fillingPolynomial subst_fillingPolynomial filling_polynomial_length)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalFillingTraceLabelCounts (forwardHeightBody)
open private polynomialTable from
  IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingPolynomialMinor
open private fold_zero fold_succ from
  IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingPolynomialProduct

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d i : PTm n}

private theorem read_word (E b m L t i : PTm n) (h : Γ ⊢[PRAAx] exponentBound E b m L)
    (hi : Γ ⊢[PRAAx] le i (m*L)) :
    Γ ⊢[PRAAx] inst2 normBody i (summand (polynomialTable E b m L) m L t) ≐
      qL1 (signedTermAtDegree E b m t (monus (m*L) i)) := by
  have read := (term_coefficient (polynomialTable E b m L) m L (wordCode m t) i hi).eqTrans
    (leibniz_term_coefficient E b m L t i h hi)
  change Γ ⊢[PRAAx] RationalFiniteSum.term normBody i _ ≐ _
  rw [norm_body_at]
  exact qL1_congr read

private theorem word_zero (E b m L t i : PTm n) (h : Γ ⊢[PRAAx] exponentBound E b m L)
    (hi : Γ ⊢[PRAAx] lt i (succ (m*L)))
    (ne : Γ ⊢[PRAAx] neg (i ≐ monus (m*L) (termAddress E b m (wordCode m t) m))) :
    Γ ⊢[PRAAx] inst2 normBody i (summand (polynomialTable E b m L) m L t) ≐
      RationalGaussianEmbedding.scalarZero := by
  have hs := Order.le_of_lt_succ hi
  have miss : Γ ⊢[PRAAx] neg (termAddress E b m (wordCode m t) m ≐ monus (m*L) i) :=
    .impI (ne.wk.impE ((Common.monus_monus_of_le hs.wk).eqSymm.eqTrans
      (congrMonus (.eqRefl _) Prf.hyp0.eqSymm)))
  exact (read_word E b m L t i h hs).eqTrans
    ((qL1_congr (signed_term_at_other_degree E b m t _ miss)).eqTrans qzero_norm)

private theorem word_norm (E b m L t : PTm n) (h : Γ ⊢[PRAAx] exponentBound E b m L) :
    Γ ⊢[PRAAx] coefficientNorm (summand (polynomialTable E b m L) m L t) ≐ natCode one := by
  let P := summand (polynomialTable E b m L) m L t
  let e := termAddress E b m (wordCode m t) m
  let k := monus (m*L) e
  have key : Γ ⊢[PRAAx] e ≐ monus (m*L) k :=
    (Common.monus_monus_of_le (term_address_bound E b m L (wordCode m t) m h (le_refl m))).eqSymm
  have support : Γ ⊢[PRAAx] supportedAt normBody (succ (m*L)) k P := by
    unfold supportedAt
    ipra_enter [hi,ne] with [h] using [k,e,P,subst_exponentBound,subst_summand,
      TerminalFillingPolynomialMinor.subst_polynomialTable,subst_termAddress,subst_wordCode,
      RationalGaussianEmbedding.subst_scalarZero,subst_inst2]
    exact word_zero _ _ _ _ _ _ h hi ne
  have good : Γ ⊢[PRAAx] RationalNormalForm.wellFormed (RationalFiniteSum.term normBody k P) := by
    rw [norm_body_at]
    exact qL1_guard _
  have hk := Common.monus_le_self (Γ := Γ) (m*L) e
  have at_k := (read_word E b m L t k h hk).eqTrans
    ((qL1_congr (signed_term_at_matching_degree E b m t _ key)).eqTrans (sign_norm _ _))
  exact (norm_length P _ (term_length (polynomialTable E b m L) m L (wordCode m t))).eqTrans
    ((sum_single normBody _ k P (Order.lt_succ_of_le hk) support good).eqTrans at_k)

theorem minor_norm (E b m L : PTm n) (h : Γ ⊢[PRAAx] exponentBound E b m L) :
    Γ ⊢[PRAAx] rationalLE (coefficientNorm (polynomialMinor E b m L)) (natCode (count m)) := by
  have words : Γ ⊢[PRAAx] summandBounds (polynomialTable E b m L) m L (natCode one) := by
    unfold summandBounds
    ipra_enter [_hr] with [h] using [subst_exponentBound,TerminalFillingPolynomialMinor.subst_polynomialTable,
      subst_natCode]
    exact rationalLE_congr (word_norm _ _ _ _ _ h).eqSymm (.eqRefl _) (reflexive _)
  exact rationalLE_congr (.eqRefl _) ((natCode_multiply (count m) one).eqTrans (natCode_congr (by ipra_ring)))
    (determinant_count_bound _ _ _ _ words)

private theorem norm_step (F b j t : PTm n) (hm : Γ ⊢[PRAAx] le (sndT (entry F j)) t)
    (ih : Γ ⊢[PRAAx] rationalLE (coefficientNorm (fillingPolynomial F b j))
      (natCode (pw t (markingDegree F j)))) :
    Γ ⊢[PRAAx] rationalLE (coefficientNorm (fillingPolynomial F b (succ j)))
      (natCode (pw t (markingDegree F (succ j)))) := by
  let m := sndT (entry F j)
  let E := fstT (entry F j)
  let L := horizon E b m
  have degree : Γ ⊢[PRAAx] markingDegree F (succ j) ≐ markingDegree F j + m := by
    simpa [markingDegree,m,forwardHeightBody,inst2] using sum_succ' (Γ := Γ) forwardHeightBody j F
  have a := transitive (minor_norm E b m L (horizon_covers E b m))
    (natCode_order _ _ (le_trans (count_bound m) (pw_le_pw m hm)))
  have factors := RationalAlgebra.multiply_monotone₂ _ _ _ _
    (coefficient_numerator_nonnegative _) (natCode_nonnegative _) ih a
  have product := GaussianRationalConvolutionNorm.product_norm _ _ _ _
    (filling_polynomial_length (Γ := Γ) F b j) (minor_length E b m L)
  exact rationalLE_congr (coefficientNorm_congr (fold_succ F b j)).eqSymm
    ((natCode_multiply _ _).eqTrans
      (natCode_congr ((congrPw (.eqRefl t) degree).eqTrans (pw_add _ _ _)).eqSymm))
    (transitive product factors)

theorem filling_norm_of_degree (F b d t : PTm n) (ht : Γ ⊢[PRAAx] le (markingDegree F d) t) :
    Γ ⊢[PRAAx] rationalLE (coefficientNorm (fillingPolynomial F b d))
      (natCode (pw t (markingDegree F d))) := by
  ipra_induct_upto d using [subst_rationalLE,subst_coefficientNorm,subst_fillingPolynomial,
    subst_natCode,pw,subst_ap2,subst_markingDegree]
  · exact rationalLE_congr
      ((coefficientNorm_congr (fold_zero F b)).eqTrans ((singleton_norm _).eqTrans qL1_qone)).eqSymm
      (natCode_congr ((congrPw (.eqRefl t) (sum_zero forwardHeightBody F)).eqTrans
        (pw_zero t))).eqSymm (reflexive _)
  · ipra_step [ih,hj] with [ht] using [subst_rationalLE,subst_coefficientNorm,subst_fillingPolynomial,
      subst_natCode,pw,subst_ap2,subst_markingDegree]
    refine norm_step _ _ _ _ (le_trans ?_ ht) ih
    simpa [markingDegree,forwardHeightBody,inst2,Syn.shift] using
      term_le_sum (x := Syn.shift F) forwardHeightBody hj

theorem filling_norm (F b d : PTm n) :
    let t := markingDegree F d
    Γ ⊢[PRAAx] rationalLE (coefficientNorm (fillingPolynomial F b d)) (natCode (pw t t)) :=
  filling_norm_of_degree F b d _ (le_refl _)

theorem flag_row_norm (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    let t := diagramDegree D d
    Γ ⊢[PRAAx] rationalLE (coefficientNorm (fillingPolynomial
      (entry (increasingPolynomials D d) i) (diagramRadix D d) d)) (natCode (pw t t)) := by
  have e := marked_degree_eq D (increasingFillings D d) d _ i hi
  exact rationalLE_congr (.eqRefl _) (natCode_congr (congrPw e e))
    (filling_norm (entry (increasingPolynomials D d) i) (diagramRadix D d) d)

#print axioms read_word
#print axioms word_zero
#print axioms word_norm
#print axioms minor_norm
#print axioms norm_step
#print axioms filling_norm_of_degree
#print axioms filling_norm
#print axioms flag_row_norm

end LeanProofs.IPRA.Analysis.GaussianFillingAction
