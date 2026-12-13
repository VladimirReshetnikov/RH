import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerRemainder

/-! Read each reduced Euler coefficient directly in the rational remainder table, with no intermediate polynomial roots. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerReduction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qadd qmul horner hornerF evaluate horner_zero horner_succ
  canonical_congr horner_canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalMetric (qsub qsub_canonical)
open GaussianTranslatedNonconstant (recode)
open GaussianRationalMonicReduction (singleton singleton_length singleton_evaluation)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr subst_length)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalEulerDerivative (eulerCoefficients euler_length euler_coefficient)
open GaussianRationalNaturalScale (natScale natScale_as_product natScale_congr)
open GaussianPolynomialMonicCompanion (rowShape)
open CyclotomicRowsProductDecomposition (remainderQuotient remainder_quotient_length
  remainder_decomposition)
open CyclotomicRowsEulerRows (differentRows eulerRows euler_rows_match different_input)
open CyclotomicRowsConstantBridge (monicList rowList sameEntries entries_at monic_list_length
  monic_list_lead row_list_length row_list_canonical value_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem leading (F f a : PTm n) :
    Γ ⊢[PRAAx] qmul (entry (euler F f) zero) a ≐ natScale f a := by
  have e := (euler_coefficient (monicList F f) f zero (zero_lt_succ _ (Γ := Γ))).eqTrans
    ((natScale_congr (monus_zero f) (monic_list_lead F f)).eqTrans (natScale_as_product _ _))
  refine (qmul_congr e (.eqRefl a)).eqTrans (Prf.eqTrans ?_ (natScale_as_product _ _).eqSymm)
  ipra_gauss_eq

theorem coefficient (F f i : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (len : Γ ⊢[PRAAx] length F ≐ f) (shape : Γ ⊢[PRAAx] rowShape F f zero)
    (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] entry (rowList (differentRows F f) f) i ≐
      qsub (entry (eulerCoefficients (monicList F f) f) (succ i))
        (natScale f (entry (monicList F f) (succ i))) :=
  (entries_at _ _ _ i (different F f hf len shape) hi).eqTrans
    ((tail_at _ _ _ _ hi).eqTrans (qsub_congr (.eqRefl _) (leading F f _)))

#print axioms leading
#print axioms coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerReduction
