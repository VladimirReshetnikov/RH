import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftNormalize
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeMonomial

/-! The padded single monomial has exactly one unit coefficient.
Use its known support for the zero coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticDivision (qone qzero_canonical qone_canonical)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_inside)
open MinorSubst (linearMonomial linear_monomial_length linear_monomial_value linear_monomial_exponent)
open GaussianRationalMonicReduction (singleton_length singleton_lookup)
open GaussianRationalPolynomialBuffers (pad_length pad_lookup pad_coefficient_after)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem leading (U j : PTm n) (hj : Γ ⊢[PRAAx] le j U) :
    Γ ⊢[PRAAx] entry (linearMonomial qone j U) (monus U j) ≐ qone := by
  have len := (pad_length _ _).eqSymm.eqTrans (linear_monomial_length qone j U hj)
  refine (pad_lookup _ _ _ (lt_congr (.eqRefl _) len.eqSymm
    (Order.lt_succ_of_le (Common.monus_le_self _ _)))).eqTrans ?_
  refine (pad_coefficient_after _ _ _ (le_refl _)).eqTrans ((entry_congr (.eqRefl _) (monus_self _)).eqTrans ?_)
  exact (GaussianRationalRightPadding.inside _ _ _ (lt_congr (.eqRefl _) (singleton_length _).eqSymm
    (le_refl _))).eqTrans (singleton_lookup _)

theorem coefficient (U j k : PTm n) (hj : Γ ⊢[PRAAx] le j U) (hk : Γ ⊢[PRAAx] le k U) :
    Γ ⊢[PRAAx] recode (entry (linearMonomial qone j U) (monus U k)) ≐ visibleNat (eqb k j) := by
  ipra_cases (eq_or_ne k j) as [same,diff] with [hj,hk]
  · have hit := (entry_congr (.eqRefl _) (congrMonus (.eqRefl U) same)).eqTrans (leading _ _ hj)
    exact (recode_congr hit).eqTrans ((recode_eq _ qone_canonical).eqTrans
      ((visible_congr (eqb_of_eq same)).eqTrans RationalGaussianEmbedding.embed_one).eqSymm)
  have off : neg (k ≐ j) :: Γ ⊢[PRAAx] entry (linearMonomial qone j U) (monus U k) ≐ qzero := by
    ipra_cases (eq_or_ne (exponentCoefficient (linearMonomial qone j U) U k) qzero) as [z,nz]
      with [diff,hj,hk]
    · exact (exponent_inside _ _ _ hk).eqSymm.eqTrans z
    · exact .botE _ (diff.impE (linear_monomial_exponent qone j U k hj nz))
  exact (recode_congr off).eqTrans ((recode_eq _ qzero_canonical).eqTrans
    ((visible_congr (eqb_of_ne diff)).eqTrans RationalGaussianEmbedding.embed_zero).eqSymm)

#print axioms leading
#print axioms coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
