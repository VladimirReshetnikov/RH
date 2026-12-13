import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteSpan

/-! Contracting the retained index commutes with interpolation and with changing the source basis. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianTranslatedNonconstant (recode_congr)
open TerminalWeylCoefficientSplit (coefficientAgreement subst_coefficientAgreement equalRow agreement_at dot_agreement)
open private right_dot_agreement common_bound_left reconstructed_table from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingGridReverse

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem postcompose (Y X Z V W L R K T : PTm n)
    (hy : Γ ⊢[PRAAx] coefficientAgreement Y (rightMap X Z L R K) L K)
    (hw : Γ ⊢[PRAAx] coefficientAgreement W (rightMap Z V R K T) R T) :
    Γ ⊢[PRAAx] coefficientAgreement (rightMap Y V L K T) (rightMap X W L R T) L T := by
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] with [hy,hw] using [subst_coefficientAgreement,subst_rightMap]
  refine recode_congr ((right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ?_)
  refine (dot_agreement _ _ _ _ _ _ _ hy hi).eqTrans ?_
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm.eqTrans ?_
  refine (right_map_assoc_at _ _ _ _ _ _ _ _ _ hi hj).eqTrans ?_
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ?_
  exact (right_dot_agreement _ _ _ _ _ _ _ hw hj).eqSymm.eqTrans
    (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm

theorem change_basis (Y X Z U B L R K T : PTm n)
    (hy : Γ ⊢[PRAAx] coefficientAgreement Y (rightMap X Z L R K) L K)
    (hz : Γ ⊢[PRAAx] coefficientAgreement Z (rightMap U B R T K) R K) :
    Γ ⊢[PRAAx] coefficientAgreement Y (rightMap (rightMap X U L R T) B L T K) L K := by
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] with [hy,hz] using [subst_coefficientAgreement,subst_rightMap]
  refine (agreement_at _ _ _ _ _ _ hy hi hj).eqTrans (recode_congr ?_)
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ?_
  refine (right_dot_agreement _ _ _ _ _ _ _ hz hj).eqTrans ?_
  exact (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm.eqTrans
    (right_map_assoc_at _ _ _ _ _ _ _ _ _ hi hj).eqSymm

#print axioms postcompose
#print axioms change_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
