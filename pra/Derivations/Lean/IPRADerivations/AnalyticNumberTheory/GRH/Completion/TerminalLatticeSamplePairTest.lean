import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairProgram

/-! A conjugate address for each scalar suffices for the entire
translate test. Neither the translate bound nor the number of
coordinates contributes an extra factor to the projection error. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalFiberVandermonde (table_lookup)
open SpreadColumnBasis (ambient ambient_at)
open SpreadGreedySequence (history subst_history)
open SpreadTranslateTuple (labels subst_labels)
open SpreadTranslateStack (stack width subst_stack subst_width)
open SpreadTranslatedTable (translate subst_translate)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalCrossStack (subst_adjust)
open TerminalGeneratorCoordinate (rate subst_rate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem translates_of_pool (P : PTm 3) (θ δ : PTm 1) (W D m i N G X y a c d E B R : PTm n)
    (reader : Γ ⊢[PRAAx] inst1 θ y ≐ sampleKey W m i N G X) (table : Γ ⊢[PRAAx] inst1 δ y ≐ D)
    (p : Γ ⊢[PRAAx] pairedPool W D m i E B R) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] translateFits (packetProgram P θ) (packetProgram (mirrorProgram P θ δ) θ)
      a (N*c) d y (rate E B G X) R := by
  unfold translateFits fits fitRow
  ipra_enter [_hg,ht,hj] with [reader,table,p,hR] using [subst_adjust,subst_translate,subst_rate,
    subst_cell,subst_sampleKey,subst_pairedPool,subst_inst1]
  have b := program_distance P θ δ _ _ _ _ _ _ _ _ (var 1) (var 0) (var 2) _ _ _ _ reader table p hR ht
  exact distance_congr (point_congr (table_lookup _ _ _ _ _ _ ht hj).eqSymm)
    (table_lookup _ _ _ _ _ _ ht hj).eqSymm (.eqRefl _) (.eqRefl _) b

#print axioms translates_of_pool

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
