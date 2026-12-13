import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkingDot

/-! Every coefficient of a retained filling is recovered by the
same integral combination of the marked coefficient rows, modulo q. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open TerminalFillingProductAction (retainedFillingCount)
open SourceCoefficientReductionCertificate (increasingTable markedExpansion expansionIdentity coefficient_table_bounded)
open SourceCoefficientReductionExpansionRows (expansion_identity_of_rows)
open SourceCoefficientReductionUniqueSource (source_expansion_rows)
open TerminalIntegralCoefficientCertificate (integerTable integer_at integerScalar)
open SourceCoefficientReductionExpansionTable (expansion_product_at)
open SourceCoefficientReductionInverseCap (markedInverse)
open TerminalFillingDiagramGrid (increasingPolynomials)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap)
open GaussianTranslatedNonconstant (recode recode_congr)
open TerminalWeylCoefficientSplit (agreement_at)
open SourceCoefficientReductionIntegerReading (integral integral_of_reading integral_mul integral_congr)
open SourceCoefficientReductionSignedScalar (signed signed_canonical)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (right_map_cell)
open TerminalIntegralCoefficientCertificate (subst_integerTable)
open SourceCoefficientReductionExpansionTable (tableIntegral subst_tableIntegral table_integral_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode)
open GaussianRationalHorner (qmul)
open TerminalFillingDiagramRows (diagramPolynomials)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : Family n)

theorem retained_combination (q i j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (valid : Γ ⊢[PRAAx] a.valid) (hi : Γ ⊢[PRAAx] lt i a.retained)
    (hj : Γ ⊢[PRAAx] lt j a.extent) :
    Γ ⊢[PRAAx] rem (integerLift q (cell a.allCoefficients i j)) q ≐
      rem (comboCoefficient q (basisWeights q a.basisChange i a.size) a.coefficients a.size j) q := by
  have hb := coefficient_table_bounded (Γ := Γ)
    (diagramPolynomials a.diagram a.marking a.count a.size) a.radix a.count a.size a.horizon
  have h := (recode_congr (right_map_cell a.basisScalars a.coefficients a.retained a.size a.extent
    i j hi hj)).eqSymm.eqTrans (a.change_cell i j valid hi hj)
  exact (congrAp2 remF (lift_recoded q _ _ h.eqSymm) (.eqRefl q)).eqTrans
    (lifted_basis_dot q a.basisChange a.coefficients _ _ _ _ _ _ hq hb hi hj)

#print axioms retained_combination

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
