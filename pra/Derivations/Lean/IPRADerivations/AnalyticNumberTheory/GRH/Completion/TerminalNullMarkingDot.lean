import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkingWeights

/-! Reduction of a Gaussian dot product against the signed change
matrix computes the existing combination of lifted coefficients. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (q Z B R N L A i j : PTm n)

theorem lifted_basis_dot (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] tableIntegral B N L A)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] rem (integerLift q (scalarDot (integerTable Z R N) B N i j)) q ≐
      rem (comboCoefficient q (basisWeights q Z i N) B N j) q := by
  refine (lift_sum scalarBody comboBody q N (scalarData (integerTable Z R N) B i j)
    (comboData q (basisWeights q Z i N) B j) hq ?_).andE₂
  unfold liftedTerms
  ipra_enter [hk] with [hq,hb,hi,hj] using [subst_tableIntegral,subst_integerTable,subst_scalarData,
    subst_comboData,subst_basisWeights]
  ipra_scope k sh Δ shifting [q,Z,B,R,N,L,A,i,j]
  have w := basis_weight_reads q' Z' R' N' i' k hq hi hk
  have b := (table_integral_at B' N' L' A' k j' hb hk hj).andE₁
  have cellEq := scalar_body_at (Γ := Δ) (integerTable Z' R' N') B' i' j' k
  refine .andI (integral_congr cellEq.eqSymm (integral_mul _ _ w.andE₁ b)) ?_
  ipra_rw [cellEq,combo_body_at] using [subst_integerLift]
  refine (lift_mul _ _ _ hq w.andE₁ b).eqTrans ?_
  have pos := Common.pos_of_one_le hq
  exact rem_mul_congr pos (w.andE₂.eqTrans (rem_rem' _ pos).eqSymm) (.eqRefl _)

#print axioms lifted_basis_dot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
