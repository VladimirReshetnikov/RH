import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkingMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkedTransfer

/-! Reduce the signed entries of the expansion table modulo an
arbitrary positive integer. The signs are read before normalization. -/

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

def basisWeight (q z : PTm n) := fstT z + monus q one * sndT z
ipra_subst basisWeight

def weightEntry : PTm 2 :=
  basisWeight (fstT (var 1)) (cell (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0))

def basisWeights (q Z i N : PTm n) := sequence weightEntry N (pairT q (pairT Z i))
ipra_subst basisWeights

theorem basis_weight_at (q Z i N k : PTm n) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] entry (basisWeights q Z i N) k ≐ basisWeight q (cell Z i k) := by
  refine (sequence_decode weightEntry hk).eqTrans ?_
  ipra_eval [weightEntry,subst_basisWeight,subst_cell]

theorem lift_recoded (q x y : PTm n) (h : Γ ⊢[PRAAx] recode x ≐ recode y) :
    Γ ⊢[PRAAx] integerLift q x ≐ integerLift q y :=
  congrAdd (congrFst (congrFst (congrFst h)))
    (congrMul (.eqRefl _) (congrSnd (congrFst (congrFst h))))

theorem basis_weight_reads (q Z R N i k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i R) (hk : Γ ⊢[PRAAx] lt k N) :
    let z := cell (integerTable Z R N) i k
    Γ ⊢[PRAAx] integral z ⋏ rem (integerLift q z) q ≐ rem (entry (basisWeights q Z i N) k) q := by
  intro z
  have e : Γ ⊢[PRAAx] recode z ≐ signed (fstT (cell Z i k)) (sndT (cell Z i k)) :=
    (recode_congr (integer_at Z R N i k hi hk)).eqTrans (recode_eq _ (signed_canonical _ _))
  exact .andI (integral_of_reading _ _ _ e) ((lift_reading _ _ _ _ hq e).eqTrans
    (congrAp2 remF (basis_weight_at q Z i N k hk).eqSymm (.eqRefl _)))

#print axioms basis_weight_at
#print axioms lift_recoded
#print axioms basis_weight_reads

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
