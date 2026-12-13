import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueSource

/-! Read the signed change of basis for the same family as the
nonvanishing argument. Valid source data supply the expansion identity. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Family

variable (a : Family n)

def retained := retainedFillingCount a.diagram a.count
def allCoefficients := increasingTable a.diagram a.marking a.count a.size
def basisChange := markedExpansion a.diagram a.marking a.count a.size a.pivots
def basisScalars := integerTable a.basisChange a.retained a.size

theorem changes_basis (h : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] expansionIdentity a.diagram a.marking a.count a.size a.pivots :=
  expansion_identity_of_rows _ _ _ _ _ (a.table_identity h)
    (source_expansion_rows _ _ _ _ _ _ h)

theorem change_cell (i j : PTm n) (h : Γ ⊢[PRAAx] a.valid)
    (hi : Γ ⊢[PRAAx] lt i a.retained) (hj : Γ ⊢[PRAAx] lt j a.extent) :
    Γ ⊢[PRAAx] recode (cell (rightMap a.basisScalars a.coefficients a.retained a.size a.extent) i j) ≐
      recode (cell a.allCoefficients i j) := by
  have integral := coefficient_table_bounded (Γ := Γ) (increasingPolynomials a.diagram a.count)
    a.radix a.count a.retained a.horizon
  have data := expansion_product_at a.allCoefficients
    (markedInverse a.diagram a.marking a.count a.size a.pivots) a.coefficients
    a.retained a.extent a.size a.extent a.allCoefficients i j integral hi hj
  exact (recode_congr data).eqTrans (agreement_at _ _ _ _ i j (a.changes_basis h) hi hj)

end Family

#print axioms Family.changes_basis
#print axioms Family.change_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
