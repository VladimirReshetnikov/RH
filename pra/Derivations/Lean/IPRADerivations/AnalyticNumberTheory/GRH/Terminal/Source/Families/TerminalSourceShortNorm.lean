import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianStackedNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalIntegralCertificateSearch

/-!
# The class-summed source norm on filling value rows

The source target metric `New.LevelPlaces.LevelForm.valueMetric` is the identity on
class representatives tensored with the Weyl Gram matrix.
`New.weylGramOver_eq_transpose_mul` factors that Weyl matrix as the transpose
times the original integral filling matrix. Here the rows of `X` in each
class block represent Weyl coordinates, and its columns represent the
chosen short vectors. Their class-summed squared norms agree exactly with
the Gram diagonal of the stacked filling value rows with unit weights.

The norm bounds in `MainInequality.lean` use one common exponential.
The transfer below uses that same upper bound on the finite metric data.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortNorm

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open TerminalRowGramDiagonal (diagonalValue)
open TerminalIntegralCertificateSearch (boundedCertificate diagramSearch diagram_coordinate_of_exists)
open TerminalIntegralCoefficientCertificate (integerScalar)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingPolynomialRows (commonHorizon coefficientTable)
open TerminalWeylCoefficientSplit (fillingCoordinates)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "unitWeight" => (one : PTm 2)

/-- The integral filling matrix from the diagram's increasing fillings and selected basis. -/
def diagramFillingMatrix (D P radix degree N : PTm n) : PTm n :=
  let b := retainedFillingCount D degree
  let rows := increasingPolynomials D degree
  let basis := diagramPolynomials D P degree N
  let H := commonHorizon rows basis radix degree b N
  fillingCoordinates (coefficientTable rows radix degree b H) (coefficientTable basis radix degree N H)
    b N (succ H)

/-- The matrix used in the norm is the original coefficient readout, whose cells
are the integers in the accepted expansion witness. -/
theorem diagram_filling_matrix_at (D P radix degree N a B i j : PTm n)
    (cert : Γ ⊢[PRAAx] boundedCertificate D P radix degree N a B)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D degree)) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (diagramFillingMatrix D P radix degree N) i j ≐
      integerScalar (cell (sndT (diagramSearch D P radix degree N a B)) i j) :=
  diagram_coordinate_of_exists D P radix degree N a B i j cert hi hj

/-- Present the literal diagram's class-summed source norm with the same rational code
as the Gram diagonal of its original stacked filling value rows. -/
theorem diagram_short_norm_at (D P radix degree X c N k j : PTm n)
    (hb : Γ ⊢[PRAAx] le one (retainedFillingCount D degree)) (hj : Γ ⊢[PRAAx] lt j k) :
    let F := diagramFillingMatrix D P radix degree N
    let b := retainedFillingCount D degree
    Γ ⊢[PRAAx] sourceShortNorm F X c b N k j ≐ diagonalValue unitWeight (stackedRows F X c b N k) (b*c) zero j :=
  source_short_norm_at _ _ _ _ _ _ _ hb hj

#print axioms diagram_filling_matrix_at
#print axioms diagram_short_norm_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortNorm
