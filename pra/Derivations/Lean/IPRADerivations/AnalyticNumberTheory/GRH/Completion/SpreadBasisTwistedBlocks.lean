import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTwistedInputs

/-! # One basis for all classes of a fixed cell

The three matrices are block diagonal. The basis and metric are
independent of the prime. Passing from the original rectangular
tests to the square row bases is the only prime-dependent operation
in the assembly. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalFullRankSolver (tested subst_tested blockBases subst_blockBases tested_blocks)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open TerminalReferenceGram (count subst_count)
open TerminalSourceFamilyTable (columns subst_columns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sumWidth (S q c r : PTm n) := r * count (cellDiagram S q c) (columns S)

def sumMetric (S q c r : PTm n) :=
  let D := cellDiagram S q c
  let d := columns S
  blockBases (metricList D d r) (count D d) r

def sumBasis (S q c A X m N r : PTm n) :=
  blockBases (basisList S q c A X m N r) (count (cellDiagram S q c) (columns S)) r

def sumTest (p S q c C T m N r : PTm n) :=
  let D := cellDiagram S q c
  let d := columns S
  blockBases (testList p D d C T m N r) (count D d) r

ipra_subst sumWidth [subst_count,subst_cellDiagram,subst_columns]
ipra_subst sumMetric [subst_blockBases,subst_metricList,subst_count,subst_cellDiagram,subst_columns]
ipra_subst sumBasis [subst_blockBases,subst_basisList,subst_count,subst_cellDiagram,subst_columns]
ipra_subst sumTest [subst_blockBases,subst_testList,subst_count,subst_cellDiagram,subst_columns]

theorem tested_classes {p S q c A X C T m N J U W B r s : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] s ≐ sumWidth S q c r)
    (room : Γ ⊢[PRAAx] degreeRoom S q c m N J U W B)
    (h : Γ ⊢[PRAAx] listInputs p S q c A X C T m N J r) :
    Γ ⊢[PRAAx] tested p (sumMetric S q c r) (sumBasis S q c A X m N r)
      (sumTest p S q c C T m N r) s (natCode B) := by
  ipra_rw [hs] using [subst_tested]
  exact tested_blocks hp (tested_list hp room h)

#print axioms tested_classes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
