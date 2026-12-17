import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisRationalColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaussianIntegerSection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSplitClearing

/-! The entire marked coefficient list generates the integer lattice.
Read the integral section from the search witness before selecting a
square basis. This gives exact local tests for the rectangular list. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIntegralBlocks (integerRect integral_of_integer)
open RationalLocalClearing (clearCost cost_split_right integral_split_right)
open RationalMatrixAlgebra
open SourceCoefficientReductionSearch (searchResult)
open TerminalFillingSearchProgram (diagramSearchWithComputedBounds subst_diagramSearchWithComputedBounds)
open TerminalFillingSourceMarkingSearch (diagramMarkingSearch)
open TerminalIntegralCoefficientCertificate (certificate_reflect)
open TerminalReferenceGram (count subst_count literal subst_literal literal_integer)

variable {n : ℕ} {Γ : List (Fm PTm n)} {ℓ : PTm n} (D d : PTm n)

def integralSection :=
  let P := fstT (diagramMarkingSearch D d)
  literal (fstT (diagramSearchWithComputedBounds D P d (count D d))) (width D d) (count D d)

ipra_subst integralSection [diagramMarkingSearch,subst_count,subst_width,
  subst_diagramSearchWithComputedBounds,subst_literal]

theorem section_integer :
    Γ ⊢[PRAAx] integerRect (integralSection D d) (width D d) (count D d) :=
  literal_integer _ _ _

theorem section_identity (hs : Γ ⊢[PRAAx] searchResult D d) :
    let k := count D d
    Γ ⊢[PRAAx] matEq (matMul (generators D d) (integralSection D d) k (width D d) k)
      (identityMat k) k k := by
  have h := ((certificate_reflect _ _ _ _ _ _ _).iffMp hs.andE₂.andE₂).andE₁
  exact RationalIntegerTable.section_of_identity (integral_cells D d) h

theorem generators_cost (A m : PTm n) (hs : Γ ⊢[PRAAx] searchResult D d)
    (hp : Γ ⊢[PRAAx] prime ℓ) :
    let k := count D d
    let s := width D d
    Γ ⊢[PRAAx] clearCost ℓ (matMul A (generators D d) m k s) m s ≐ clearCost ℓ A m k :=
  cost_split_right A m hp (integral_of_integer hp (generators_integer D d))
    (integral_of_integer hp (section_integer D d)) (section_identity D d hs)

theorem generators_test (A m : PTm n) (hs : Γ ⊢[PRAAx] searchResult D d)
    (hp : Γ ⊢[PRAAx] prime ℓ) (wf : Γ ⊢[PRAAx] wellFormedRect A m (count D d)) :
    let k := count D d
    let s := width D d
    Γ ⊢[PRAAx] Fm.iff (integralRect ℓ (matMul A (generators D d) m k s) m s)
      (integralRect ℓ A m k) :=
  integral_split_right hp (integral_of_integer hp (generators_integer D d))
    (integral_of_integer hp (section_integer D d)) (section_identity D d hs) wf

#print axioms section_identity
#print axioms generators_cost
#print axioms generators_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
