import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFockCommute
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeedAxis
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeedIntegral

/-! # The integer scalar of the factorial Gram operator

Read the scalar at the computed seed index. The operator has integer
entries, and commutation with the geometric diagonal proves that this
single entry determines its action on the initial vector. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFillingExtension (fits)
open GaussianIntegerCell (isIntCell)
open GaussianIntegerCells (integerRect integerRect_at integerRect_adjoint integerRect_rightMap)
open GaussianMultinomialWeights (fock_integer)
open GaussianRationalRightMapRank (rightMap)
open SpreadCodedMatrixAlgebra (matScale)
open SpreadMassFibers (covers)
open SpreadMatrixTrace (same)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d E M y : PTm n} {g : PTm 2}

def fockScalar (g : PTm 2) (D E d M y : PTm n) :=
  let L := labelled g D E d M y
  let N := coordinateCount E M
  seedScalar D d (fockOperator L d N (retainedFillingCount D d) (fockHorizon L d N))

ipra_subst fockScalar

theorem fock_integer_matrix (g : PTm 2) (D E d M y H : PTm n) :
    let r := retainedFillingCount D d
    Γ ⊢[PRAAx] integerRect (fockOperator (labelled g D E d M y) d (coordinateCount E M) r H) r r := by
  have b := buffer_integer (Γ := Γ) g D E d M y H
  exact integerRect_rightMap b (integerRect_rightMap (fock_integer _ _ _ _) (integerRect_adjoint b))

theorem fockScalar_integer (g : PTm 2) (E M y : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d) :
    Γ ⊢[PRAAx] isIntCell (fockScalar g D E d M y) :=
  integerRect_at (integerRect_rightMap (fock_integer_matrix g D E d M y _)
    (seed_integer hd fit)) (seedIndex_spec hd fit).andE₁ (le_refl one)

theorem fock_seed (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    let L := labelled g D E d M y
    let N := coordinateCount E M
    let r := retainedFillingCount D d
    let U := fockOperator L d N r (fockHorizon L d N)
    Γ ⊢[PRAAx] same (rightMap U (seed D d) r r one)
      (matScale (fockScalar g D E d M y) (seed D d) r one) r one :=
  scalar_on_seed hd fit c h (fock_commutes hd c h)

#print axioms subst_fockScalar
#print axioms fock_integer_matrix
#print axioms fockScalar_integer
#print axioms fock_seed

end LeanProofs.IPRA.Analysis.GaussianFillingAction
