import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagProjection
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeedNonzero

/-! # The initial filling and the flag projection

The identity input realizes the initial filling whenever its column
selectors are initial. Pairing with any valid filling of the identity
input reads the corresponding product of minors. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMassFibers (covers)
open SpreadMatrixTrace (same subst_same)
open SpreadOrthogonalProjector (adjoint)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g : PTm 2} {D d E M y P : PTm n}

theorem seed_fixed (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d) :
    let k := retainedFillingCount D d
    let Q := flagProjection (labelled g D E d M y) d
    Γ ⊢[PRAAx] same (rightMap Q (seed D d) k k one) (seed D d) k one := by
  dsimp only
  ipra_rw [← seed_vector c h init] using [subst_same,subst_rightMap]
  exact orbit_fixed _ hd c h

theorem seedAt_adjoint (W : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) :
    let m := retainedFillingCount D d
    Γ ⊢[PRAAx] cell (rightMap (adjoint (seedAt D d P) m one) (vector D W d) one m one) zero zero ≐
      value D W P (columns D d) d := by
  let X := sequence (var 1) one P
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  have e : Γ ⊢[PRAAx] entry X zero ≐ P := by ipra_seq hz
  have v : Γ ⊢[PRAAx] diagramRowValid D (entry X zero) d := by
    ipra_rw [e] using [subst_diagramRowValid]
    exact hp
  refine (adjoint_vector_at W hd hz v).eqTrans ?_
  ipra_rw [e] using [subst_value]

#print axioms seed_fixed
#print axioms seedAt_adjoint

end LeanProofs.IPRA.Analysis.GaussianFillingAction
