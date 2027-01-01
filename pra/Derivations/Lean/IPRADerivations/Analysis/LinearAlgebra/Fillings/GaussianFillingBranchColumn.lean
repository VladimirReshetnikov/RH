import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchProduct
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRestriction

/-! # The adjoint of the branching map on a flag vector

After multiplication by a common pivot product, the entire column
comes from the action of the eliminated matrices on a single seed.
The seed depends only on the pair of diagrams. -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadOrthogonalProjector (adjoint)
open TerminalFillingDiagramRows (increasingFillings increasing_filling_at decodedFilling
  decoded_valid diagramRowValid subst_diagramRowValid)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d P i : PTm n}

namespace GaussianFillingAction

theorem seedAt_action (W : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    let r := retainedFillingCount D d
    Γ ⊢[PRAAx] cell (rightMap (operator D W d) (seedAt D d P) r r one) i zero ≐
      value D W (decodedFilling D d i) P d := by
  let X := increasingFillings D d
  let Y := sequence (var 1) one P
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  have first : Γ ⊢[PRAAx] entry Y zero ≐ P := sequence_decode (var 1) hz
  have hy : Γ ⊢[PRAAx] diagramRowValid D (entry Y zero) d := by
    ipra_rw [first] using [subst_diagramRowValid]
    exact hp
  refine (matrix_restriction_at W hi hz (increasing_valid D d hd hi) hy).eqTrans
    ((matrix_at D W d X Y hi hz).eqTrans ?_)
  unfold X
  ipra_rw [increasing_filling_at D d i hi,first] using [subst_value]

#print axioms seedAt_action

end GaussianFillingAction

namespace GaussianFillingBranch

open GaussianFillingAction (vector value subst_value columns initialFilling operator seedAt seedAt_action)

def branchSeed (A D d : PTm n) := seedAt A d (newColumns A D d)

ipra_subst branchSeed

theorem branch_column_at (W : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount A d)) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    let V := rightMap (adjoint (embedding A D d) m k) (vector D W d) k m one
    let U := operator A (transformed A W d) d
    Γ ⊢[PRAAx] qmul (clearingProduct A D W d) (cell V i zero) ≐
      qmul (multiplierProduct A D W d) (cell (rightMap U (branchSeed A D d) k k one) i zero) := by
  dsimp only
  ipra_rw [embedding_adjoint_vector W ha hd b hi,init] using [subst_qmul,subst_value]
  exact (branch_product W b r (decoded_valid A d i ha)).eqTrans
    (qmul_congr (.eqRefl _) (seedAt_action _ ha (newColumns_valid b r) hi).eqSymm)

#print axioms subst_branchSeed
#print axioms branch_column_at

end GaussianFillingBranch

end LeanProofs.IPRA.Analysis
