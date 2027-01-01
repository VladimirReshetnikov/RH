import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchBlock
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIsometryCompression
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSignedGram

/-! # The branching inclusion intertwines block diagonal actions

Compression computes the induced operator. Applying the same calculation
to the Gram matrix shows that the entire image lies in the embedded
space. Taking adjoints gives the identity for restriction. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFillingAction (operator operator_gram operator_adjoint)
open GaussianIsometryLift (intertwine_of_compression adjoint_intertwine)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianSignedGram (gram_scale)
open SpreadCodedMatrixAlgebra (matScale subst_matScale adjoint_scale)
open SpreadMatrixTrace (same subst_same pre chain flip)
open SpreadOrthogonalProjector (adjoint)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D F W S d : PTm n}

theorem block_embedding (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (h : Γ ⊢[PRAAx] finalBlocks A F W S d) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    let J := embedding A D d
    let Y := matScale (blockWeight A D S d) (operator A W d) k k
    Γ ⊢[PRAAx] same (rightMap J Y m k k) (rightMap (operator D F d) J m m k) m k := by
  intro m k J Y
  refine intertwine_of_compression (embedding_gram ha hd b) (block_compression ha hd b r h) ?_
  have g := block_compression ha hd b r (finalBlocks_gram r h)
  dsimp only at g
  ipra_rw [operator_gram F hd,operator_gram W ha,blockWeight_gram A D S d] at g using
    [subst_same,subst_rightMap,subst_matScale]
  exact chain g (flip (gram_scale _ _ k k))

theorem block_adjoint_embedding (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (h : Γ ⊢[PRAAx] finalBlocks A F W S d) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    let J := adjoint (embedding A D d) m k
    let Y := matScale (blockWeight A D S d) (operator A W d) k k
    Γ ⊢[PRAAx] same (rightMap J (operator D F d) k m m) (rightMap Y J k k m) k m := by
  intro m k J Y
  have e := block_embedding ha hd b r (finalBlocks_adjoint r h)
  dsimp only at e
  ipra_rw [operator_adjoint F hd,operator_adjoint W ha,blockWeight_adjoint A D S d] at e using
    [subst_same,subst_rightMap,subst_matScale]
  exact adjoint_intertwine (chain (pre (embedding A D d) m (adjoint_scale _ _ k k)) e)

#print axioms block_embedding
#print axioms block_adjoint_embedding

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
