import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetSeed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetCross

/-! Each translated cross entry is exactly a finite Gaussian sum of products evaluated at the original packet addresses. This includes the ordinary Gram entries by taking the zero translate. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum)
open GaussianRationalConjugation (point_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (right_map_cell)
open SpreadOrthogonalProjector (adjoint_at subst_adjoint)
open SpreadTranslatedTable (subst_translate)
open SpreadPacketAction (block byClass subst_block)
open TerminalLatticeSample (packetProgram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairing (P : PTm 3) (r : PTm 2) (θ : PTm 1) (K M y g i j : PTm n) :=
  sum (summand P r θ) M (request K y g i j)

theorem pairing_eq (P : PTm 3) (r : PTm 2) (θ : PTm 1) (K M d y g i j : PTm n)
    (key : Γ ⊢[PRAAx] block θ y ≐ K)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] crossEntry (packetProgram (byClass P r) θ) M d y g i j ≐
      pairing P r θ K M y g i j := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [hi,hj,key] using [subst_block,subst_request,subst_scalarData,
    subst_adjoint,subst_translate]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr ((adjoint_at _ _ _ _ _ ht hi).eqTrans
      (point_congr (seed_at P r θ _ _ _ _ zero _ _ key ht hi))) (seed_at P r θ _ _ _ _ _ _ _ key ht hj)).eqTrans
      (summand_at _ _ _ _ _ _ _ _ _).eqSymm)

#print axioms pairing_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
