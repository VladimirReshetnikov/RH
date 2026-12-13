import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortStack
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRepeatedPairing

/-! The actual Gram diagonal of the lifted supplement equals the
diagonal of the original expansion. Repeating the classes thus
has no effect on the squared length bound. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point_congr point_bound)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open SpreadOrthogonalProjector (gram adjoint adjoint_at subst_adjoint)
open SpreadNeighborRepeatedColumns (copies subst_copies pairing)
open TerminalSourceShortNorm (stackedRows subst_stackedRows)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem repeated_diagonal (Y b s c l : PTm n) (hl : Γ ⊢[PRAAx] lt l (s*c)) :
    Γ ⊢[PRAAx] cell (gram (copies Y b s c) (b*c) (s*c)) l l ≐
      cell (gram Y b s) (rem l s) (rem l s) := by
  have hs := OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_succ _) hl)
  exact (SpreadMatrixTrace.read (pairing Y Y b c hs) hl hl).eqTrans
    ((SpreadNeighborRepeatedTrace.read _ _ hl hl).eqTrans
      (sel_one (eqb_of_eq (.eqRefl _))))

theorem stacked_diagonal (F X C c b k v s j l : PTm n)
    (h : Γ ⊢[PRAAx] corresponds X C c k v s j l)
    (hj : Γ ⊢[PRAAx] lt j v) (hl : Γ ⊢[PRAAx] lt l (s*c)) :
    let Y := stackedRows F X c b k v
    let Z := rightMap F C b k s
    Γ ⊢[PRAAx] cell (gram Y (b*c) v) j j ≐ cell (gram Z b s) (rem l s) (rem l s) := by
  intro Y Z
  let W := copies Z b s c
  refine (right_map_cell (adjoint Y (b*c) v) Y v (b*c) v j j hj hj).eqTrans
    (Prf.eqTrans ?_ ((right_map_cell (adjoint W (b*c) (s*c)) W (s*c) (b*c) (s*c) l l hl hl).eqSymm.eqTrans
      (repeated_diagonal Z b s c l hl)))
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [h,hj,hl] using [Y,W,Z,subst_scalarData,subst_adjoint,subst_stackedRows,
    subst_copies,subst_rightMap,subst_corresponds]
  ipra_scope t sh Δ shifting [F,X,C,c,b,k,v,s,j,l]
  have a := stacked F' X' C' c' b' k' v' s' j' l' h hj hl t ht
  have e := (adjoint_at (stackedRows F' X' c' b' k' v') _ _ t j' ht hj).eqTrans
    ((point_congr a).eqTrans (adjoint_at (copies (rightMap F' C' b' k' s') b' s' c') _ _ t l' ht hl).eqSymm)
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr e a).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms repeated_diagonal
#print axioms stacked_diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
