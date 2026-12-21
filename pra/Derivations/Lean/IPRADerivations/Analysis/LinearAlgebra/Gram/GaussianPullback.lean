import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadMatrixEquality
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadMatrixTrace
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadAdjoint
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapComposition
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticCoefficientValues
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.GaussianTranslatedNonconstant

/-! A transition between two rational charts of a fixed form
preserves the two original trace forms. The change of coordinates
is computed as G·Y with G the inverse of the first chart X.
Composing X and G may recode the entries of Y. Both the adjoint
and the product absorb that recoding. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceForm

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightMapComposition (left_inverse_map_at)
open GaussianTranslatedNonconstant (recode)
open GaussianRationalConjugation (point point_add point_zero point_congr point_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qzero_add qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadMatrixTrace (same subst_same pre post chain flip reverse_product assoc)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pull (T X N : PTm n) := rightMap (adjoint X N N) (rightMap T X N N N) N N N

ipra_subst pull [subst_adjoint,subst_rightMap]

theorem compose (T X Y N : PTm n) :
    Γ ⊢[PRAAx] same (pull T (rightMap X Y N N N) N) (pull (pull T X N) Y N) N N := by
  let U := adjoint X N N
  let V := adjoint Y N N
  let Z := rightMap X Y N N N
  refine chain (post (rightMap T Z N N N) N (reverse_product X Y N N N)) ?_
  refine chain (assoc V U (rightMap T Z N N N) N N N N) ?_
  exact pre V N (chain (pre U N (flip (assoc T X Y N N N N)))
    (flip (assoc U (rightMap T X N N N) Y N N N N)))

private theorem conjugate (q : PTm n) :
    Γ ⊢[PRAAx] point (recode q) ≐ point q :=
  (point_add _ _).eqTrans ((qadd_congr point_zero (.eqRefl _)).eqTrans
    (qzero_add _ (point_canonical q)))

variable {X G Y N : PTm n}

theorem restored_adjoint (h : Γ ⊢[PRAAx] identityCells (rightMap X G N N N) N) (Y : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (rightMap X (rightMap G Y N N N) N N N) N N) (adjoint Y N N) N N := by
  unfold same
  ipra_enter [hi] with [h] using [subst_rightMap,subst_adjoint,subst_identityCells]
  unfold SpreadMatrixTrace.row
  ipra_enter [hj] with [hi,h] using [subst_rightMap,subst_adjoint,subst_identityCells]
  refine (adjoint_at _ _ _ _ _ hj hi).eqTrans (Prf.eqTrans ?_ (adjoint_at _ _ _ _ _ hj hi).eqSymm)
  exact (point_congr (left_inverse_map_at _ _ _ _ _ _ _ _ h hj hi)).eqTrans (conjugate _)

/-- A split injection cancels inside a rectangular product. Multiplying
on the left absorbs the recoding of the remaining factor. -/
theorem restored_rect {Q F K M : PTm n} (h : Γ ⊢[PRAAx] identityCells (rightMap Q F M K M) M)
    (T X L N : PTm n) :
    Γ ⊢[PRAAx] same (rightMap T (rightMap Q (rightMap F X K M N) M K N) L M N)
      (rightMap T X L M N) L N := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [h] using [subst_rightMap,subst_identityCells]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hj,h] using [subst_rightMap,subst_identityCells,subst_scalarData]
  refine (scalar_body_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (scalar_body_at _ _ _ _ _).eqSymm)
  exact (qmul_congr (.eqRefl _) (left_inverse_map_at _ _ _ _ _ _ _ _ h hk hj)).eqTrans
    (qmul_recode_right _ _)

theorem restored_product (h : Γ ⊢[PRAAx] identityCells (rightMap X G N N N) N) (T Y : PTm n) :
    Γ ⊢[PRAAx] same (rightMap T (rightMap X (rightMap G Y N N N) N N N) N N N)
      (rightMap T Y N N N) N N :=
  restored_rect h T Y N N

theorem restores (h : Γ ⊢[PRAAx] identityCells (rightMap X G N N N) N) (T Y : PTm n) :
    Γ ⊢[PRAAx] same (pull T (rightMap X (rightMap G Y N N N) N N N) N) (pull T Y N) N N :=
  chain (pre _ N (restored_product h T Y)) (post _ N (restored_adjoint h Y))

theorem transition {T S R : PTm n} (h : Γ ⊢[PRAAx] identityCells (rightMap X G N N N) N)
    (hx : Γ ⊢[PRAAx] same (pull T X N) S N N) (hy : Γ ⊢[PRAAx] same (pull T Y N) R N N) :
    Γ ⊢[PRAAx] same (pull S (rightMap G Y N N N) N) R N N := by
  let L := rightMap G Y N N N
  refine chain (pre (adjoint L N N) N (post L N (flip hx))) ?_
  exact chain (flip (compose T X L N)) (chain (restores h T Y) hy)

#print axioms compose
#print axioms transition

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceForm
