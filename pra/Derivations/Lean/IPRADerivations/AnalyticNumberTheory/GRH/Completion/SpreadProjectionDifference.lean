import IPRADerivations.Core.LogicTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGaussianFour

/-! P Y Q = Y Q implies that the mass in P is at least the mass
captured by Q. The excess is the sum of the entrywise squares
of P Y - Y Q. All matrix entries are Gaussian rationals. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectionPairing

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianPositiveRealArithmetic (positive positive_congr)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadMatrixTrace (tr same diagonal_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem congr {a b c d x y z t : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ x) (hb : Γ ⊢[PRAAx] b ≐ y)
    (hc : Γ ⊢[PRAAx] c ≐ z) (hd : Γ ⊢[PRAAx] d ≐ t) :
    Γ ⊢[PRAAx] gap a b c d ≐ gap x y z t := by
  ipra_rw [ha,hb,hc,hd] using [subst_gap]

private theorem column (A B M N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    let entry := fun U V => GaussianPolynomialDeterminantTerms.cell
      (rightMap (adjoint U M N) V N M N) j j
    Γ ⊢[PRAAx] positive (gap (entry A A) (entry A B) (entry B A) (entry B B)) := by
  intro entry
  refine positive_congr (congr (right_map_cell _ _ _ _ _ _ _ hj hj)
    (right_map_cell _ _ _ _ _ _ _ hj hj) (right_map_cell _ _ _ _ _ _ _ hj hj)
    (right_map_cell _ _ _ _ _ _ _ hj hj)).eqSymm ?_
  refine sum_gap _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hj] using [subst_scalarData,subst_adjoint]
  have a := adjoint_at (Syn.shift A) _ _ _ _ hi hj
  have b := adjoint_at (Syn.shift B) _ _ _ _ hi hj
  exact positive_congr (congr
    ((scalar_body_at _ _ _ _ _).eqTrans (qmul_congr a (.eqRefl _)))
    ((scalar_body_at _ _ _ _ _).eqTrans (qmul_congr a (.eqRefl _)))
    ((scalar_body_at _ _ _ _ _).eqTrans (qmul_congr b (.eqRefl _)))
    ((scalar_body_at _ _ _ _ _).eqTrans (qmul_congr b (.eqRefl _)))).eqSymm (square _ _)

theorem difference (A B M N : PTm n) :
    Γ ⊢[PRAAx] positive (gap (pairing A A M N) (pairing A B M N)
      (pairing B A M N) (pairing B B M N)) := by
  unfold pairing tr
  refine sum_gap _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_rightMap,subst_adjoint]
  simp only [diagonal_at]
  exact column _ _ _ _ _ hj

theorem captured (P Q Y M N : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P M) (hq : Γ ⊢[PRAAx] orthogonal Q N)
    (fixed : Γ ⊢[PRAAx] same (rightMap P (rightMap Y Q M N N) M M N) (rightMap Y Q M N N) M N) :
    Γ ⊢[PRAAx] positive (qsub (pairing Y (rightMap P Y M M N) M N)
      (pairing Y (rightMap Y Q M N N) M N)) := by
  ipra_rcases four P Q Y M N hp hq fixed as ⟨aa,ab,ba,bb⟩
  exact positive_congr ((congr aa ab ba bb).eqTrans (gap_cancel _ _)) (difference _ _ _ _)

#print axioms captured

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectionPairing
