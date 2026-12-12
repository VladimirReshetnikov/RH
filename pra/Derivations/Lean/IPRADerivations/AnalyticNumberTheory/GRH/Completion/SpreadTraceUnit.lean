import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramNormalization
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadInducedIdentity

/-! Apply the projection estimate to the entire source. A Hermitian
table automatically has canonical entries on its rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (delta delta_canonical subst_delta table subst_table table_lookup)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRightInverseRank (identityCells identityRow subst_identityRow)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (subst_qone)
open GaussianRationalLagrangeCardinals (delta_equal)
open GaussianRationalConjugation (point_congr point_canonical)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open GaussianRationalHorner (canonical_congr)
open SpreadMatrixTrace (same subst_same row tr diagonal_at ones read)
open SpreadInducedAction (right_at)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitTable (d : PTm n) := table (delta (var 0) (var 1)) d d zero

ipra_subst unitTable

theorem unit_at (d i j : PTm n) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (unitTable d) i j ≐ delta i j := by
  refine (table_lookup _ _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [inst3,subst_delta]

theorem unit_cells (d : PTm n) : Γ ⊢[PRAAx] identityCells (unitTable d) d := by
  unfold identityCells
  ipra_enter [hi] using [subst_identityRow,subst_unitTable]
  unfold identityRow
  ipra_enter [hj] with [hi] using [subst_unitTable]
  exact (recode_congr (unit_at _ _ _ hi hj)).eqTrans (recode_eq _ (delta_canonical _ _))

theorem unit_star (d : PTm n) : Γ ⊢[PRAAx] same (adjoint (unitTable d) d d) (unitTable d) d d := by
  unfold same
  ipra_enter [hi] using [subst_adjoint,subst_unitTable]
  unfold row
  ipra_enter [hj] with [hi] using [subst_adjoint,subst_unitTable]
  exact (adjoint_at _ _ _ _ _ hj hi).eqTrans ((point_congr (unit_at _ _ _ hj hi)).eqTrans
    ((delta_star _ _).eqTrans (unit_at _ _ _ hi hj).eqSymm))

theorem unit_dimension (d : PTm n) : Γ ⊢[PRAAx] tr (unitTable d) d ≐ naturalPoint d := by
  refine Prf.eqTrans ?_ (ones d)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_unitTable]
  rw [diagonal_at]
  simp only [inst2,subst_qone]
  exact (unit_at _ _ _ hi hi).eqTrans (delta_equal _ _ (.eqRefl _))

theorem unit_right (C d : PTm n) (hs : Γ ⊢[PRAAx] same (adjoint C d d) C d d) :
    Γ ⊢[PRAAx] same (rightMap C (unitTable d) d d d) C d d := by
  unfold same
  ipra_enter [hi] with [hs] using [subst_adjoint,subst_same,subst_unitTable,subst_rightMap]
  unfold row
  ipra_enter [hj] with [hi,hs] using [subst_adjoint,subst_same,subst_unitTable,subst_rightMap]
  have e := (read hs hi hj).eqSymm.eqTrans (adjoint_at _ _ _ _ _ hj hi)
  exact (right_at _ _ _ _ _ _ (unit_cells _) hi hj).eqTrans
    (recode_eq _ (canonical_congr e (point_canonical _)))

#print axioms unit_right
#print axioms unit_dimension

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
