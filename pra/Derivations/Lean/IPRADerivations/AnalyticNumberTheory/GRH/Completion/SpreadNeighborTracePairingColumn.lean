import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceValueColumns

/-! Equality of first columns is stable under a linear map.
A left inverse recovers the original first columns up to
canonical recoding of Gaussian rational entries. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open SpreadNeighborSquareShell (trace subst_trace value subst_value shell subst_shell component)
open SpreadNeighborPartMatrix (table subst_table at_cell)
open SpreadNeighborTraceForm (pull subst_pull)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianTranslatedNonconstant (recode recode_congr)
open GaussianRationalRightMapComposition (left_inverse_map_at)

def columnEq (A B f : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    cell (Syn.shift A) (var 0) zero ≐ cell (Syn.shift B) (var 0) zero)

ipra_subst columnEq [subst_cell,Syn.shift_subst,Syn.subst_shift]

theorem column_read {A B f i : PTm n} (h : Γ ⊢[PRAAx] columnEq A B f)
    (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] cell A i zero ≐ cell B i zero := by
  ipra_elim h at i with [hi] using [subst_cell]

theorem multiply_at (W : PTm n) {A B f i : PTm n} (h : Γ ⊢[PRAAx] columnEq A B f)
    (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] cell (rightMap W A f f one) i zero ≐ cell (rightMap W B f f one) i zero := by
  refine (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [h] using [subst_scalarData,subst_columnEq]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) (column_read h hk)).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm)

theorem recover_at {W U A B f i : PTm n}
    (u : Γ ⊢[PRAAx] identityCells (rightMap U W f f f) f)
    (h : Γ ⊢[PRAAx] columnEq (rightMap W A f f one) (rightMap W B f f one) f)
    (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] recode (cell A i zero) ≐ recode (cell B i zero) :=
  (left_inverse_map_at _ _ _ _ _ _ _ _ u hi (le_refl one)).eqSymm.eqTrans
    ((multiply_at U h hi).eqTrans (left_inverse_map_at _ _ _ _ _ _ _ _ u hi (le_refl one)))

#print axioms recover_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation
