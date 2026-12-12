import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTracePairingRecovery

/-! Switch between coefficient-first and summand-first
layouts. The permutation uses the two Euclidean divisions
and allows variable coefficient degree and multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Interleaved

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDeterminantLastRowProduct (cell_congr)
open SpreadOrthogonalProjector (gram subst_gram adjoint subst_adjoint adjoint_at)
open SpreadNeighborRepeatedColumns (copies subst_copies)
open SpreadNeighborRepeatedTrace (tile subst_tile tiles subst_tiles)
open SpreadNeighborGramFrame (frame diagonal)
open SpreadMatrixTrace (same subst_same)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalFiberVandermonde (delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)

def place (f m i : PTm n) := f*rem i m+quo i m
ipra_subst place

variable {f m i j : PTm n}

theorem quotient (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i (f*m)) :
    Γ ⊢[PRAAx] lt (quo i m) f :=
  Division.quo_lt_of_lt_mul (Common.pos_of_one_le hm) (lt_congr (.eqRefl _) (mul_comm _ _) hi)

theorem inside (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i (f*m)) :
    Γ ⊢[PRAAx] lt (place f m i) (f*m) :=
  SpreadNeighborRepeatedColumns.offset_lt (quotient hm hi) (div_mod_at (Common.pos_of_one_le hm)).andE₂

theorem index (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i (f*m)) :
    Γ ⊢[PRAAx] (quo (place f m i) f ≐ rem i m) ⋏ (rem (place f m i) f ≐ quo i m) :=
  div_mod_unique_at (q := rem i m) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) (quotient hm hi)))
    (.eqRefl _) (quotient hm hi)

theorem undo (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i (f*m)) :
    Γ ⊢[PRAAx] place m f (place f m i) ≐ i :=
  (congrAdd (congrMul (.eqRefl m) (index hm hi).andE₂) (index hm hi).andE₁).eqTrans
    (div_mod_at (Common.pos_of_one_le hm)).andE₁.eqSymm

theorem unit (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i (f*m))
    (hj : Γ ⊢[PRAAx] lt j (f*m)) :
    Γ ⊢[PRAAx] delta (place f m i) (place f m j) ≐ delta i j := by
  ipra_rcases eq_or_ne i j as h | h with [hm,hi,hj]
  · exact (delta_equal _ _ (by ipra_rw [h] using [subst_place])).eqTrans (delta_equal _ _ h).eqSymm
  refine Prf.eqTrans ?_ (delta_unequal _ _ h).eqSymm
  apply delta_unequal
  apply Prf.impI
  apply h.wk.impE
  refine (undo hm.wk hi.wk).eqSymm.eqTrans (Prf.eqTrans ?_ (undo hm.wk hj.wk))
  exact congrAdd (congrMul (.eqRefl _) (congrAp2 remF Prf.hyp0 (.eqRefl _)))
    (congrAp2 quoF Prf.hyp0 (.eqRefl _))

#print axioms unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Interleaved
