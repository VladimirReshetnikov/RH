import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramCoordinateColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPaddedCells

/-! # The auxiliary norm of a completed rectangular basis -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalPaddedBasis

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (add_lt_left)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta)
open RationalGaussianProduct (embeds subst_embeds at_cell)
open RowGramAuxiliaryMaximum (coordinate coordinate_value unitTail unit_parts)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X r v j : PTm n}

theorem auxiliary_coordinate
    (e : Γ ⊢[PRAAx] embeds (completed B X r v) A (X+v) v)
    (hj : Γ ⊢[PRAAx] lt j v) (h : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] coordinate A (X+v) j (X+j) := by
  unfold coordinate
  ipra_enter [hi] with [e,hj,h] using [subst_embeds,subst_completed,subst_cell,subst_delta]
  exact (at_cell e hi hj).eqSymm.eqTrans (embedded_auxiliary _ hi hj h)

theorem auxiliary_units (e : Γ ⊢[PRAAx] embeds (completed B X r v) A (X+v) v) :
    Γ ⊢[PRAAx] unitTail A (X+v) v r := by
  unfold unitTail
  ipra_enter [hj,h] with [e] using [subst_embeds,subst_completed,
    AnalyticNumberTheory.GRH.TerminalRowGramDiagonal.subst_diagonalValue]
  exact coordinate_value zero (add_lt_left _ hj) (auxiliary_coordinate e hj h)

theorem auxiliary_parts (e : Γ ⊢[PRAAx] embeds (completed B X r v) A (X+v) v) :
    let M := RowGramAuxiliaryMaximum.maximum one A (X+v) v r zero
    Γ ⊢[PRAAx] RationalPositiveCover.top M ≐ one ⋏ RationalPositiveCover.bottom M ≐ one :=
  unit_parts (auxiliary_units e)

#print axioms auxiliary_coordinate
#print axioms auxiliary_units
#print axioms auxiliary_parts

end LeanProofs.IPRA.Analysis.RationalPaddedBasis
