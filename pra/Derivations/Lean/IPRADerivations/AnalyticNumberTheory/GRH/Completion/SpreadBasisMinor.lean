import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawRestrictedMinor
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingMinorAction

/-! Read a nonzero row minor from an independent rectangular
matrix. The search needs no supplied minor or determinant bound. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRankRowBound (rank_le_rows)
open GaussianRationalRowElimination (shape)
open GaussianScalarDeterminant (scalarDet)
open TerminalFillingMinorAction (selectionIn)
open TerminalRowMinor (rowMinor)
open TerminalRowMultiplicity (digitRows digit_rows_at subst_digitRows)
open TerminalSourceRawRestrictedMinor (supportedMinorIndex supported_minor_of_full_rank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rows (Y R v : PTm n) := digitRows R v (supportedMinorIndex Y R v)

theorem minor (Y R v : PTm n) (hv : Γ ⊢[PRAAx] le one v) (s : Γ ⊢[PRAAx] shape Y R v)
    (h : Γ ⊢[PRAAx] rank Y R v ≐ v) :
    let W := rows Y R v
    Γ ⊢[PRAAx] selectionIn W v R ⋏ neg (scalarDet (rowMinor Y W v) v ≐ qzero) := by
  intro W
  have hR := le_trans hv (le_congr h (.eqRefl _) (rank_le_rows Y R v))
  refine .andI ?_ (supported_minor_of_full_rank Y R v s h).andE₂.andE₂
  let j := supportedMinorIndex Y R v
  change Γ ⊢[PRAAx] selectionIn (digitRows R v j) v R
  unfold selectionIn
  ipra_enter [hi] with [hR] using [subst_digitRows]
  exact lt_congr (digit_rows_at _ _ hi).eqSymm (.eqRefl _)
    (Foundations.FiniteSetExponential.dg_lt (Common.pos_of_one_le hR) (var 0) _)

#print axioms minor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
