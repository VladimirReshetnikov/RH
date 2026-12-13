import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionMomentEntries

/-! Take the discrepancy table directly from the normalized amplitudes and the principal matrices. Equalizing the scale and the denominator proves the signed block formula in the original units. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open SpreadProjectedOrbit (expansion blockRow remainders subst_remainders errors_at)
open SpreadGramError (relation subst_relation normalized normalized_relation)
open SpreadPairingFlat (slot subst_slot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem accept (x y u b : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (e : Γ ⊢[PRAAx] y ≐ normalized b b x u) :
    Γ ⊢[PRAAx] relation (naturalPoint b) (naturalPoint b) x y u := by
  ipra_rw [e] using [subst_relation]
  exact normalized_relation b b x u hb

theorem exact_error (A U : PTm 2) (K d b a z : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] expansion A U (remainders A U K d b b a z) K d b a z := by
  unfold expansion blockRow
  ipra_enter [hg,hi] with [hb] using [subst_relation,subst_naturalPoint,subst_remainders,
    subst_cell,subst_slot,subst_inst2]
  exact accept _ _ _ _ hb (errors_at A U _ _ _ _ _ _ _ _ hg hi)

#print axioms exact_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
