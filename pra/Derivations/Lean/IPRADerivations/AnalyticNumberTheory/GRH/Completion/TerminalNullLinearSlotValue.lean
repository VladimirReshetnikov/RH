import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotForm

/-! Identify each sparse linear form with the weighted dot product of
the chosen source row and the transformed direction. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_slot_value (x Y G C m Q N i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q N)) :
    Γ ⊢[PRAAx] linearForm (linearMatrix Y G C m Q N) x m i ≐
      slotValue (sites x Q N m) Y G C m (slotSite N i) (slotHeight N i)
        (slotOrdinal N i) (slotRow N i) := by
  unfold slotValue scalarDot
  refine Prf.eqTrans ?_ (sum_multiply _ _ _ _)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ha] with [hi] using [subst_linearData,subst_linearMatrix,subst_slotCount,subst_scalarData,
    subst_sites,subst_newDirections,subst_pairT,subst_entry,subst_cell,subst_slotSite,
    subst_slotHeight,subst_slotOrdinal,subst_slotRow]
  have bound := linear_bounds _ _ _ hi
  refine (linear_term_read _ _ _ _ _ _ _ _ _ hi ha).eqTrans
    (Prf.eqTrans ?_ (multiply_body_at _ _ _ _).eqSymm)
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _).eqSymm)
  unfold linearWeight
  refine (qmul_associative _ _ _).eqTrans (qmul_congr (.eqRefl _) ?_)
  exact (qmul_commutative _ _).eqTrans
    (qmul_congr (sites_cell _ _ _ _ _ _ _ bound.andE₁ bound.andE₂ ha).eqSymm (.eqRefl _))

#print axioms linear_slot_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
