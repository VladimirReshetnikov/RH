import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualExchange

/-! Use the rectangular table transpose on unreduced lifted vector codes. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (substitutedExponent totalDegree)
open MinorSubst (degreeWord subst_degreeWord)
open ReplayLinear (multiplicity subst_multiplicity)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (subst_transpose transpose_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def flipMatrix (M N U : PTm n) := GaussianRationalRowIndependence.transpose M N U
ipra_subst flipMatrix [subst_transpose]

theorem adjoint_flip (M N U : PTm n) :
    Γ ⊢[PRAAx] adjoint M (flipMatrix M N U) N U := by
  unfold adjoint adjointRow
  ipra_enter [hi,hj] using [subst_cell,subst_flipMatrix]
  exact (transpose_lookup _ _ _ _ _ hj hi).eqSymm

#print axioms adjoint_flip

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
