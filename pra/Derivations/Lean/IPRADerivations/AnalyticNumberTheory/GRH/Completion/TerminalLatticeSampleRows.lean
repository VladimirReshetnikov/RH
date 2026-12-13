import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleMatrix

/-! The two packet layouts use different matrix dimensions.
Both supply the projection tests using the same samples, without
new precision or membership tests for the individual rows. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open RationalGaussianEmbedding (embed embed_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul)
open TerminalLatticeCyclic (moments scale packet subst_moments subst_scale subst_packet)
open TerminalTraceRecovery (vector subst_vector signed)
open TerminalGeneratorProjection (source subst_source)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianScalarColumnSelection (cell_congr)
open TerminalThetaPolynomial (response support group)
open TerminalGeneratorCoordinate (selectedRows directRows)
open TerminalGeneratorTranslate (entries)
open TerminalGeneratorReference (live)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem entries_of_pool (A W m D B U N G X t y : PTm n) (a : Γ ⊢[PRAAx] ready A W m D B)
    (ht : Γ ⊢[PRAAx] lt t G) (hy : Γ ⊢[PRAAx] lt y N) :
    Γ ⊢[PRAAx] entries A (selected W U N G X) m D B t y X := by
  unfold entries
  ipra_enter [hx] with [a,ht,hy] using [subst_selected,subst_ready]
  ipra_scope x sh Δ shifting [W,U,N,G,X]
  have e := snd_pair (Γ := Δ) (translations W' U' N' G' X')
    (pairT (matrix W' (support U') X' one) (matrix W' (group U') G' one))
  exact .andI (from_matrix a (response_at _ _ _ _ _ _ ht) hx hy)
    (from_matrix a e.fstE hx (le_refl one))

theorem selected_rows (A W m D B U N G X y : PTm n) (a : Γ ⊢[PRAAx] ready A W m D B)
    (hy : Γ ⊢[PRAAx] lt y N) :
    Γ ⊢[PRAAx] selectedRows A (selected W U N G X) m D B y G X := by
  unfold selectedRows
  ipra_enter [ht] with [a,hy] using [subst_selected,subst_ready]
  ipra_scope t sh Δ shifting [W,U,N,G,X]
  have e := snd_pair (Γ := Δ) (translations W' U' N' G' X')
    (pairT (matrix W' (support U') X' one) (matrix W' (group U') G' one))
  exact .andI (entries_of_pool _ _ _ _ _ _ _ _ _ _ _ a ht hy)
    (from_matrix a e.sndE ht (le_refl one))

theorem direct_rows (A W m D B U N G y : PTm n) (a : Γ ⊢[PRAAx] ready A W m D B)
    (hy : Γ ⊢[PRAAx] lt y N) :
    Γ ⊢[PRAAx] directRows A (direct W U N G) m D B y G := by
  unfold directRows
  ipra_enter [ht] with [a,hy] using [subst_direct,subst_ready]
  exact .andI (from_matrix a (fst_pair _ _) ht hy) (from_matrix a (snd_pair _ _) ht (le_refl one))

#print axioms entries_of_pool
#print axioms selected_rows
#print axioms direct_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
