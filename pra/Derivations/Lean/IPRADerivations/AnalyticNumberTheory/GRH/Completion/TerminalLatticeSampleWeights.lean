import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleCoefficients

/-! Use the longer coefficient buffer for the projection
weights on both sides of the comparison. -/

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
open GaussianRationalFiberVandermonde (row table_row subst_table subst_row)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open TerminalLatticeCyclic (normalized subst_normalized)
open TerminalTraceGenerator (element subst_element)
open TerminalTracePacket (fields weights at_fields subst_fields subst_weights)
open RationalPolynomialBuffersGaussianEmbedding (leftPad)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def padBody : PTm 3 :=
  let m := fstT (sndT (var 2))
  leftPad (raw (fstT (var 2)) m (sndT (sndT (var 2))) (var 0) zero) (pred m)

def padded (L m U G : PTm n) := table padBody G one (pairT L (pairT m U))
ipra_subst padded

theorem padded_at (L m U G i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i G) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (padded L m U G) i j ≐ leftPad (raw L m U i zero) (pred m) := by
  refine (table_lookup padBody G one (pairT L (pairT m U)) i j hi hj).eqTrans ?_
  ipra_eval [padBody]

theorem pad_at (A W L m U G i j : PTm n) (s : Γ ⊢[PRAAx] faithful A W L m)
    (hi : Γ ⊢[PRAAx] lt i G) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (weights A m (matrix W U G one) G) i j ≐ cell (padded L m U G) i j := by
  have e := padded_at L m U G i j hi hj
  have a : Γ ⊢[PRAAx] cell (weights A m (matrix W U G one) G) i j ≐
      TerminalTraceEvaluation.padded A m (cell (matrix W U G one) i zero) := by
    refine (table_lookup TerminalTracePacket.weightBody G one
      (pairT A (pairT m (matrix W U G one))) i j hi hj).eqTrans ?_
    ipra_eval [TerminalTracePacket.weightBody]
  refine a.eqTrans (Prf.eqTrans ?_ e.eqSymm)
  unfold TerminalTraceEvaluation.padded raw
  ipra_specialize s at (cell U i zero) as t using [faithful]
  ipra_rw [matrix_at W U G one i zero hi (le_refl one),t]

theorem padded_eq (A W L m U G : PTm n) (s : Γ ⊢[PRAAx] faithful A W L m) :
    Γ ⊢[PRAAx] weights A m (matrix W U G one) G ≐ padded L m U G := by
  refine table_ext _ _ _ _ _ _ ?_
  unfold sameCells sameList
  ipra_enter [hi,hj] with [s] using [subst_faithful,subst_weights,subst_matrix,subst_padded]
  exact pad_at _ _ _ _ _ _ _ _ s hi hj

#print axioms pad_at
#print axioms padded_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
