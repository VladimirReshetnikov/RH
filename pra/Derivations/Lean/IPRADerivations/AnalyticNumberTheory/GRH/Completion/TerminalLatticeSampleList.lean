import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePure

/-! Sum the height and mesh costs over a list of coefficient
polynomials. One extra address makes every lookup total, even
for an empty list. The height can be computed before the desired
trace precision is known. -/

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
open TerminalLatticeSource (integers subst_integers radius radius_one observed observed_data
  observed_tracks traceCost subst_traceCost subst_observed)
open TerminalLatticeCyclic (normalized labelled_recovery)
open TerminalTraceGenerator (labels relation element)
open TerminalTraceClock (comparison)
open TerminalGeneratorProjection (source subst_source)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def highBody : PTm 2 :=
  height (fstT (var 1)) (entry (sndT (sndT (var 1))) (var 0)) (fstT (sndT (var 1)))

def limit (F m L : PTm n) :=
  ap2 (sumF highBody) (succ (length L)) (pairT F (pairT m L))

def meshBody : PTm 2 :=
  stage (fstT (fstT (var 1))) (entry (sndT (sndT (var 1))) (var 0))
    (sndT (fstT (var 1))) (fstT (sndT (var 1)))

def mesh (F m L D : PTm n) :=
  traceCost F m D + ap2 (sumF meshBody) (succ (length L)) (pairT (pairT F m) (pairT D L))

ipra_subst limit
ipra_subst mesh

theorem limit_at (F m L i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ (length L))) :
    Γ ⊢[PRAAx] le (height F (entry L i) m) (limit F m L) := by
  have e : Γ ⊢[PRAAx] inst2 highBody i (pairT F (pairT m L)) ≐ height F (entry L i) m := by
    ipra_eval [highBody]
  exact le_congr e (.eqRefl _) (term_le_sum highBody hi)

theorem mesh_at (F m L D i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ (length L))) :
    Γ ⊢[PRAAx] le (stage F (entry L i) m D) (mesh F m L D) := by
  have e : Γ ⊢[PRAAx] inst2 meshBody i (pairT (pairT F m) (pairT D L)) ≐
      stage F (entry L i) m D := by
    ipra_eval [meshBody]
  exact le_trans (le_congr e (.eqRefl _) (term_le_sum meshBody hi)) (le_add_left _ _)

#print axioms limit_at
#print axioms mesh_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
