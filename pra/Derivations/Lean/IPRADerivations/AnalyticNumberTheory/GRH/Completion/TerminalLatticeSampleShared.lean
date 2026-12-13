import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleReadings
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceIdempotent

/-! With a canonical source, the local integer probes are
made on the same labelled root list as the determinant estimates.
Every admissible input supplies such a source by normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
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
open TerminalLatticeSource (observed radius gap integers)
open TerminalGeneratorGap (divisor)
open TerminalGeneratorSchedule (traces)
open TerminalTraceGram (Data)
open TerminalGeneratorCaps (Prior)
open TerminalGramProducer (Rates)
open TerminalGeneratorMargin (strict)
open TerminalGeneratorMultiplier (caps)
open TerminalGeneratorSide (bounds)

variable {Γ : List (Fm PTm 1)}

open TerminalLatticeCyclic (normalized)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalLocalHeight (Budget)
open TerminalLatticeSource (canonical_input)

variable (a : Data 1) (L r : PTm 1) (z : Rates) (b : Margins)
variable (s : SourceData) (P τ h k : PTm 1) (g w : PTm 2)

def canonical : Data 1 := {a with generator := normalized a.generator a.degree}

def prepared := admissible a ⋏ normalized a.generator a.degree ≐ a.generator

theorem prepare (ha : Γ ⊢[PRAAx] admissible a) :
    Γ ⊢[PRAAx] prepared (canonical a) :=
  canonical_input _ _ ha.andE₁ ha.andE₂.andE₁ ha.andE₂.andE₂

private theorem observed_eq {F m : PTm 1} (u : PTm 1)
    (h : Γ ⊢[PRAAx] normalized F m ≐ F) :
    Γ ⊢[PRAAx] observed F m u ≐ observed (normalized F m) m u := by
  ipra_rw [h]

def shared (u : PTm 1) :=
  let f := fixed a L r
  onList s P τ h r f g w (cutoff s P τ h k r f g w) (observed a.generator a.degree u)

theorem shared_probes (u : PTm 1) (ha : Γ ⊢[PRAAx] prepared a)
    (t : Γ ⊢[PRAAx] shared a L r s P τ h k g w u) :
    Γ ⊢[PRAAx] probes s P τ h k r (fixed a L r) g w u :=
  from_list s P τ h r (fixed a L r) g w _ _ u (observed_eq u ha.andE₂) t

theorem shared_sizes (B : Budget) (M : PTm 1)
    (ha : Γ ⊢[PRAAx] prepared a) (d : Γ ⊢[PRAAx] dimensions a r z)
    (hc : Γ ⊢[PRAAx] charges s h k) (hM : Γ ⊢[PRAAx] le one M)
    (rank : Γ ⊢[PRAAx] (fixed a L r).full r)
    (pay : Γ ⊢[PRAAx] (localProducer s P τ h k r (fixed a L r) g w).affordable r B M z)
    (e : Γ ⊢[PRAAx] estimates a L r z b (jointGrid a L r z b s P τ h k g w))
    (t : Γ ⊢[PRAAx] shared a L r s P τ h k g w (jointGrid a L r z b s P τ h k g w)) :
    Γ ⊢[PRAAx] ((localProducer s P τ h k r (fixed a L r) g w).data r s B M).sizes r :=
  joint_sizes a L r z b s P τ h k g w B M ha.andE₁ d hc hM rank pay e
    (shared_probes a L r s P τ h k g w _ ha t)

#print axioms prepare
#print axioms shared_probes
#print axioms shared_sizes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
