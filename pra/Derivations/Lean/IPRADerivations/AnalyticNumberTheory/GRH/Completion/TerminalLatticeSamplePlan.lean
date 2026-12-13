import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorProducer

/-! Plan the simultaneous observation before running the root
solver. In the input data, generator is the integral polynomial,
both sides are tables of addresses in L, and gamma and volume
are also addresses. The joint demand depends only on the
dimensions, the input bounds and the requested rates. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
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

structure Margins where
  filling : PTm 1
  selected : PTm 1
  short : PTm 1
  gammaNum : PTm 1
  gammaDen : PTm 1
  volumeNum : PTm 1
  volumeDen : PTm 1

variable (a : Data 1) (L r : PTm 1) (z : Rates) (b : Margins)

def prior : Prior :=
  let B := limit a.generator a.degree L
  ⟨radius a.generator a.degree,divisor (gap a.generator a.degree),B,b.filling,b.selected,b.short,
    ⟨B,b.gammaNum,b.gammaDen⟩,⟨B,b.volumeNum,b.volumeDen⟩⟩

def requested := succ (a.jointDemand r z (prior a L b))

def grid := mesh a.generator a.degree L (requested a L r z b)

def compile (u : PTm 1) : Data 1 :=
  let W := pool a.generator a.degree L u
  let packets := fun P => family W P a.classes a.coordinates a.columns a.group a.support r
  {a with generator := observed a.generator a.degree u,
          conjugate := packets a.conjugate, original := packets a.original,
          gamma := get W a.gamma, volume := get W a.volume}

def admissible :=
  le one a.degree ⋏ integers a.generator a.degree ⋏ TerminalEulerRank.test a.generator a.degree

theorem funded (u : PTm 1) (ha : Γ ⊢[PRAAx] admissible a)
    (hu : Γ ⊢[PRAAx] le (grid a L r z b) u) :
    let d := compile a L r u
    let e := prior a L b
    let D := requested a L r z b
    Γ ⊢[PRAAx] traces d.generator d.degree e.height e.gap D ⋏
      le (d.jointDemand r z e) D ⋏ ready d.generator (pool a.generator a.degree L u) d.degree D e.entries := by
  unfold admissible at ha
  ipra_rcases ha as ⟨hm,int,rank⟩
  have hd : Γ ⊢[PRAAx] le one (requested a L r z b) := Common.one_le_succ _
  have t := generator a.generator a.degree _ u hm int rank hd (le_trans (le_add_right _ _) hu)
  exact .andI t (.andI (le_succ_self (a.jointDemand r z (prior a L b)))
    (pool_ready _ _ L _ u _ hm int rank hd hu (le_refl _)))

#print axioms funded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
