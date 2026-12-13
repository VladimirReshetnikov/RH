import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceLinearColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceEulerRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainPrice

/-! Use the arithmetic Hankel program to choose the basis.
The probe mesh can be made finer after the local data and
their prime cutoff have been fixed. -/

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

open TerminalOriginalPrimeExponent (SourceData)
open TerminalGeneratorProducer (Local)
open TerminalIndexSplit (pivotChoice clock observationProgram arithmeticTable readingBudget
  linearNeeded linear_readings finite_short short_columns)
open TerminalIndexEffective (allPrimes)
open TerminalIndexTable (table)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainPrice (at_variable)

variable (s : SourceData) (P τ h k r : PTm 1) (f : TerminalCorrectedGram.Data 1) (g w : PTm 2)

def localInput : Local :=
  ⟨P,pivotChoice s P τ h r f g w (clock f (observationProgram f (arithmeticTable f))),
    table s P (τ*k),ZB.ofNat g,ZB.ofNat w⟩

def localProducer : TerminalCorrectedProducer.Input :=
  let c := localInput s P τ h k r f g w
  ⟨f,c.power,c.basis,c.index,c.gamma,c.volume⟩

def cutoff := ((localProducer s P τ h k r f g w).chart r).extent s

def probeCost := readingBudget s τ h r f (cutoff s P τ h k r f g w) (var 0 : PTm 1)

def probes (u : PTm 1) := linearNeeded s P τ h r f g w (cutoff s P τ h k r f g w) (var 0) u

theorem local_checks (u : PTm 1) (hm : Γ ⊢[PRAAx] le one f.degree)
    (int : Γ ⊢[PRAAx] integers f.modulus f.degree)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test f.modulus f.degree)
    (cap : Γ ⊢[PRAAx] allPrimes s P τ h k)
    (hu : Γ ⊢[PRAAx] le (probeCost s P τ h k r f g w) u)
    (b : Γ ⊢[PRAAx] probes s P τ h k r f g w u) :
    Γ ⊢[PRAAx] (localProducer s P τ h k r f g w).localTests r s := by
  let N := cutoff s P τ h k r f g w
  have data : Γ ⊢[PRAAx] le one (scalarAt f.degree (var 0)) ⋏
      integers (scalarAt f.modulus (var 0)) (scalarAt f.degree (var 0)) ⋏
      TerminalEulerRank.test (scalarAt f.modulus (var 0)) (scalarAt f.degree (var 0)) := by
    simp only [at_variable]
    exact .andI hm (.andI int rank)
  ipra_rcases data as ⟨m,i,e⟩
  have q := linear_readings s P τ h r f g w N (var 0) u m i e hu b
  have t := finite_short s P τ h r f g w N (var 0) u m i e hu q
  have c := short_columns s P τ h r f g w N (var 0) m i e t
  exact TerminalEffectiveColumns.checked _ _ _ _ _ _ _ _ _ _ _ _ _ cap c

#print axioms local_checks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
