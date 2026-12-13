import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleLocal

/-! Choose both grids after constructing the corrected matrix.
Use one precision parameter for the archimedean estimates and
the exceptional-prime readings. The latter apply to the normalized
modulus of the fixed field. -/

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

open TerminalLocalHeight (Budget)
open TerminalLatticeSource (normalized_input)
open QuarticTaylorBudgets (strictBinaryLength)

variable (a : Data 1) (L r : PTm 1) (z : Rates) (b : Margins)
variable (s : SourceData) (P τ h k : PTm 1) (g w : PTm 2)

def charges :=
  le (strictBinaryLength s.base*s.baseLogDen) (num 3*s.baseLogNum) ⋏
  le h (two*k) ⋏ le s.far s.exceptionPrime ⋏ le one s.lifts ⋏ le one (TerminalSourceGain.scale s)

theorem places (u : PTm 1) (ha : Γ ⊢[PRAAx] admissible a)
    (hc : Γ ⊢[PRAAx] charges s h k)
    (hu : Γ ⊢[PRAAx] le (probeCost s P τ h k r (fixed a L r) g w) u)
    (p : Γ ⊢[PRAAx] probes s P τ h k r (fixed a L r) g w u) :
    Γ ⊢[PRAAx] (localProducer s P τ h k r (fixed a L r) g w).localTests r s := by
  unfold admissible at ha
  ipra_rcases ha as ⟨hm,int,rank⟩
  have f := normalized_input _ _ hm int rank
  unfold charges at hc
  ipra_rcases hc as ⟨d,l,t,v,x⟩
  have c := TerminalIndexEffective.bound s P τ h k d l t v x
  exact local_checks s P τ h k r (fixed a L r) g w u hm f.andE₂.andE₁ f.andE₂.andE₂ c hu p

def jointGrid := grid a L r z b + probeCost s P τ h k r (fixed a L r) g w

theorem joint_sizes (B : Budget) (M : PTm 1)
    (ha : Γ ⊢[PRAAx] admissible a) (d : Γ ⊢[PRAAx] dimensions a r z)
    (hc : Γ ⊢[PRAAx] charges s h k) (hM : Γ ⊢[PRAAx] le one M)
    (rank : Γ ⊢[PRAAx] (fixed a L r).full r)
    (pay : Γ ⊢[PRAAx] (localProducer s P τ h k r (fixed a L r) g w).affordable r B M z)
    (e : Γ ⊢[PRAAx] estimates a L r z b (jointGrid a L r z b s P τ h k g w))
    (p : Γ ⊢[PRAAx] probes s P τ h k r (fixed a L r) g w (jointGrid a L r z b s P τ h k g w)) :
    Γ ⊢[PRAAx] ((localProducer s P τ h k r (fixed a L r) g w).data r s B M).sizes r := by
  let c := localInput s P τ h k r (fixed a L r) g w
  have q := places a L r s P τ h k g w _ ha hc (le_add_left _ _) p
  exact fixed_sizes a L r z b _ c s B M ha d (le_add_right _ _) e hM rank pay q

#print axioms places
#print axioms joint_sizes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
