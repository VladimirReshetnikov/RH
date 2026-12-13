import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleExact

/-! Identify the actual modulus and scalar multipliers used
by the corrected determinant. The same grid certifies the three
norm estimates and the exact identities. -/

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

open TerminalLatticeCyclic (normalized)
open TerminalGeneratorProducer (Local)
open TerminalLocalHeight (Budget)
open TerminalOriginalPrimeExponent (SourceData)

variable (a : Data 1) (L r : PTm 1) (z : Rates) (b : Margins)

theorem identify (u : PTm 1) (ha : Γ ⊢[PRAAx] admissible a)
    (hu : Γ ⊢[PRAAx] le (grid a L r z b) u) :
    let f := (compile a L r u).field r
    Γ ⊢[PRAAx] f.modulus ≐ normalized a.generator a.degree ⋏
      f.gamma ≐ normalized (polynomial L a.gamma) a.degree ⋏
      f.volume ≐ normalized (polynomial L a.volume) a.degree := by
  unfold admissible at ha
  ipra_rcases ha as ⟨hm,int,rank⟩
  have id := exact_at (Γ := Γ) a.generator a.degree L (requested a L r z b) u
  have g := id a.gamma hm int rank hu
  have v := id a.volume hm int rank hu
  exact .andI g.andE₁ (.andI g.andE₂ v.andE₂)

theorem sizes (u : PTm 1) (c : Local) (s : SourceData) (B : Budget) (M : PTm 1)
    (ha : Γ ⊢[PRAAx] admissible a) (h : Γ ⊢[PRAAx] dimensions a r z)
    (hu : Γ ⊢[PRAAx] le (grid a L r z b) u)
    (e : Γ ⊢[PRAAx] estimates a L r z b u) (hM : Γ ⊢[PRAAx] le one M)
    (rank : Γ ⊢[PRAAx] ((compile a L r u).field r).full r)
    (pay : Γ ⊢[PRAAx] ((compile a L r u).producer r c).affordable r B M z)
    (places : Γ ⊢[PRAAx] ((compile a L r u).producer r c).localTests r s) :
    Γ ⊢[PRAAx] (((compile a L r u).producer r c).data r s B M).sizes r :=
  (compile a L r u).sizes_from_traces r z (prior a L b) (requested a L r z b) c s B M
    (observations a L r z b u ha h hu e) hM rank pay places

#print axioms identify
#print axioms sizes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
