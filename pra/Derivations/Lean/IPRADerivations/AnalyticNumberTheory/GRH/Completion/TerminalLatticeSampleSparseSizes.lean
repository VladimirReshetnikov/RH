import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSparsePrimes

/-! The numerical inequalities for the reference matrices,
multipliers and sparse prime probes now use the same list of
roots. The size theorem has no local trace hypotheses. -/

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
open TerminalIndexSplit (finite_short short_columns)
open TerminalGainPrice (at_variable)
open TerminalLocalHeight (Budget)
open TerminalLatticeSource (normalized_input)
open private observed_eq from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleShared

variable (a : Data 1) (L r : PTm 1) (z : Rates) (b : Margins)
variable (s : SourceData) (P τ h k : PTm 1) (g w : PTm 2)

def sparse (u : PTm 1) :=
  let f := fixed a L r
  sparsePrimes s P τ h r f g w (cutoff s P τ h k r f g w) (observed a.generator a.degree u) (var 0)

private theorem replace_list (f : TerminalCorrectedGram.Data 1) (N X Y : PTm 1)
    (e : Γ ⊢[PRAAx] X ≐ Y) (p : Γ ⊢[PRAAx] sparsePrimes s P τ h r f g w N X (var 0)) :
    Γ ⊢[PRAAx] sparsePrimes s P τ h r f g w N Y (var 0) := by
  unfold sparsePrimes
  ipra_enter [hi,hp,bad] with [e]
  have b := ((p.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  ipra_rw [e.eqSymm]
  exact b

theorem sparse_places (u : PTm 1) (ha : Γ ⊢[PRAAx] prepared a)
    (hc : Γ ⊢[PRAAx] charges s h k)
    (hu : Γ ⊢[PRAAx] le (probeCost s P τ h k r (fixed a L r) g w) u)
    (p : Γ ⊢[PRAAx] sparse a L r s P τ h k g w u) :
    Γ ⊢[PRAAx] (localProducer s P τ h k r (fixed a L r) g w).localTests r s := by
  let f := fixed a L r
  let N := cutoff s P τ h k r f g w
  have data : Γ ⊢[PRAAx] le one f.degree ⋏ integers f.modulus f.degree ⋏ TerminalEulerRank.test f.modulus f.degree :=
    normalized_input _ _ ha.andE₁.andE₁ ha.andE₁.andE₂.andE₁ ha.andE₁.andE₂.andE₂
  ipra_rcases data as ⟨m,i,e⟩
  unfold charges at hc
  ipra_rcases hc as ⟨d,l,t,v,x⟩
  have cap := TerminalIndexEffective.bound s P τ h k d l t v x
  have b : Γ ⊢[PRAAx] sparsePrimes s P τ h r f g w N (observed f.modulus f.degree u) (var 0) := by
    have aeq : Γ ⊢[PRAAx] observed a.generator a.degree u ≐ observed f.modulus f.degree u := observed_eq u ha.andE₂
    exact replace_list r s P τ h g w f N _ _ aeq p
  have q := sparse_readings (Γ := Γ) s P τ h r f g w N (var 0) u
  have tests := finite_short (Γ := Γ) s P τ h r f g w N (var 0) u
  have cols := short_columns (Γ := Γ) s P τ h r f g w N (var 0)
  simp only [at_variable] at q tests cols
  exact TerminalEffectiveColumns.checked _ _ _ _ _ _ _ _ _ _ _ _ _ cap
    (cols m i e (tests m i e hu (q m i e hu b)))

theorem sparse_sizes (B : Budget) (M : PTm 1)
    (ha : Γ ⊢[PRAAx] prepared a) (d : Γ ⊢[PRAAx] dimensions a r z)
    (hc : Γ ⊢[PRAAx] charges s h k) (hM : Γ ⊢[PRAAx] le one M)
    (rank : Γ ⊢[PRAAx] (fixed a L r).full r)
    (pay : Γ ⊢[PRAAx] (localProducer s P τ h k r (fixed a L r) g w).affordable r B M z)
    (e : Γ ⊢[PRAAx] estimates a L r z b (jointGrid a L r z b s P τ h k g w))
    (p : Γ ⊢[PRAAx] sparse a L r s P τ h k g w (jointGrid a L r z b s P τ h k g w)) :
    Γ ⊢[PRAAx] ((localProducer s P τ h k r (fixed a L r) g w).data r s B M).sizes r := by
  let c := localInput s P τ h k r (fixed a L r) g w
  have q := sparse_places a L r s P τ h k g w _ ha hc (le_add_left _ _) p
  exact fixed_sizes a L r z b _ c s B M ha.andE₁ d (le_add_right _ _) e hM rank pay q

#print axioms sparse_places
#print axioms sparse_sizes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
