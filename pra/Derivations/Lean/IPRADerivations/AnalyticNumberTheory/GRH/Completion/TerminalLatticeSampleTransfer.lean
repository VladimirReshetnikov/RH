import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFixed

/-! Check the analytic reference bounds on a grid. The
determinant, rank test, local tests and final size assertion
depend only on the algebraic input. -/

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

open TerminalGeneratorProducer (Local)
open TerminalLocalHeight (Budget)
open TerminalOriginalPrimeExponent (SourceData)
open RationalMonicScalarNorm (norm)

private theorem transport_norm {F X F' X' m U V : PTm 1}
    (h : Γ ⊢[PRAAx] F ≐ F') (e : Γ ⊢[PRAAx] X ≐ X')
    (s : Γ ⊢[PRAAx] bounded (embed (norm F X m)) (pw U m) (pw V m)) :
    Γ ⊢[PRAAx] bounded (embed (norm F' X' m)) (pw U m) (pw V m) := by
  ipra_rw [h.eqSymm,e.eqSymm]
  exact s

variable (a : Data 1) (L r : PTm 1) (z : Rates) (b : Margins)

def producer (c : Local) : TerminalCorrectedProducer.Input :=
  ⟨fixed a L r,c.power,c.basis,c.index,c.gamma,c.volume⟩

theorem fixed_norms (u : PTm 1) (ha : Γ ⊢[PRAAx] admissible a)
    (h : Γ ⊢[PRAAx] dimensions a r z) (hu : Γ ⊢[PRAAx] le (grid a L r z b) u)
    (e : Γ ⊢[PRAAx] estimates a L r z b u) :
    Γ ⊢[PRAAx] (fixed a L r).norms r z := by
  have v := (compile a L r u).norms_of_traces r z _ _ (observations a L r z b u ha h hu e)
  have c := components a L r z b u ha hu
  dsimp only at c
  ipra_rcases c as ⟨f,d,g,w⟩
  exact .andI (transport_norm f d v.andE₁)
    (.andI (transport_norm f g v.andE₂.andE₁) (transport_norm f w v.andE₂.andE₂))

theorem fixed_sizes (u : PTm 1) (c : Local) (s : SourceData) (B : Budget) (M : PTm 1)
    (ha : Γ ⊢[PRAAx] admissible a) (h : Γ ⊢[PRAAx] dimensions a r z)
    (hu : Γ ⊢[PRAAx] le (grid a L r z b) u)
    (e : Γ ⊢[PRAAx] estimates a L r z b u) (hM : Γ ⊢[PRAAx] le one M)
    (rank : Γ ⊢[PRAAx] (fixed a L r).full r)
    (pay : Γ ⊢[PRAAx] (producer a L r c).affordable r B M z)
    (places : Γ ⊢[PRAAx] (producer a L r c).localTests r s) :
    Γ ⊢[PRAAx] ((producer a L r c).data r s B M).sizes r := by
  let p := producer a L r c
  have n := fixed_norms a L r z b u ha h hu e
  have pos := h.andE₂.andE₂.andE₂.andE₂
  exact p.separate r s B M _ (z.gramNum a.columns r) (z.gramDen a.columns r)
    z.gammaNum z.gammaDen z.volumeNum z.volumeDen ha.andE₁ hM
    ((fixed a L r).inverse_of_rank r ha.andE₁ rank)
    (z.gram_positive _ _ pos) pos.andE₂.andE₂.andE₁ pos.andE₂.andE₂.andE₂
    n.andE₁ n.andE₂.andE₁ n.andE₂.andE₂ pay (p.finite_of_tests r s places)

#print axioms fixed_norms
#print axioms fixed_sizes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
