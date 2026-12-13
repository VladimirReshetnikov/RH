import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePlan

/-! The numerical tests left to the producer are bounds on
the two reference matrices and the two scalar multipliers. The
root solver supplies the generator and all the mixed trace tests. -/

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

variable (a : Data 1) (L r : PTm 1) (z : Rates) (b : Margins)

def side (d : Data 1) (P : PTm 1) :=
  bounds d.filling P d.degree d.classes d.rows d.coordinates d.columns d.group d.support
    r b.selected b.short

def scalar (P m U V S T : PTm 1) :=
  caps P m U V ⋏ le one V ⋏ lt (U*T) (S*V)

def estimates (u : PTm 1) :=
  let d := compile a L r u
  TerminalGeneratorFilling.filling a.filling a.rows a.coordinates b.filling ⋏
  strict b.selected z.selectedCap ⋏ strict b.short z.shortCap ⋏
  side r b d d.conjugate ⋏ side r b d d.original ⋏
  scalar d.gamma a.degree b.gammaNum b.gammaDen z.gammaNum z.gammaDen ⋏
  scalar d.volume a.degree b.volumeNum b.volumeDen z.volumeNum z.volumeDen

def dimensions :=
  le one a.rows ⋏ le one a.classes ⋏ le one a.support ⋏ le r a.columns ⋏ z.positive

theorem observations (u : PTm 1) (ha : Γ ⊢[PRAAx] admissible a)
    (h : Γ ⊢[PRAAx] dimensions a r z) (hu : Γ ⊢[PRAAx] le (grid a L r z b) u)
    (e : Γ ⊢[PRAAx] estimates a L r z b u) :
    Γ ⊢[PRAAx] (compile a L r u).observations r z (prior a L b) (requested a L r z b) := by
  have f := funded a L r z b u ha hu
  dsimp only at f
  ipra_rcases f as ⟨t,p,w⟩
  unfold dimensions at h
  ipra_rcases h as ⟨hb,hc,hX,hr,pos⟩
  unfold estimates at e
  dsimp only at e
  ipra_rcases e as ⟨fill,sel,short,left,right,g,v⟩
  have packet := family_sources _ _ _ _ _ a.conjugate a.classes a.coordinates a.columns
    a.group a.support r w
  have other := family_sources _ _ _ _ _ a.original a.classes a.coordinates a.columns
    a.group a.support r w
  have gamma := from_pool (i := a.gamma) w (.eqRefl _)
  have volume := from_pool (i := a.volume) w (.eqRefl _)
  refine .andI ha.andE₁ (.andI hb (.andI hc (.andI hX (.andI hr (.andI pos (.andI t (.andI p ?_)))))))
  exact .andI fill (.andI sel (.andI short (.andI (.andI packet left)
    (.andI (.andI other right) (.andI (.andI gamma g) (.andI volume v))))))

theorem norms (ha : Γ ⊢[PRAAx] admissible a) (h : Γ ⊢[PRAAx] dimensions a r z)
    (e : Γ ⊢[PRAAx] estimates a L r z b (grid a L r z b)) :
    Γ ⊢[PRAAx] ((compile a L r (grid a L r z b)).field r).norms r z :=
  (compile a L r _).norms_of_traces r z _ _ (observations a L r z b _ ha h (le_refl _) e)

#print axioms observations
#print axioms norms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
