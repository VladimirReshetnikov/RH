import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleAlgebraic

/-! Fix the algebraic determinant before specifying rates or
a root mesh. All the data that enter its multiplication matrix
are identical to the compiled data on any sufficiently fine mesh. -/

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
open TerminalThetaRows (polynomials width)

variable (a : Data 1) (L r : PTm 1) (z : Rates) (b : Margins)

def fixedBlock (P : PTm 1) :=
  polynomials a.filling (algebraic L a.degree P a.classes a.coordinates a.columns a.group a.support r)
    (pred a.degree) a.classes a.rows a.coordinates a.columns a.group a.support

def fixed : TerminalCorrectedGram.Data 1 where
  modulus := normalized a.generator a.degree
  degree := a.degree
  left := fixedBlock a L r a.conjugate
  right := fixedBlock a L r a.original
  rowCount := a.rows*a.classes
  columnCount := a.columns
  entryDegree := width (pred a.degree)
  gamma := normalized (polynomial L a.gamma) a.degree
  volume := normalized (polynomial L a.volume) a.degree

private theorem pass {P Q : PTm 1} (h : Γ ⊢[PRAAx] P ≐ Q) :
    Γ ⊢[PRAAx] polynomials a.filling P (pred a.degree) a.classes a.rows a.coordinates a.columns a.group a.support ≐
      polynomials a.filling Q (pred a.degree) a.classes a.rows a.coordinates a.columns a.group a.support := by
  ipra_rw [h]

private theorem inputs (m h k d F F' G G' V V' X X' Y Y' : PTm 1)
    (hf : Γ ⊢[PRAAx] F ≐ F') (hg : Γ ⊢[PRAAx] G ≐ G') (hv : Γ ⊢[PRAAx] V ≐ V')
    (hx : Γ ⊢[PRAAx] X ≐ X') (hy : Γ ⊢[PRAAx] Y ≐ Y') :
    Γ ⊢[PRAAx] TerminalCrossScalar.rows F m ≐ TerminalCrossScalar.rows F' m ⋏
      TerminalCrossScalar.scalar F m (TerminalCrossGram.gram X Y d h k) k (d+d) ≐
        TerminalCrossScalar.scalar F' m (TerminalCrossGram.gram X' Y' d h k) k (d+d) ⋏
      TerminalCrossScalar.rows G m ≐ TerminalCrossScalar.rows G' m ⋏
      TerminalCrossScalar.rows V m ≐ TerminalCrossScalar.rows V' m := by
  ipra_rw [hf,hg,hv,hx,hy]
  exact .andI (.eqRefl _) (.andI (.eqRefl _) (.andI (.eqRefl _) (.eqRefl _)))

theorem block_eq (u P : PTm 1) (ha : Γ ⊢[PRAAx] admissible a)
    (hu : Γ ⊢[PRAAx] le (grid a L r z b) u) :
    let W := pool a.generator a.degree L u
    Γ ⊢[PRAAx] (compile a L r u).block
      (family W P a.classes a.coordinates a.columns a.group a.support r) r ≐ fixedBlock a L r P := by
  intro W
  unfold admissible at ha
  ipra_rcases ha as ⟨hm,int,rank⟩
  have s := faithful_pool a.generator a.degree L (requested a L r z b) u hm int rank hu
  have e := family_eq _ _ _ _ P a.classes a.coordinates a.columns a.group a.support r s
  exact pass a e

theorem components (u : PTm 1) (ha : Γ ⊢[PRAAx] admissible a)
    (hu : Γ ⊢[PRAAx] le (grid a L r z b) u) :
    let t := (compile a L r u).field r
    let f := fixed a L r
    Γ ⊢[PRAAx] t.F ≐ f.F ⋏ t.D ≐ f.D ⋏ t.G ≐ f.G ⋏ t.Z ≐ f.Z := by
  intro t f
  have ht : Γ ⊢[PRAAx] t.modulus ≐ f.modulus ⋏ t.gamma ≐ f.gamma ⋏ t.volume ≐ f.volume :=
    identify a L r z b u ha hu
  ipra_rcases ht as ⟨hm,hg,hv⟩
  have hl : Γ ⊢[PRAAx] t.left ≐ f.left := block_eq a L r z b u a.conjugate ha hu
  have hr : Γ ⊢[PRAAx] t.right ≐ f.right := block_eq a L r z b u a.original ha hu
  exact inputs a.degree (a.rows*a.classes) a.columns (width (pred a.degree)) _ _ _ _ _ _ _ _ _ _ hm hg hv hl hr

#print axioms block_eq
#print axioms components

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
