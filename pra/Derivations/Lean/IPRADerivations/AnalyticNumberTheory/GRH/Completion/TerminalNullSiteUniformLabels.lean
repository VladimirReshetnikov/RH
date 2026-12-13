import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadSample
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearLocal

/-! The three hypotheses on the family at each site, packaged as one
bounded statement. Pointwise recovery may be used under new binders. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open SourceCoefficientReductionPivotIdentity (subst_sourceInputsValid)
open MinorAxis (setup)
open MinorSource (records active)
open SourceEvaluation (siteVectors interpolation)
open ReplayLinear (inputs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def labelled (D m s : PTm n) :=
  let f := tupleFamily D s
  (f.diagram ≐ cellDiagram f.shape f.rank f.level) ⋏ f.valid ⋏ le f.rank m
ipra_subst labelled [tupleFamily,Family.valid,subst_sourceInputsValid,subst_cellDiagram]

def labels (D m Q : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift Q) ⟶ labelled (Syn.shift D) (Syn.shift m) (var 0))
ipra_subst labels [Syn.subst_shift,Syn.shift_subst]

theorem labels_at (D m Q s : PTm n) (h : Γ ⊢[PRAAx] labels D m Q) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] labelled D m s := by
  ipra_elim h at s with [hs] using [labels,subst_labelled]

def Pointwise : Prop :=
  ∀ {n : ℕ} {Γ : List (Fm PTm n)} (a : FamilyNetwork n) (P E V G C b s d z j : PTm n),
    (Γ ⊢[PRAAx] prime a.p) → (Γ ⊢[PRAAx] lt s a.Q) → (Γ ⊢[PRAAx] le b a.N) →
    (Γ ⊢[PRAAx] setup (records a.records E V G C a.m a.Q b) a.records a.Q) →
    (Γ ⊢[PRAAx] MinorSite.valid a.records a.Q) →
    (Γ ⊢[PRAAx] canonical a s) → (Γ ⊢[PRAAx] (a.family s).valid) →
    (Γ ⊢[PRAAx] le (a.family s).rank a.m) → (Γ ⊢[PRAAx] lt j a.degree) →
    let T := records a.records E V G C a.m a.Q b
    let X := active T a.records a.Q (succ d) (visibleNat z)
    let Y := siteVectors a (succ P) T b (inputs a (succ P) b (unitInput a b) d z)
    Γ ⊢[PRAAx] qAgrees a.p (succ P) (visibleNat (entry (entry Y s) j))
      (interpolation (siteWeight a.p a.J a.spacing s) j
        (MinorLift.bound a.records (retainedBase a.records a.Q) a.degree a.Q) X a.records s)

#print axioms labels_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
