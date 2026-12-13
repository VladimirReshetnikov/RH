import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceVectorColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleJoint

/-! On the vector route the only root grid is the one required
by the archimedean estimates. The charged local relation uses the
fixed algebraic determinant and makes no numerical requests. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalIndexSplit (vectorNeeded vector_columns)
open TerminalLatticeSource (integers normalized_input)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalLocalHeight (Budget)
open TerminalGramProducer (Rates)
open TerminalTraceGram (Data)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalGainPrice (at_variable)

variable {Γ : List (Fm PTm 1)}
variable (a : Data 1) (L r : PTm 1) (z : Rates) (b : Margins)
variable (s : SourceData) (P τ h k : PTm 1) (g w : PTm 2)

def vectors :=
  let f := fixed a L r
  vectorNeeded s P τ h r f g w (cutoff s P τ h k r f g w) (var 0)

theorem vector_places (ha : Γ ⊢[PRAAx] admissible a)
    (hc : Γ ⊢[PRAAx] charges s h k)
    (v : Γ ⊢[PRAAx] vectors a L r s P τ h k g w) :
    Γ ⊢[PRAAx] (localProducer s P τ h k r (fixed a L r) g w).localTests r s := by
  let f := fixed a L r
  unfold admissible at ha
  ipra_rcases ha as ⟨hm,int,rank⟩
  have data : Γ ⊢[PRAAx] le one (scalarAt f.degree (var 0)) ⋏
      integers (scalarAt f.modulus (var 0)) (scalarAt f.degree (var 0)) ⋏
      TerminalEulerRank.test (scalarAt f.modulus (var 0)) (scalarAt f.degree (var 0)) := by
    simp only [at_variable]
    exact normalized_input _ _ hm int rank
  ipra_rcases data as ⟨m,i,e⟩
  unfold charges at hc
  ipra_rcases hc as ⟨d,l,t,x,y⟩
  have cap := TerminalIndexEffective.bound s P τ h k d l t x y
  have cols := vector_columns s P τ h r f g w (cutoff s P τ h k r f g w) (var 0) m i e v
  exact TerminalEffectiveColumns.checked _ _ _ _ _ _ _ _ _ _ _ _ _ cap cols

theorem vector_sizes (B : Budget) (M : PTm 1)
    (ha : Γ ⊢[PRAAx] admissible a) (d : Γ ⊢[PRAAx] dimensions a r z)
    (hc : Γ ⊢[PRAAx] charges s h k) (hM : Γ ⊢[PRAAx] le one M)
    (rank : Γ ⊢[PRAAx] (fixed a L r).full r)
    (pay : Γ ⊢[PRAAx] (localProducer s P τ h k r (fixed a L r) g w).affordable r B M z)
    (e : Γ ⊢[PRAAx] estimates a L r z b (grid a L r z b))
    (v : Γ ⊢[PRAAx] vectors a L r s P τ h k g w) :
    Γ ⊢[PRAAx] ((localProducer s P τ h k r (fixed a L r) g w).data r s B M).sizes r := by
  let c := localInput s P τ h k r (fixed a L r) g w
  have q := vector_places a L r s P τ h k g w ha hc v
  exact fixed_sizes a L r z b _ c s B M ha d (le_refl _) e hM rank pay q

#print axioms vector_places
#print axioms vector_sizes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
