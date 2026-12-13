import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceVectorSize

/-! Use the same field input and single Gram floor with either
local test. The vector test only needs the mesh for the upper
estimates. Sparse probes share a finer list with those estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open TerminalLatticeCyclic (normalized)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGramProducer (Rates)
open TerminalLocalHeight (Budget)

variable {Γ : List (Fm PTm 1)}

variable (a : Data 1) (L r : PTm 1) (z : Rates) (b : Margins)
variable (s : SourceData) (P τ h k : PTm 1) (g w : PTm 2)

def certificate (H S u i j : PTm 1) :=
  fieldInput a L r ⋏ floorTest (fixed a L r) H S u ⋏
  (monus a.columns r ≐ zero ⋎ witness (polynomial L a.gamma) a.degree i) ⋏
  witness (polynomial L a.volume) a.degree j

theorem ranks_of_floor (H S u i j : PTm 1) (h : Γ ⊢[PRAAx] certificate a L r H S u i j) :
    Γ ⊢[PRAAx] admissible a ⋏ (fixed a L r).full r := by
  unfold certificate at h
  ipra_rcases h as ⟨field,low,gamma,volume⟩
  have nz := gram_nonzero (fixed a L r) H S u field.andE₁ low
  exact ranks_of_value a L r _ i j field (.andI nz (.andI gamma volume))

def checks :=
  (estimates a L r z b (grid a L r z b) ⋏ vectors a L r s P τ h k g w) ⋎
  (normalized a.generator a.degree ≐ a.generator ⋏
   estimates a L r z b (jointGrid a L r z b s P τ h k g w) ⋏
   sparse a L r s P τ h k g w (jointGrid a L r z b s P τ h k g w))

theorem sizes_of_floor (B : Budget) (M H S u i j : PTm 1)
    (c : Γ ⊢[PRAAx] certificate a L r H S u i j) (d : Γ ⊢[PRAAx] dimensions a r z)
    (hc : Γ ⊢[PRAAx] charges s h k) (hM : Γ ⊢[PRAAx] le one M)
    (pay : Γ ⊢[PRAAx] (localProducer s P τ h k r (fixed a L r) g w).affordable r B M z)
    (q : Γ ⊢[PRAAx] checks a L r z b s P τ h k g w) :
    Γ ⊢[PRAAx] ((localProducer s P τ h k r (fixed a L r) g w).data r s B M).sizes r := by
  have t := ranks_of_floor a L r H S u i j c
  ipra_rcases t as ⟨ha,rank⟩
  unfold checks at q
  ipra_cases q as [v,p] with [ha,rank,d,hc,hM,pay]
  · exact vector_sizes a L r z b s P τ h k g w B M ha d hc hM rank pay v.andE₁ v.andE₂
  · ipra_rcases p as ⟨same,e,tests⟩
    exact sparse_sizes a L r z b s P τ h k g w B M (.andI ha same) d hc hM rank pay e tests

#print axioms ranks_of_floor
#print axioms sizes_of_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
