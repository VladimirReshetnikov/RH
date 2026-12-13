import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDomainFactors

/-! A single exact evaluation of the reduced Gram determinant
and entries from the original multiplier lists suffice. A
zero auxiliary exponent requires no gamma witness. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open GaussianRationalHorner (evaluate qzero)
open RationalMonicScalarRemainderSpecialization (scalarRows)

variable {Γ : List (Fm PTm 1)}

variable (a : Data 1) (L r : PTm 1)

def evidence (x i j : PTm 1) :=
  neg (evaluate (scalarRows (fixed a L r).D a.degree) x ≐ qzero) ⋏
  (monus a.columns r ≐ zero ⋎ witness (polynomial L a.gamma) a.degree i) ⋏
  witness (polynomial L a.volume) a.degree j

theorem factors (x i j : PTm 1) (h : Γ ⊢[PRAAx] evidence a L r x i j) :
    Γ ⊢[PRAAx] (fixed a L r).factorsLive r := by
  unfold evidence at h
  ipra_rcases h as ⟨d,g,v⟩
  refine .andI (value_detects _ _ _ d) (.andI ?_ (coefficient_detects _ _ _ v))
  ipra_cases g as [e,w]
  · exact .orI₁ e
  · exact .orI₂ (coefficient_detects _ _ _ w)

theorem ranks_of_value (x i j : PTm 1) (h : Γ ⊢[PRAAx] fieldInput a L r)
    (e : Γ ⊢[PRAAx] evidence a L r x i j) :
    Γ ⊢[PRAAx] admissible a ⋏ (fixed a L r).full r := by
  let f := fixed a L r
  have hm := h.andE₁
  have d := h.andE₂.andE₂.andE₁
  have live := f.live_of_factors r hm d (factors a L r x i j e)
  exact .andI (source_of_field a L r h) (f.full_of_domain r hm d live)

#print axioms factors
#print axioms ranks_of_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
