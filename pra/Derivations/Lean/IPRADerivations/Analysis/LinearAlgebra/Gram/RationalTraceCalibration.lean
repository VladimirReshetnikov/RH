import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceProgram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentSelection

/-! # Positive dimensions of a trace comparison under the row binder -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open MomentParameters (rowValues scan_diagonal)
open RationalMatrixFamilies.PairScan (parameters)

namespace TraceProgram

variable {n : ℕ} {Γ : List (Fm PTm n)} {s : MomentParameters n} {H : PTm n}

def positive (r : PairRow n) := le one r.f ⋏ le one r.M ⋏ le one r.N

theorem positive_of_calibrated {r : PairRow n} (h : Γ ⊢[PRAAx] s.ready H)
    (cal : Γ ⊢[PRAAx] s.calibrated r) : Γ ⊢[PRAAx] positive r := by
  have clocks := h.andE₂.andE₂.andE₁
  have arith := clocks.andE₁
  have par := clocks.andE₂.andE₁
  have hn := le_trans Common.one_le_two arith.andE₁.andE₂.andE₂.andE₂.andE₂.andE₁
  have hm := le_trans (pw_one_le (le_trans Common.one_le_two par.andE₁) _)
    par.andE₂.andE₂.andE₂.andE₁
  unfold MomentParameters.calibrated at cal
  ipra_rcases cal as ⟨_,hf,hl,hN⟩
  exact .andI (le_congr (.eqRefl _) hf.eqSymm par.andE₂.andE₂.andE₁)
    (.andI (le_congr (.eqRefl _) hl.eqSymm hm) (le_congr (.eqRefl _) hN.eqSymm hn))

theorem positive_row (p : TraceProgram 2) (c : Cut 2) (K : PTm 2)
    (J M B z y v cfg x : PTm n) (h : Γ ⊢[PRAAx] s.ready H) :
    let a := parameters M B H s.m z y v cfg (rowValues s.k s.f s.level s.N x)
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      positive ((p.raw c K).read (var 0) (Syn.shift a))) := by
  intro a
  refine .allI (.impI ?_)
  have data := (scan_diagonal (Γ := Γ) s c K (p.raw c K) J M B H z y v cfg x).allOpen.wk.impE Prf.hyp0
  rw [fill_raw] at data
  exact positive_of_calibrated (MomentParameters.shift_ready h).wk data.andE₁

#print axioms positive_of_calibrated
#print axioms positive_row

end TraceProgram

end LeanProofs.IPRA.Analysis.PairedDiscriminants
