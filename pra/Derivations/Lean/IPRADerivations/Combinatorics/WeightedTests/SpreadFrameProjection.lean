import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameDecoder

/-! # Project reciprocal weights using bounded, separating frame indices

The exponent in the frame count depends on the projected label. We
transfer it from the source row before invoking the computed decoder. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9100

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

namespace FrameCode

variable {n : ℕ} {Γ : List (Fm PTm n)} {C : FrameCode}
variable {N M x y i j h R U b r f : PTm n}
variable {tag d : PTm 2} {S : Reference}

def valid (C : FrameCode) (S : Reference) (tag d : PTm 2) (N M x y R r b f : PTm n) :=
  projects tag d C.project S.label S.divisor N M x y ⋏
  C.ranges tag N x R b r f ⋏ C.separates N x

ipra_subst valid [subst_projects,subst_ranges,subst_separates]

theorem fiber (pr : Γ ⊢[PRAAx] projects tag d C.project S.label S.divisor N M x y)
    (ran : Γ ⊢[PRAAx] C.ranges tag N x R b r f) (sep : Γ ⊢[PRAAx] C.separates N x)
    (same : Γ ⊢[PRAAx] inst2 S.label h y ≐ j) :
    Γ ⊢[PRAAx] addresses C.project C.decoder N x (pairT N x) R (pw b (frameExponent r j f)) h := by
  unfold addresses
  ipra_enter [hi,e] with [pr,ran,sep,same] using
    [subst_projects,subst_ranges,subst_separates,subst_address,subst_pairT,frameExponent]
  have label := ((projects_at pr hi).andE₂.andE₁.eqTrans (congrInst2 S.label e (.eqRefl _))).eqTrans same
  have size := fits_at ran hi
  ipra_rw [label] at size using [subst_fits,frameExponent]
  exact address_of_fits sep hi e size

theorem projection (ok : Γ ⊢[PRAAx] C.valid S tag d N M x y R r b f) :
    Γ ⊢[PRAAx] S.projection tag d C.project C.decoder N M x y (pairT N x) R r b f := by
  unfold valid at ok
  ipra_rcases ok as ⟨pr,ran,sep⟩
  refine .andI pr ?_
  ipra_enter [_hj] with [pr,ran,sep] using [subst_projects,subst_ranges,subst_separates,
    subst_triples,subst_pairT,frameExponent]
  unfold triples
  ipra_enter [_hh,same] with [pr,ran,sep] using [subst_projects,subst_ranges,subst_separates,
    subst_addresses,subst_pairT,frameExponent]
  exact fiber pr ran sep same

#print axioms fiber
#print axioms projection

end FrameCode
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
