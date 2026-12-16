import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFramePadding

/-! # Common degree for two padded frames -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn.Padding

open_ipra
open RationalBlockRank (KernelFamily)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C : Motion} {F : KernelFamily} {P : Padding}
variable {T S N x y : PTm n}

theorem degree_at (h : Γ ⊢[PRAAx] P.checks C F T N x) :
    Γ ⊢[PRAAx] inst1 C.degree x ≐ inst1 F.degree x := by
  simp only [checks] at h
  ipra_rcases h as ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,deg⟩
  exact deg

theorem common_degree (l : Γ ⊢[PRAAx] P.checks C F T N x)
    (r : Γ ⊢[PRAAx] P.checks C F S N y) (basis : Γ ⊢[PRAAx] F.sameInput x y) :
    Γ ⊢[PRAAx] inst1 C.degree y ≐ inst1 C.degree x := by
  unfold KernelFamily.sameInput KernelFamily.atInput at basis
  ipra_rcases basis as ⟨_,_,_,_,deg⟩
  exact (degree_at r).eqTrans (deg.eqTrans (degree_at l).eqSymm)

#print axioms degree_at
#print axioms common_degree

end LeanProofs.IPRA.Analysis.RationalSplitColumn.Padding
