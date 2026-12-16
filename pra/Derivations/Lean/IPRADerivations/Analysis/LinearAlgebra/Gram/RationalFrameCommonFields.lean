import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameComparisonTable

/-! # Compare two lifts with a common reference -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn.FrameChoice

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {C : Motion} {F : RationalBlockRank.KernelFamily}
variable {x y z : PTm n}

theorem shared_via (l : Γ ⊢[PRAAx] OrbitMap.shared C F x z)
    (r : Γ ⊢[PRAAx] OrbitMap.shared C F y z) :
    Γ ⊢[PRAAx] OrbitMap.shared C F x y := by
  unfold OrbitMap.shared at l r
  ipra_rcases l as ⟨dl,bl,gl,ml,rl,tl,wl⟩
  ipra_rcases r as ⟨dr,br,gr,mr,rr,tr,wr⟩
  exact .andI (dr.eqSymm.eqTrans dl) (.andI (br.eqSymm.eqTrans bl)
    (.andI (gr.eqSymm.eqTrans gl) (.andI (mr.eqSymm.eqTrans ml)
      (.andI (rr.eqSymm.eqTrans rl) (.andI (tr.eqSymm.eqTrans tl) (wr.eqSymm.eqTrans wl))))))

#print axioms shared_via

end LeanProofs.IPRA.Analysis.RationalSplitColumn.FrameChoice
