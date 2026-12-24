import IPRADerivations.Analysis.LinearAlgebra.Local.RationalApproximationKey

/-! # Two rounded multiples with the same correction key

Apply finite pigeonhole to the first Q^d + 1 multiples, including
zero. Their indices are explicit terms and their gap is positive. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalColumnApproximation

open_ipra
open LeanProofs.IPRA.Pigeonhole (phpI phpJ pigeonhole)
open RationalLatticeBox (rectKey)

variable {n : ℕ} {Γ : List (Fm PTm n)} {V d J Q : PTm n}

def first (V d J Q : PTm n) := phpI key (pw Q d) (args V d J Q)
def second (V d J Q : PTm n) := phpJ key (pw Q d) (args V d J Q)

ipra_subst first [phpI,Pigeonhole.firstMatch,phpJ,Search.mu,subst_ap2,subst_pairT,subst_args]
ipra_subst second [phpJ,Search.mu,subst_ap2,subst_args]

theorem collision (V d J : PTm n) (hq : Γ ⊢[PRAAx] le one Q) :
    let i := first V d J Q
    let j := second V d J Q
    Γ ⊢[PRAAx] lt i j ⋏ le j (pw Q d) ⋏
      (rectKey (adjust V d J j) d one Q ≐ rectKey (adjust V d J i) d one Q) := by
  intro i j
  ipra_rcases pigeonhole (key_range V d J hq) as ⟨hi,hj,e⟩
  exact .andI hi (.andI hj ((key_at V d J Q j).eqSymm.eqTrans
    (e.eqSymm.eqTrans (key_at V d J Q i))))

#print axioms collision

end LeanProofs.IPRA.Analysis.RationalColumnApproximation
