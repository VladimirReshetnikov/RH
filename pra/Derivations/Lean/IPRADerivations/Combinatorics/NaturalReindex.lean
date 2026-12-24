import IPRADerivations.Combinatorics.SignedReindex

/-! # Reindex a finite natural sum with separate parameters for both summands and the map -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.FiniteRetraction

open_ipra
open private mapped mapped_at mapped_sum from IPRADerivations.Combinatorics.SignedReindex

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q : PTm 2} {N z : PTm n}

theorem natural_sum (F G : PTm 2) (x y : PTm n)
    (h : Γ ⊢[PRAAx] embeds p q N N z)
    (a : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 F (var 0) (Syn.shift x) ≐ inst2 G (inst2 p (var 0) (Syn.shift z)) (Syn.shift y))) :
    Γ ⊢[PRAAx] ap2 (sumF F) N x ≐ ap2 (sumF G) N y := by
  refine (sum_congr_bounded F (mapped G p) x (pairT z y) N ?_).eqTrans (mapped_sum G y h)
  ipra_enter [hi]
  exact (a.allOpen.wk.impE hi).eqTrans (mapped_at G p _ _ _).eqSymm

#print axioms natural_sum

end LeanProofs.IPRA.Combinatorics.FiniteRetraction
