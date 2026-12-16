import IPRADerivations.Combinatorics.WeightedTests.SpreadWeightedFibers
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueCount

/-! # Bounding a selected total by a sum over fibers

If each selected output weight is bounded by the mass of its input
fiber, the whole selected total is bounded by the input weight sum. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (total restrict_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dominatesPortion (out W U g : PTm 2) (N M z x y u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    le (inst2 g (var 0) (Syn.shift u) * inst2 U (var 0) (Syn.shift y))
      (mass out W (Syn.shift N) (var 0) (Syn.shift z) (Syn.shift x)))

ipra_subst dominatesPortion [Syn.subst_shift,Syn.shift_subst]

variable {out W U g : PTm 2} {N M z x y u j : PTm n}

theorem dominatesPortion_at (dom : Γ ⊢[PRAAx] dominatesPortion out W U g N M z x y u)
    (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] le (inst2 g j u * inst2 U j y) (mass out W N j z x) := by
  ipra_elim dom at j with [hj] using [dominatesPortion,subst_mass]

theorem portion_le_sum (dom : Γ ⊢[PRAAx] dominatesPortion out W U g N M z x y u)
    (cover : Γ ⊢[PRAAx] covers out N M z) :
    Γ ⊢[PRAAx] le (total U g M y u) (ap2 (sumF W) N x) := by
  refine le_congr (.eqRefl _) (partition out W N M z x cover) ?_
  unfold total
  ipra_sum_lin on M [hj]
  exact le_congr (restrict_at U g _ _ _).eqSymm (body_at out W _ _ _ _).eqSymm
    (dom.allOpen.wk.impE hj)

#print axioms dominatesPortion_at
#print axioms portion_le_sum

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
