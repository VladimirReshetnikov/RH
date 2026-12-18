import IPRADerivations.Combinatorics.WeightedTests.FiberMassBound

/-! # Empty inputs to a labelled sum

Both the cover and every nonnegative mass bound hold even when
the set of labels is also empty. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers subst_covers)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N : PTm n}

theorem empty_fibers (tag W : PTm 2) (J z x a : PTm n) (h : Γ ⊢[PRAAx] N ≐ zero) :
    Γ ⊢[PRAAx] covers tag N J z ⋏ massBound tag W N J z x a := by
  ipra_rw [h] using [subst_covers,subst_massBound]
  refine .andI ?_ ?_
  · unfold covers
    ipra_enter [hi]
    exact lt_zero_absurd _ hi
  · unfold massBound
    ipra_enter [_hj]
    exact le_congr (sum_zero _ _).eqSymm (.eqRefl _) (zero_le _)

#print axioms empty_fibers

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
