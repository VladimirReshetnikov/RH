import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslatedRank
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalInvariantPairing

/-! # Transport a translate rank budget between enumerations

Only preservation of the first element is needed in addition to
the bounded permutation laws. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalTranslatedRank

open_ipra
open RationalSignedPairing (squares moved moved_at)
open RationalPermutationSum (reindexes permutes sum_eq)
open RationalArithmetic (subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalDivision (rationalEq_trans rationalEq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q f : PTm 2} {m u x a : PTm n}

theorem moved_squares (f : PTm 2) (x : PTm n) (h : Γ ⊢[PRAAx] permutes p q m u) :
    Γ ⊢[PRAAx] squares (moved p f) m (pairT u x) ≐ squares f m x := by
  refine (sum_eq h ?_).eqSymm
  unfold reindexes
  ipra_enter [_hi] using [subst_inst2]
  unfold inst2
  rw [subst_multiply,subst_multiply]
  exact multiply_congr (moved_at _ _ _ _ _).eqSymm (moved_at _ _ _ _ _).eqSymm

theorem moved_budget (h : Γ ⊢[PRAAx] permutes p q m u) (e : Γ ⊢[PRAAx] inst2 p zero u ≐ zero)
    (b : Γ ⊢[PRAAx] budget f m x a) :
    Γ ⊢[PRAAx] budget (moved p f) m (pairT u x) a :=
  .andI (rationalEq_trans (rationalEq_of_eq ((moved_at _ _ _ _ _).eqTrans (congrInst2 _ e (.eqRefl _)))) b.andE₁)
    (RationalArgmin.rationalLE_congr (moved_squares _ _ h).eqSymm (.eqRefl _) b.andE₂)

#print axioms moved_budget

end LeanProofs.IPRA.Analysis.RationalTranslatedRank
