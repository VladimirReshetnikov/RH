import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalMaskedSumError
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalComplementMask
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalUniformError

/-! # Controlling a deletion by comparing only the omitted terms

The auxiliary row can be arbitrarily inaccurate on the retained set.
Bound its own loss and the cost of changing the omitted terms. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra


open GaussianEuclideanDistanceName (fraction)
open RationalAbsoluteProduct (abs_congr)
open RationalArgmin (rationalLE eq_le transitive)
open RationalDivision (subtract subtract_zero_right rationalEq_recode rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalGaussianEmbedding (scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G E H : PTm 2} {N x y T e u : PTm n}

private theorem remove_zero (v : PTm n) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq (subtract v scalarZero) v :=
  rationalEq_trans (rationalEq_of_eq (subtract_zero_right v)) (rationalEq_recode v)

theorem near.difference (b : Γ ⊢[PRAAx] near x y T) :
    Γ ⊢[PRAAx] near (subtract x y) scalarZero T :=
  transitive (eq_le (abs_congr (remove_zero (subtract x y)))) b

theorem near.of_difference (b : Γ ⊢[PRAAx] near (subtract x y) scalarZero T) :
    Γ ⊢[PRAAx] near x y T :=
  transitive (eq_le (abs_congr (rationalEq_symm (remove_zero (subtract x y))))) b

theorem selectedError.retain (ht : Γ ⊢[PRAAx] le one T)
    (bits : Γ ⊢[PRAAx] tailMask H zero N u)
    (rows : Γ ⊢[PRAAx] selectedError F G E (omittedMask H) N x y e u)
    (small : Γ ⊢[PRAAx] rationalLE (sum E N e) (fraction one (two*T)))
    (loss : Γ ⊢[PRAAx] near (sum G N y) (maskedSum G H N y u) (two*T)) :
    Γ ⊢[PRAAx] near (sum F N x) (maskedSum F H N x u) T := by
  have err := transitive (selectedError.bound rows (tailMask.complement bits)) small
  refine near.of_difference (near.join ht ?_ (near.difference loss))
  exact near.congr (tailMask.omitted F x bits).eqSymm (tailMask.omitted G y bits).eqSymm err

#print axioms near.difference
#print axioms near.of_difference
#print axioms selectedError.retain

end LeanProofs.IPRA.Analysis.RationalFiniteSum
