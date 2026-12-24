import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.RationalAbelOrder

/-! # An Abel bound at successive prefixes of rational sums

At a nonempty prefix the potential uses the last weight already seen.
This convention requires no extra sample beyond the end of the list. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalAbel

open_ipra
open RationalArgmin (rationalEq rationalLE subst_rationalLE)
open RationalArithmetic (add multiply)
open RationalDivision (add_rationalEq_congr rationalEq_refl)
open RationalFiniteSum (sum subst_sum)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalGaussianRealPart (rational_sum_zero)
open RationalOrderLaws (rationalLE_of_rationalEq_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def prefixBound (A B P Q w : PTm 2) (k y H : PTm n) :=
  rationalLE (potential (sum A k y) (sum B k y) (sum P k y) (sum Q k y) H
    (inst2 w (pred k) y)) H

ipra_subst prefixBound [subst_rationalLE,subst_potential,subst_sum,subst_inst2]

variable {A B P Q w : PTm 2} {k y H : PTm n}

private theorem transport {a a' b b' p p' q q' t t' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b')
    (hp : Γ ⊢[PRAAx] p ≐ p') (hq : Γ ⊢[PRAAx] q ≐ q') (ht : Γ ⊢[PRAAx] t ≐ t')
    (h : Γ ⊢[PRAAx] rationalLE (potential a' b' p' q' H t') H) :
    Γ ⊢[PRAAx] rationalLE (potential a b p q H t) H :=
  RationalArgmin.rationalLE_congr (RationalAlgebra.add_congr (RationalDivision.subtract_congr ha hb)
    (RationalAlgebra.multiply_congr ht (RationalDivision.subtract_congr
      (RationalAlgebra.add_congr hq (.eqRefl H)) hp))).eqSymm (.eqRefl H) h

theorem prefix_zero (A B P Q : PTm 2)
    (hH : Γ ⊢[PRAAx] rationalLE scalarZero H)
    (hw : Γ ⊢[PRAAx] rationalLE (inst2 w zero y) scalarOne) :
    Γ ⊢[PRAAx] prefixBound A B P Q w zero y H :=
  transport (rational_sum_zero A y) (rational_sum_zero B y) (rational_sum_zero P y)
    (rational_sum_zero Q y) (congrInst2 w pred_zero (.eqRefl y)) (start hH hw)

private theorem weighted_step
    (h : Γ ⊢[PRAAx] rationalEq (inst2 A k y) (multiply (inst2 w k y) (inst2 P k y))) :
    Γ ⊢[PRAAx] sum A (succ k) y ≐ add (sum A k y) (multiply (inst2 w k y) (inst2 P k y)) :=
  (RationalFiniteSum.sum_succ A k y).eqTrans (add_rationalEq_congr (rationalEq_refl _) h)

theorem prefix_step (bound : Γ ⊢[PRAAx] prefixBound A B P Q w k y H)
    (cap : Γ ⊢[PRAAx] rationalLE (sum P k y) (add (sum Q k y) H))
    (drop : Γ ⊢[PRAAx] rationalLE (inst2 w k y) (inst2 w (pred k) y))
    (ha : Γ ⊢[PRAAx] rationalEq (inst2 A k y) (multiply (inst2 w k y) (inst2 P k y)))
    (hb : Γ ⊢[PRAAx] rationalEq (inst2 B k y) (multiply (inst2 w k y) (inst2 Q k y))) :
    Γ ⊢[PRAAx] prefixBound A B P Q w (succ k) y H := by
  refine transport (weighted_step ha) (weighted_step hb) (RationalFiniteSum.sum_succ P k y)
    (RationalFiniteSum.sum_succ Q k y) (congrInst2 w (pred_succ k) (.eqRefl y)) ?_
  exact rationalLE_of_rationalEq_left (update (sum A k y) (sum B k y) (sum P k y) (sum Q k y)
    H (inst2 w k y) (inst2 P k y) (inst2 Q k y)).eqSymm (decrease bound cap drop)

#print axioms prefix_zero
#print axioms prefix_step

end LeanProofs.IPRA.Analysis.RationalAbel
