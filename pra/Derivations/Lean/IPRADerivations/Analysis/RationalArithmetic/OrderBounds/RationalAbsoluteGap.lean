import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalL1
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalTraceBounds
import IPRADerivations.Core.InductTactics

/-! # Absolute differences from two one-sided comparisons -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAbsoluteProduct

open_ipra
open LeanProofs.IPRA.IntOrder (zabs zle_refl)
open GaussianRationalL1 (scalarAbs scalar_abs_represents)
open RationalAlgebra (add_commutative add_congr negative_add negative_involution)
open RationalArgmin (denominator_positive rationalLE rationalLE_congr transitive)
open RationalArithmetic (add negative negative_value order_of_representations)
open RationalDivision (subtract add_recode_right)
open RationalEnergyComparison (subtract_le)
open RationalRepresentations (represents_self scalar_congr)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem abs_cases (u : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (zabs u)) u ⋎ ZT.eq (ZT.ofNat (zabs u)) (-u) := by
  ipra_cases (le_total u.neg u.pos) as [p,q]
  · refine .orI₁ ?_
    change _ ⊢[PRAAx] zabs u + u.neg ≐ u.pos + zero
    have e : _ ⊢[PRAAx] monus u.neg u.pos ≐ zero := p
    ipra_lc [zabs,Common.ad] natEq e - natEq (eq_add_of_le p)
  · refine .orI₂ ?_
    change _ ⊢[PRAAx] zabs u + u.pos ≐ u.neg + zero
    have e : _ ⊢[PRAAx] monus u.pos u.neg ≐ zero := q
    ipra_lc [zabs,Common.ad] natEq e - natEq (eq_add_of_le q)

theorem abs_le_of_bounds {x e : PTm n}
    (p : Γ ⊢[PRAAx] rationalLE x e) (q : Γ ⊢[PRAAx] rationalLE (negative x) e) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs x) e := by
  have d := denominator_positive (Γ := Γ) x
  have rep := scalar_abs_represents x _ _ (represents_self (Γ := Γ) x)
  ipra_cases (abs_cases (numeratorOf x)) as [pos,rev] with [d,rep,p,q]
  · exact transitive (order_of_representations _ _ _ _ _ _
      (scalar_congr (.eqRefl _) pos (.eqRefl _) rep) (represents_self x) d d (zle_refl _)) p
  · exact transitive (order_of_representations _ _ _ _ _ _
      (scalar_congr (.eqRefl _) rev (.eqRefl _) rep) (negative_value x) d d (zle_refl _)) q

theorem abs_sub_le {a b e : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE a (add b e)) (g : Γ ⊢[PRAAx] rationalLE b (add a e)) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract a b)) e := by
  have flip : Γ ⊢[PRAAx] negative (subtract a b) ≐ subtract b a :=
    ipra_chain [negative_add a (negative b), add_congr (.eqRefl _) (negative_involution b),
      add_recode_right _ _, add_commutative _ _]
  exact abs_le_of_bounds (subtract_le h)
    (rationalLE_congr flip.eqSymm (.eqRefl _) (subtract_le g))

#print axioms abs_le_of_bounds
#print axioms abs_sub_le

end LeanProofs.IPRA.Analysis.RationalAbsoluteProduct
