import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalProximity

/-! # One common approximation determines two rational targets

The precision depends only on the two target denominators. The two
approximants can be different codes for the same rational number. -/

set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 9400

namespace LeanProofs.IPRA.Analysis.RationalProximity

open_ipra


open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open RationalArgmin (rationalEq)
open RationalGaussianEmbedding (embed embed_equal)
open RationalNormalForm (wellFormed)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y u v : PTm n}

def separationScale (x y : PTm n) :=
  succ ((one + one) * (denominatorOf x * denominatorOf y))

theorem eq_of_common_approximation
    (hx : Γ ⊢[PRAAx] wellFormed x) (hy : Γ ⊢[PRAAx] wellFormed y)
    (h : Γ ⊢[PRAAx] rationalEq u v)
    (a : Γ ⊢[PRAAx] distanceBounded (embed x) (embed u) one (separationScale x y))
    (b : Γ ⊢[PRAAx] distanceBounded (embed y) (embed v) one (separationScale x y)) :
    Γ ⊢[PRAAx] x ≐ y := by
  have hd : Γ ⊢[PRAAx] le one (separationScale x y) := Common.one_le_succ _
  have a' := distance_congr (.eqRefl _) (embed_equal u v h) (.eqRefl _) (.eqRefl _) a
  exact unique _ _ _ _ hx hy
    (distance_triangle_same _ _ _ _ _ _ hd a' (distance_symmetric _ _ _ _ hd b))
    (le_refl _)

#print axioms eq_of_common_approximation

end LeanProofs.IPRA.Analysis.RationalProximity
