import IPRADerivations.Analysis.Polynomials.RootFinding.Deflation.GaussianRationalSeparatedDeflation
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder
import IPRADerivations.Core.InductTactics

/-! A list of separated Gaussian points assigns a unique index to
each sufficiently close point. Two successive estimates can use
that index to compare their finer approximations. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.GaussianRationalSeparatedDeflation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianRationalDistanceOrder (distance_symmetric distance_triangle_same distance_radius_mono_den
  distance_congr)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem nearby (C m Q R i j : PTm n)
    (hc : Γ ⊢[PRAAx] length C ≐ m) (hq : Γ ⊢[PRAAx] le one Q)
    (hr : Γ ⊢[PRAAx] le one R) (sep : Γ ⊢[PRAAx] separation C Q)
    (late : Γ ⊢[PRAAx] lt ((one+one+one)*Q) R)
    (hj : Γ ⊢[PRAAx] lt j m)
    (u : Γ ⊢[PRAAx] distanceBounded (entry C j) (entry C i) (one+one+one) R) :
    Γ ⊢[PRAAx] le j i := by
  ipra_cases (lt_or_le i j) as [l,r] with [hc,hj,sep,hq,hr,u,late]
  · have low := GaussianRationalSeparatedDeflation.separated_at C Q i j sep (lt_congr (.eqRefl _) hc.eqSymm hj) l
    have bad := GaussianRationalLowerOrder.lower_upper_order _ one Q _ R hq hr low u
    exact le_lt_absurd _ (le_congr (one_mul _) (.eqRefl _) bad) late
  · exact r

theorem same_index {C m Q R i j : PTm n}
    (hc : Γ ⊢[PRAAx] length C ≐ m) (hq : Γ ⊢[PRAAx] le one Q)
    (hr : Γ ⊢[PRAAx] le one R) (sep : Γ ⊢[PRAAx] separation C Q)
    (late : Γ ⊢[PRAAx] lt ((one+one+one)*Q) R)
    (hj : Γ ⊢[PRAAx] lt j m) (hi : Γ ⊢[PRAAx] lt i m)
    (u : Γ ⊢[PRAAx] distanceBounded (entry C j) (entry C i) (one+one+one) R) :
    Γ ⊢[PRAAx] j ≐ i :=
  le_antisymm (nearby _ _ _ _ _ _ hc hq hr sep late hj u)
    (nearby _ _ _ _ _ _ hc hq hr sep late hi (distance_symmetric _ _ _ _ hr u))

/-- A coarse label, chosen via a common reference point, agrees with
the index furnished by a finer approximation in the same list. -/
theorem refine_label {C m Q R D i j x y : PTm n}
    (hc : Γ ⊢[PRAAx] length C ≐ m) (hq : Γ ⊢[PRAAx] le one Q)
    (sep : Γ ⊢[PRAAx] separation C Q)
    (late : Γ ⊢[PRAAx] lt ((one+one+one)*Q) R)
    (deep : Γ ⊢[PRAAx] le R D) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (a : Γ ⊢[PRAAx] distanceBounded y x one R)
    (b : Γ ⊢[PRAAx] distanceBounded y (entry C i) one R)
    (t : Γ ⊢[PRAAx] distanceBounded x (entry C j) one D) :
    Γ ⊢[PRAAx] distanceBounded x (entry C i) one D := by
  have hr := le_trans (Common.one_le_succ _) late
  have s := distance_triangle_same _ _ _ _ _ _ hr (distance_symmetric _ _ _ _ hr b) a
  have u := distance_triangle_same _ _ _ _ _ _ hr s (distance_radius_mono_den hr deep t)
  have eq := same_index hc hq hr sep late hi hj u
  exact distance_congr (.eqRefl _) (entry_congr (.eqRefl _) eq.eqSymm) (.eqRefl _) (.eqRefl _) t

theorem same_slot (A m Q R D j k x y : PTm n)
    (ha : Γ ⊢[PRAAx] length A ≐ m) (hq : Γ ⊢[PRAAx] le one Q)
    (sep : Γ ⊢[PRAAx] separation A Q)
    (late : Γ ⊢[PRAAx] lt ((one+one+one)*Q) R)
    (deep : Γ ⊢[PRAAx] le R D)
    (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m)
    (a : Γ ⊢[PRAAx] distanceBounded x (entry A j) one D)
    (b : Γ ⊢[PRAAx] distanceBounded y (entry A k) one D)
    (near : Γ ⊢[PRAAx] distanceBounded x y one R) :
    Γ ⊢[PRAAx] distanceBounded x y (one+one) D := by
  have hr := le_trans (Common.one_le_succ _) late
  have hd := le_trans hr deep
  have c := distance_triangle_same _ _ _ _ _ _ hr
    (distance_symmetric _ _ _ _ hr (distance_radius_mono_den hr deep a)) near
  have u := distance_triangle_same _ _ _ _ _ _ hr c (distance_radius_mono_den hr deep b)
  have eq := same_index ha hq hr sep late hj hk u
  exact distance_triangle_same _ _ _ _ _ _ hd
    (distance_congr (.eqRefl _) (entry_congr (.eqRefl _) eq) (.eqRefl _) (.eqRefl _) a)
    (distance_symmetric _ _ _ _ hd b)

#print axioms same_index
#print axioms refine_label
#print axioms same_slot

end LeanProofs.IPRA.Analysis.GaussianRationalSeparatedDeflation
