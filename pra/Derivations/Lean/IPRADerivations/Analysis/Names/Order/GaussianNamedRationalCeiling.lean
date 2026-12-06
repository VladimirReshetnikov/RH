import IPRADerivations.Analysis.Names.Order.GaussianNamedRealOrderEnvelope
import IPRADerivations.Analysis.Optimization.Convexity.Moduli.RationalConvexEndpointBudget
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper

/-! # A rational upper enclosure from one actual observation

PRA computes the observed real component plus its own precision
allowance. At later or earlier queries this rational is an upper
bound in the exact independent-clock order. Its excess from the name
still has the explicit observation error.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianNamedRationalCeiling

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN fraction fraction_represents)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameEquivalence (point_at)
open GaussianNamedPositiveExponentialOrder (realOrder scalar_coordinate_distance)
open GaussianNamedRealOrderEnvelope (envelope order_from_envelope)
open GaussianRationalHorner (positive_product)
open RationalArithmetic (add)
open RationalGaussianEmbedding (embed subst_embed)
open RationalSupMetric (denominatorOf numeratorOf)
open RationalValueBounds (upper upper_of_radius upper_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
def observedCeiling (f : PR 2) (x p : PTm n) : PTm n :=
  add (fstT (ap2 f p x)) (fraction one (unit p))

ipra_subst observedCeiling [RationalArithmetic.subst_add, subst_fstT, subst_ap2,
  GaussianEuclideanDistanceName.subst_fraction, GaussianCoefficientNameBounds.subst_unit, PTm.subst_succ, PTm.subst_zero]

/-- Move a specified part of a rational comparison allowance exactly
into its upper operand. The remaining allowance and its denominator
are preserved. -/
theorem upper_after_adding_fraction (a b C B A D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] upper a b (C*D+A*B) (B*D)) :
    Γ ⊢[PRAAx] upper a (add b (fraction C B)) A D := by
  let P := denominatorOf a
  let Q := denominatorOf b
  let u := numeratorOf a
  let v := numeratorOf b
  have ar := RationalRepresentations.represents_self (Γ := Γ) a
  have br := RationalRepresentations.represents_self (Γ := Γ) b
  have move := RationalRepresentedUpper.to_signed a b u v P Q _ _ ar br h
  have sum := RationalRepresentations.represents_add b (fraction C B) v (ZT.ofNat C) Q B br
    (fraction_represents C B hB)
  apply RationalRepresentedUpper.from_signed a (add b (fraction C B)) u
    (v*ZT.ofNat B+ZT.ofNat C*ZT.ofNat Q) P (Q*B) A D
    (RationalArgmin.denominator_positive a) (positive_product Q B (RationalArgmin.denominator_positive b) hB) ar sum
  refine PolynomialBisection.zle_congr ?_ ?_ move
  all_goals
    simp only [RationalRepresentedUpper.left, RationalRepresentedUpper.right, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
    ipra_simps
    ring

/-- The actual real name is below the explicit rounded rational. -/
theorem order_to_observed_ceiling (f : PR 2) (x p : PTm n) (hf : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] realOrder f constantF x (embed (observedCeiling f x p)) := by
  apply order_from_envelope f constantF x (embed (observedCeiling f x p)) one hf (constant_regular _)
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let sh (v : PTm n) := Syn.shift v
  let t : PTm (n+1) := var 0
  let a := fstT (ap2 f t (sh x))
  let b := fstT (ap2 f (sh p) (sh x))
  let q := observedCeiling f (sh x) (sh p)
  have hx := GaussianEuclideanDistanceName.shift_pointCN hf
  have ut := unit_positive (Γ := Δ) t
  have up := unit_positive (Γ := Δ) (sh p)
  have near := upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ (positive_product _ _ ut up)
    (point_at f (sh x) t (sh p) hx))
  have moved : Δ ⊢[PRAAx] upper a q one (unit t) :=
    upper_after_adding_fraction a b one (unit (sh p)) one (unit t) up
      (upper_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (by ipra_ring) near)
  have read : Δ ⊢[PRAAx] fstT (ap2 constantF t (embed q)) ≐ q :=
    (congrFst (constant_at t (embed q))).eqTrans ((fst_pair _ _).eqTrans
      (RationalNormalForm.normalize_fixed_point _ (RationalArithmetic.add_guard _ _)))
  simpa only [Δ, sh, t, a, q, Syn.shift, subst_embed, subst_observedCeiling, PTm.subst_succ, PTm.subst_zero]
    using upper_congr (.eqRefl _) read.eqSymm (.eqRefl _) (.eqRefl _) moved

end LeanProofs.IPRA.Analysis.GaussianNamedRationalCeiling
