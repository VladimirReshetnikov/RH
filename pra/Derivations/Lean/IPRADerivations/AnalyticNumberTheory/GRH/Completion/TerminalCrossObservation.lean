import IPRADerivations.Analysis.Names.Order.GaussianNamedRealOrderEnvelope
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper
import IPRADerivations.Core.LogicTactics

/-! One finite observation proves a strict upper bound by a real name.
The dyadic allowance in the rational comparison pays precisely for
the error of the observed name, leaving the later query unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossObservation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN fraction fraction_represents)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameEquivalence (point_at)
open GaussianNamedPositiveExponentialOrder (realOrder scalar_coordinate_distance)
open GaussianNamedRealOrderEnvelope (order_from_envelope)
open GaussianRationalHorner (positive_product)
open RationalArithmetic (add)
open RationalArgmin (rationalLE)
open RationalSupMetric (denominatorOf numeratorOf)
open RationalValueBounds (upper upper_order_left upper_of_radius upper_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def test (f : PR 2) (x y p : PTm n) :=
  rationalLE (add (fstT x) (fraction one (unit p))) (fstT (ap2 f p y))

ipra_subst test [RationalArgmin.subst_rationalLE,RationalArithmetic.subst_add,
  GaussianEuclideanDistanceName.subst_fraction,GaussianCoefficientNameBounds.subst_unit]

theorem discharge (a b B D : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] upper (add a (fraction one B)) b (B+D) (B*D)) :
    Γ ⊢[PRAAx] upper a b one D := by
  let P := denominatorOf a
  let Q := denominatorOf b
  let u := numeratorOf a
  let v := numeratorOf b
  have ar := RationalRepresentations.represents_self (Γ := Γ) a
  have br := RationalRepresentations.represents_self (Γ := Γ) b
  have sum := RationalRepresentations.represents_add a (fraction one B) u (ZT.ofNat one) P B ar
    (fraction_represents one B hB)
  have moved := RationalRepresentedUpper.to_signed _ _ _ _ _ _ _ _ sum br h
  apply RationalRepresentedUpper.from_signed a b u v P Q one D
    (RationalArgmin.denominator_positive a) (RationalArgmin.denominator_positive b) ar br
  apply PolynomialBisection.zle_scale_cancel (positive_product _ _ hB hB)
  unfold RationalRepresentedUpper.left RationalRepresentedUpper.right at moved ⊢
  ipra_zle zsl moved

theorem order (f : PR 2) (x y p : PTm n) (hf : Γ ⊢[PRAAx] pointCN f y)
    (h : Γ ⊢[PRAAx] test f x y p) : Γ ⊢[PRAAx] realOrder constantF f x y := by
  apply order_from_envelope constantF f x y one (constant_regular x) hf
  ipra_enter with [hf,h] using [subst_test]
  ipra_scope t sh Δ shifting [x,y,p]
  have up := unit_positive (Γ := Δ) p'
  have near := upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _
    (positive_product _ _ up (unit_positive t)) (point_at f y' p' t hf))
  exact upper_congr (congrFst (constant_at t x')).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (discharge _ _ _ _ up (upper_order_left _ _ _ _ _ h near))

#print axioms order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossObservation
