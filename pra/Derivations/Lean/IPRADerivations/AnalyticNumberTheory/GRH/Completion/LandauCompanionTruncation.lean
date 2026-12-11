import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FootHeadTail
import IPRADerivations.Analysis.Polynomials.Horner.GaussianContractiveHornerTail

/-!
# Lowering the degree on the half of the inner disk with a geometric tail: no upper bound on the degree

## The guard that is removed

`AnchorGermTruncation.truncation_tail` bounds the discarded part of a table of degree `D` truncated
to the degree `d` by `(D − d)·A/(B·2^(d+1))`: it sums `D − d` equal bounds of the discarded terms.
Through `FootJoinHalf.half_truncation`, `buffer_half_down` and `FootHeadTail.head_degree_down` this
is the guard `guardW`, `(d − Kd)·W·2^(p+3) ≤ 2^(Kd+1)`, which bounds the degree `d = ⌊P/5⌋ − 1` of
the last real window ABOVE once the vertical degree `Kd` is fixed.

The discarded terms decay geometrically, and the tree already sums them that way:
`Analysis.GaussianContractiveHornerTail.finite_tail` (a common cap `A` of the coefficients of the
table dilated to the radius `t` gives, on `|w| ≤ p/(p+1)`, the tail
`A·(p+1)·(p/(p+1))^(d+1)`, with no factor in the degree of the table), and the cap of the dilated
coefficients is the Cauchy estimate `PrimeRemainderCauchyScaledCircle.normalized_coefficient_bounds`.
The truncation is the low prefix: `GaussianPolynomialLowPrefix.original_evaluation`.

## Results (arbitrary terms, arbitrary context)

Notation of `FootJoinHalf`: `halfAgreement F C p` is `|F(u/16) − C(u/16)| ≤ 2^-p` for `|u| ≤ 1`,
`innerCap P A B` is `|P(u/8)| ≤ A/B` for `|u| ≤ 1`.

* `inner_circle`: an `innerCap` is a cap on the circle `|ζ| = 1/8`
  (`PrimeRemainderCauchyScaledCircle.evaluatedCircle`);
* `half_truncation_geometric_point`: `innerCap P A 1` and `d ≤ D` give
  `|P(u/16) − T_d P(u/16)| ≤ 2·A/2^(d+1)` for `|u| ≤ 1`;
* `half_truncation_geometric`: **`innerCap P A 1`, `d ≤ D` and `A·2^e ≤ 2^d` give
  `halfAgreement P (truncatedTable P D d) e`.** Against `FootJoinHalf.half_truncation` the guard
  `(D ∸ d)·A·2^e ≤ B·2^(d+1)` is replaced by one that does not contain `D`;
* `buffer_half_down_geometric`: the same for a quadrature polynomial, `K ≤ d`:
  `halfAgreement (buffer w a K N x) (buffer w a d N x) e` from `A·2^e ≤ 2^K`;
* `head_degree_down_geometric`: **`FootHeadTail.head_degree_down` with `guardW` replaced by
  `W·2^(p+3) ≤ 2^Kd`.** Every hypothesis on the degree `d` of the whole window is now a lower
  bound (`Kd ≤ d`, `2·t ≤ d+1`);
* `model_half_down_geometric`: **the model side with no hypothesis on the model.** A chart `C` of
  the degree `d` that agrees with a chart `F` on the inner disk, `innerCap F W 1`, `Kd ≤ d` and
  `(1 + W)·2^e ≤ 2^Kd` give `halfAgreement C (truncatedTable C d Kd) e`: the hypothesis `closeQ` of
  `head_degree_down` holds for the low prefix of the model of the degree `d`.

Not proved here (named hypotheses): the caps, `d ≤ D`, the guards. That the vertical model of the
degree `Kd` IS the low prefix of the real model of the degree `d` (the pole-sum chart, the anchor
germ, the head halves and their truncated product in two degrees) is not proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LandauCompanionTruncation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalReciprocal (bounded_product)
open GaussianRationalTranslation (evaluate_congr)
open RationalArgmin (rationalLE)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length)
open PrimeRemainderPositiveLaplaceMoments (shiftedPrefix)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle subst_evaluatedCircle subst_unitCircle
  normalized_coefficient_bounds)
open GaussianPositiveRealArithmetic (positiveTerms)
open FinitePolePilotTail (argumentFloor)
open FinitePolePilotDisk (innerAgreement)
open AnchorGermTruncation (truncatedTable subst_truncatedTable)
open FootJoinAgreement (unit_succ inner_symm)
open FootJoinTruncation (truncated_buffer)
open FootJoinHalf (halfAgreement subst_halfAgreement half_point half_symm half_congr half_bridge
  innerCap subst_innerCap inner_cap_at cap_of_inner)
open FootHeadTail (head_inner_cap head_half_agreement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The cap on the circle -/

/-- A cap on the inner disk is a cap on its boundary circle `|ζ| = 1/8`. -/
theorem inner_circle (P A B : PTm n) (cap : Γ ⊢[PRAAx] innerCap P A B) :
    Γ ⊢[PRAAx] evaluatedCircle P (radiusPoint one (num 8)) A B := by
  unfold evaluatedCircle
  ipra_enter [hz] with [cap] using [subst_innerCap, subst_unitCircle, subst_radiusPoint]
  exact inner_cap_at _ _ _ (var 0) cap (GaussianRationalPowerAlgebra.unit_bounded (var 0) hz)

/-- `|(1/2)·u| ≤ 1/2` for `|u| ≤ 1`. -/
theorem half_of_unit (u : PTm n) (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint one two) u) one two :=
  bounded_radius_mono _ (one*one) (two*one) one two (by ipra_pos) Common.one_le_two (by ipra_le!)
    (bounded_product _ u one two one one Common.one_le_two (le_refl one)
      (radius_bounded one two Common.one_le_two) hu)

/-! ### The truncation tail without the degree of the table -/

/-- **`|P(u/16) − T_d P(u/16)| ≤ 2·A/2^(d+1)` from a cap `A` on the inner disk.** The degree `D`
of the table does not occur in the bound. -/
theorem half_truncation_geometric_point (P D d A u : PTm n)
    (hP : Γ ⊢[PRAAx] length P ≐ succ D) (hd : Γ ⊢[PRAAx] le d D)
    (cap : Γ ⊢[PRAAx] innerCap P A one) (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P (qmul (radiusPoint one (num 16)) u))
      (evaluate (truncatedTable P D d) (qmul (radiusPoint one (num 16)) u))
      (A*succ one*pw one (succ d)) (pw (succ one) (succ d)) :=
  let t : PTm n := radiusPoint one (num 8)
  let w : PTm n := qmul (radiusPoint one two) u
  let e : Γ ⊢[PRAAx] qmul t w ≐ qmul (radiusPoint one (num 16)) u := (half_point u).eqSymm
  distance_congr (evaluate_congr (.eqRefl P) e)
    ((GaussianPolynomialLowPrefix.original_evaluation P D d (qmul t w) hd).eqSymm.eqTrans
      (evaluate_congr (.eqRefl _) e))
    (.eqRefl _) (.eqRefl _)
    (GaussianContractiveHornerTail.finite_tail P D d t w A one hP hd
      (normalized_coefficient_bounds P D t A hP (inner_circle P A one cap)) (half_of_unit u hu))

/-- The payment: `A·2^e ≤ 2^d` pays `2·A/2^(d+1)` to `2^-e`. -/
theorem geometric_payment (A d e : PTm n) (guard : Γ ⊢[PRAAx] le (A*unit e) (unit d)) :
    Γ ⊢[PRAAx] le ((A*succ one*pw one (succ d))*unit e) (one*pw (succ one) (succ d)) :=
  le_congr
    (((congrMul (congrMul (.eqRefl (A*succ one))
      (GaussianPolynomialPerturbation.one_power (succ d))) (.eqRefl (unit e))).eqTrans
        (by ipra_ring)).eqSymm : Γ ⊢[PRAAx] two*(A*unit e) ≐ (A*succ one*pw one (succ d))*unit e)
    (((one_mul _).eqTrans (unit_succ d)).eqSymm :
      Γ ⊢[PRAAx] two*unit d ≐ one*pw (succ one) (succ d))
    (mul_le_mul_left two guard)

theorem half_truncation_geometric_close (P D d A e u : PTm n)
    (hP : Γ ⊢[PRAAx] length P ≐ succ D) (hd : Γ ⊢[PRAAx] le d D)
    (cap : Γ ⊢[PRAAx] innerCap P A one) (guard : Γ ⊢[PRAAx] le (A*unit e) (unit d))
    (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P (qmul (radiusPoint one (num 16)) u))
      (evaluate (truncatedTable P D d) (qmul (radiusPoint one (num 16)) u)) one (unit e) :=
  distance_radius_mono _ _ _ _ one (unit e) (unit_positive (succ d)) (unit_positive e)
    (geometric_payment A d e guard) (half_truncation_geometric_point P D d A u hP hd cap hu)

/-- **The truncation tail on the half of the inner disk from a cap on the inner disk, with a
guard that does not contain the degree of the table**: `A·2^e ≤ 2^d`. -/
theorem half_truncation_geometric (P D d A e : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hd : Γ ⊢[PRAAx] le d D) (cap : Γ ⊢[PRAAx] innerCap P A one)
    (guard : Γ ⊢[PRAAx] le (A*unit e) (unit d)) :
    Γ ⊢[PRAAx] halfAgreement P (truncatedTable P D d) e := by
  unfold halfAgreement
  ipra_enter [hu] with [hP, hd, cap, guard] using [subst_bounded, subst_length, subst_innerCap,
    subst_truncatedTable, subst_radiusPoint, subst_unit]
  exact half_truncation_geometric_close _ _ _ _ _ (var 0) hP hd cap guard hu

/-- **Lowering the degree of a quadrature polynomial from `d` to `K ≤ d`** with a cap `A` of the
polynomial of the degree `d` on the inner disk and the guard `A·2^e ≤ 2^K`: no upper bound on
`d`. -/
theorem buffer_half_down_geometric (w a : PTm 2) (d K N x A e : PTm n)
    (hK : Γ ⊢[PRAAx] le K d) (cap : Γ ⊢[PRAAx] innerCap (buffer w a d N x) A one)
    (guard : Γ ⊢[PRAAx] le (A*unit e) (unit K)) :
    Γ ⊢[PRAAx] halfAgreement (buffer w a K N x) (buffer w a d N x) e :=
  half_symm _ _ _
    (half_congr _ _ _ _ _ (.eqRefl _) (truncated_buffer w a d K N x hK)
      (half_truncation_geometric _ d K A e (buffer_length w a d N x) hK cap guard))

/-! ### The head of the last real window in a lower degree -/

/-- **`FootHeadTail.head_degree_down` without an upper bound on the degree of the whole window**:
the guard `(d ∸ Kd)·W·2^(p+3) ≤ 2^(Kd+1)` is replaced by `W·2^(p+3) ≤ 2^Kd`. -/
theorem head_degree_down_geometric (w a : PTm 2) (M N d Kd x C C' W t p pr : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N)
    (hw : Γ ⊢[PRAAx] positiveTerms w N x) (ha : Γ ⊢[PRAAx] positiveTerms a N x)
    (floor : Γ ⊢[PRAAx] argumentFloor a M (monus N M) x (num 32*t))
    (hd : Γ ⊢[PRAAx] le (two*t) (succ d))
    (cap : Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix w a N (succ d) x))
      (fstT (radiusPoint W one)))
    (pay : Γ ⊢[PRAAx] le (two*W*unit (succ (succ (succ p)))) (unit t))
    (hprec : Γ ⊢[PRAAx] le (succ (succ (succ p))) pr)
    (agree : Γ ⊢[PRAAx] innerAgreement (buffer w a d N x) C pr)
    (hK : Γ ⊢[PRAAx] le Kd d)
    (guardW : Γ ⊢[PRAAx] le (W*unit (succ (succ (succ p)))) (unit Kd))
    (closeQ : Γ ⊢[PRAAx] halfAgreement C C' (succ (succ (succ p)))) :
    Γ ⊢[PRAAx] halfAgreement (buffer w a Kd M x) C' (succ p) :=
  half_bridge _ _ _ _ (succ p)
    (buffer_half_down_geometric w a d Kd M x W (succ (succ (succ p))) hK
      (head_inner_cap w a M N d x W hMN hw ha cap) guardW)
    (head_half_agreement w a M N d x C W t (succ (succ p)) pr hMN hw ha floor hd cap pay hprec
      agree)
    closeQ

/-! ### The model side -/

/-- **The model in a lower degree, from the agreement with a capped window alone.** If `C` (of the
degree `d`) agrees on the inner disk with `F`, and `F` is capped by `W` there, then `C` is within
`2^-e` of its own low prefix of the degree `Kd ≤ d` on the half of the inner disk as soon as
`(1 + W)·2^e ≤ 2^Kd`. -/
theorem model_half_down_geometric (F C d Kd W e pr : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hK : Γ ⊢[PRAAx] le Kd d)
    (agree : Γ ⊢[PRAAx] innerAgreement F C pr) (cap : Γ ⊢[PRAAx] innerCap F W one)
    (guard : Γ ⊢[PRAAx] le ((one+W)*unit e) (unit Kd)) :
    Γ ⊢[PRAAx] halfAgreement C (truncatedTable C d Kd) e :=
  half_truncation_geometric C d Kd (one+W) e hC hK
    (cap_of_inner C F pr W (inner_symm F C pr agree) cap) guard

#print axioms inner_circle
#print axioms half_truncation_geometric_point
#print axioms half_truncation_geometric
#print axioms buffer_half_down_geometric
#print axioms head_degree_down_geometric
#print axioms model_half_down_geometric

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LandauCompanionTruncation
