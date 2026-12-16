import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
import IPRADerivations.Geometry.CircleChords

/-! # Rational magnitude bounds without extracting square roots

The comparison x² ≤ a² controls either sign of x. Products and
sums of such estimates can be taken directly on rational codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalSquaredBounds

open_ipra
open PolynomialBisection (zle_congr)
open LeanProofs.IPRA.Geometry.CircleChords (zle_of_sq_le)
open RationalSupMetric (denominatorOf numeratorOf)
open RationalAlgebra (multiply_commutative multiply_associative multiply_add multiply_congr add_congr)
open RationalArithmetic (add multiply order_of_representations)
open RationalArgmin (rationalLE rationalLE_congr denominator_positive)
open RationalGaussianEmbedding (scalarZero)
open RationalRepresentations (represents_self represents_multiply)
open RationalPositiveDefiniteInverse (rationalLE_mul_nonneg rationalLE_add_nonneg sq_nonneg)
open RationalNonnegativeFiniteSums (product_nonnegative)
open private nonneg_part_represents zle_of_rationalLE_repr from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem le_of_squares {x a : PTm n} (ha : Γ ⊢[PRAAx] rationalLE scalarZero a)
    (h : Γ ⊢[PRAAx] rationalLE (multiply x x) (multiply a a)) :
    Γ ⊢[PRAAx] rationalLE x a := by
  have rx := represents_self (Γ := Γ) x
  have ra := nonneg_part_represents ha
  have dx := denominator_positive (Γ := Γ) x
  have da := denominator_positive (Γ := Γ) a
  have bound := zle_of_rationalLE_repr (represents_multiply _ _ _ _ _ _ rx rx)
    (represents_multiply _ _ _ _ _ _ ra ra)
    (Common.one_le_mul _ _ dx dx) (Common.one_le_mul _ _ da da) h
  apply order_of_representations _ _ _ _ _ _ rx ra dx da
  apply zle_of_sq_le
  · ipra_zle 𝔞 (monus (numeratorOf a).pos (numeratorOf a).neg) * 𝔞 (denominatorOf x)
  · exact zle_congr (by simp only [ZT.toZ_mul,ZT.toZ_sq,ZT.toZ_ofNat,Q.mk_mul,map_mul]; ring)
      (by simp only [ZT.toZ_mul,ZT.toZ_sq,ZT.toZ_ofNat,Q.mk_mul,map_mul]; ring) bound

private theorem square_product (x y : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply x y) (multiply x y) ≐ multiply (multiply x x) (multiply y y) := by
  have mid := ((multiply_associative (Γ := Γ) y x y).eqSymm.eqTrans
    (multiply_congr (multiply_commutative _ _) (.eqRefl _))).eqTrans (multiply_associative _ _ _)
  exact (multiply_associative _ _ _).eqTrans ((multiply_congr (.eqRefl _) mid).eqTrans
    (multiply_associative _ _ _).eqSymm)

theorem product {x y a b : PTm n}
    (hx : Γ ⊢[PRAAx] rationalLE (multiply x x) (multiply a a))
    (hy : Γ ⊢[PRAAx] rationalLE (multiply y y) (multiply b b)) :
    Γ ⊢[PRAAx] rationalLE (multiply (multiply x y) (multiply x y))
      (multiply (multiply a b) (multiply a b)) :=
  rationalLE_congr (square_product _ _).eqSymm (square_product _ _).eqSymm
    (rationalLE_mul_nonneg (sq_nonneg _) (sq_nonneg _) hx hy)

private theorem expand (x y : PTm n) :
    Γ ⊢[PRAAx] multiply (add x y) (add x y) ≐
      add (add (multiply x x) (multiply x y)) (add (multiply y y) (multiply x y)) := by
  exact (multiply_add _ _ _).eqTrans (add_congr
    ((multiply_commutative _ _).eqTrans (multiply_add _ _ _))
    (((multiply_commutative _ _).eqTrans (multiply_add _ _ _)).eqTrans
      ((add_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans (RationalAlgebra.add_commutative _ _))))

theorem plus {x y a b : PTm n}
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a) (hb : Γ ⊢[PRAAx] rationalLE scalarZero b)
    (hx : Γ ⊢[PRAAx] rationalLE (multiply x x) (multiply a a))
    (hy : Γ ⊢[PRAAx] rationalLE (multiply y y) (multiply b b)) :
    Γ ⊢[PRAAx] rationalLE (multiply (add x y) (add x y)) (multiply (add a b) (add a b)) := by
  have cross := le_of_squares (product_nonnegative _ _ ha hb) (product hx hy)
  exact rationalLE_congr (expand _ _).eqSymm (expand _ _).eqSymm
    (rationalLE_add_nonneg (rationalLE_add_nonneg hx cross) (rationalLE_add_nonneg hy cross))

#print axioms plus

end LeanProofs.IPRA.Analysis.RationalSquaredBounds
