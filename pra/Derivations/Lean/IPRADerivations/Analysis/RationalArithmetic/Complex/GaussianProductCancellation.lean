import IPRADerivations.Core.Chain
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalFiniteRoots
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalPoint
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianRealPoints

/-! Cancel a nonzero canonical Gaussian rational by its computed inverse.
The natural-number cases also give explicit division by a positive
integer, in either order of multiplication. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianProductCancellation

open_ipra
open ComplexLogarithmRemainder (oneCode)
open GaussianRationalFiniteRoots (norm_positive_of_nonzero product_zero_reflect)
open GaussianRationalHorner (canonical ofGaussian ofGaussian_canonical qadd qmul qzero)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalNaturalScale
  (naturalPoint natural_point_ne_zero natScale natScale_congr natScale_as_product natScale_add natScale_one)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (reciprocal reciprocal_identity)
open GaussianRationalSyntheticCoefficientValues (qadd_recode_left qadd_recode_right)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qone qone_canonical)
open GaussianRealPoints (qmul_naturalPoint_ofGaussian_oneCode)
open GaussianReciprocalHorner (qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem qmul_cancel_left (a x y : PTm n)
    (ha : Γ ⊢[PRAAx] canonical a)
    (hx : Γ ⊢[PRAAx] canonical x)
    (hy : Γ ⊢[PRAAx] canonical y)
    (hne : Γ ⊢[PRAAx] neg (a ≐ qzero))
    (heq : Γ ⊢[PRAAx] qmul a x ≐ qmul a y) :
    Γ ⊢[PRAAx] x ≐ y := by
  have inv := (qmul_commutative (reciprocal a) a).eqTrans
    (reciprocal_identity a (norm_positive_of_nonzero a ha hne))
  exact ipra_chain [(qmul_roundtrip _ _ _ inv hx).eqSymm, qmul_congr (.eqRefl _) heq,
    qmul_roundtrip _ _ _ inv hy]

theorem qmul_eq_one_of_mul_self (a x : PTm n)
    (ha : Γ ⊢[PRAAx] canonical a)
    (hx : Γ ⊢[PRAAx] canonical x)
    (hne : Γ ⊢[PRAAx] neg (a ≐ qzero))
    (hself : Γ ⊢[PRAAx] qmul a x ≐ a) :
    Γ ⊢[PRAAx] x ≐ qone :=
  qmul_cancel_left a x qone ha hx qone_canonical hne
    (hself.eqTrans (qmul_one_right a ha).eqSymm)

theorem natural_canonical (c : PTm n) : Γ ⊢[PRAAx] canonical (naturalPoint c) :=
  ofGaussian_canonical _ _ (le_refl one)

theorem cancel_natural {x d : PTm n} (hd : Γ ⊢[PRAAx] le one d) (c : Γ ⊢[PRAAx] canonical x)
    (h : Γ ⊢[PRAAx] qmul (naturalPoint d) x ≐ qzero) : Γ ⊢[PRAAx] x ≐ qzero :=
  product_zero_reflect _ _ (natural_canonical d) c (natural_point_ne_zero hd) h

theorem divide_natural {d x : PTm n} (hd : Γ ⊢[PRAAx] le one d) (hx : Γ ⊢[PRAAx] canonical x) :
    Γ ⊢[PRAAx] qmul (ofGaussian oneCode d) (qmul (naturalPoint d) x) ≐ x :=
  qmul_roundtrip (ofGaussian oneCode d) (naturalPoint d) x
    ((qmul_commutative _ _).eqTrans (qmul_naturalPoint_ofGaussian_oneCode hd)) hx

theorem clear_unit_fraction {d x : PTm n} (hd : Γ ⊢[PRAAx] le one d)
    (hx : Γ ⊢[PRAAx] canonical x) :
    Γ ⊢[PRAAx] qmul (naturalPoint d) (qmul x (ofGaussian oneCode d)) ≐ x :=
  (qmul_congr (.eqRefl _) (qmul_commutative _ _)).eqTrans
    (qmul_roundtrip _ _ _ (qmul_naturalPoint_ofGaussian_oneCode hd) hx)

theorem double_self (x : PTm n) : Γ ⊢[PRAAx] qadd x x ≐ natScale two x := by
  have read := natScale_congr (by ipra_ring : Γ ⊢[PRAAx] (two : PTm n) ≐ one + one) (.eqRefl x)
  exact Prf.eqSymm (ipra_chain [read, natScale_add one one x,
    qadd_congr (natScale_one x) (natScale_one x), qadd_recode_left _ _, qadd_recode_right _ _])

theorem twice_scalar (x : PTm n) : Γ ⊢[PRAAx] qmul (naturalPoint two) x ≐ qadd x x :=
  (natScale_as_product two x).eqSymm.eqTrans (double_self x).eqSymm

theorem half_double (x : PTm n) (hx : Γ ⊢[PRAAx] canonical x) :
    Γ ⊢[PRAAx] qmul (ofGaussian oneCode two) (qadd x x) ≐ x :=
  (qmul_congr (.eqRefl _) (twice_scalar x).eqSymm).eqTrans (divide_natural Common.one_le_two hx)

#print axioms half_double
#print axioms qmul_cancel_left
#print axioms qmul_eq_one_of_mul_self
#print axioms cancel_natural
#print axioms divide_natural
#print axioms clear_unit_fraction

end LeanProofs.IPRA.Analysis.GaussianProductCancellation
