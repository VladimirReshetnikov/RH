import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedScalar
import IPRADerivations.Core.InductTactics

/-! # Natural multiples of Gaussian rational codes

The scalar `signed p zero` agrees with `naturalPoint p`. Its action
`multiple p V` is the same code as `natScale p V`, even when `V`
is not canonical. These identities and the rules for linear relations
hold for arbitrary terms in any context. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianNaturalMultiples

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSignedScalar
  (signed subst_signed signed_congr_parts signed_zero signed_one signed_of_equal signed_mul signed_add)
open GaussianRationalHorner (qzero qadd qmul)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right qmul_zero_left)
open GaussianRationalNaturalScale
  (naturalPoint subst_naturalPoint natural_point_zero natural_point_one natural_point_add natScale natScale_as_product)
open GaussianRationalPowerAlgebra (commute_nested)
open GaussianRationalSumAlgebra (qadd_associative qadd_swap_tail)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalPolynomialBuffers (distribute_right)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The product of the code of the natural number `p` with `V`. -/
def multiple (p V : PTm n) : PTm n := qmul (signed p zero) V

ipra_subst multiple

/-- The integer and natural embeddings agree on nonnegative integers. -/
theorem signed_natural (p : PTm n) : Γ ⊢[PRAAx] signed p zero ≐ naturalPoint p := by
  ipra_induct p
  · exact signed_zero.eqTrans natural_point_zero.eqSymm
  · ipra_step [ih]
    ipra_rw [succ_eq_add_one (var 0 : PTm (n + 1))] using [subst_signed, subst_naturalPoint]
    exact ((signed_add (var 0) zero one zero).eqTrans (signed_congr_parts (.eqRefl _) (add_zero zero))).eqSymm.eqTrans
      ((qadd_congr ih (signed_one.eqTrans natural_point_one.eqSymm)).eqTrans (natural_point_add _ _))

theorem natScale_multiple (p V : PTm n) : Γ ⊢[PRAAx] natScale p V ≐ multiple p V :=
  (natScale_as_product p V).eqTrans (qmul_congr (signed_natural p).eqSymm (.eqRefl V))

theorem multiple_congr {p p' V V' : PTm n} (hp : Γ ⊢[PRAAx] p ≐ p') (hV : Γ ⊢[PRAAx] V ≐ V') :
    Γ ⊢[PRAAx] multiple p V ≐ multiple p' V' :=
  qmul_congr (signed_congr_parts hp (.eqRefl zero)) hV

theorem multiple_null {p V : PTm n} (hV : Γ ⊢[PRAAx] V ≐ qzero) : Γ ⊢[PRAAx] multiple p V ≐ qzero :=
  (qmul_congr (.eqRefl _) hV).eqTrans (qmul_zero_right _)

theorem zero_scaled (p V : PTm n) (h : Γ ⊢[PRAAx] p ≐ zero) :
    Γ ⊢[PRAAx] qmul (signed p zero) V ≐ qzero :=
  (qmul_congr (signed_of_equal h) (.eqRefl V)).eqTrans (qmul_zero_left V)

/-- The product of the codes of two natural numbers is the code of the product. -/
theorem signed_prod (p p' : PTm n) : Γ ⊢[PRAAx] qmul (signed p zero) (signed p' zero) ≐ signed (p * p') zero :=
  (signed_mul p zero p' zero).eqTrans (signed_congr_parts (by ipra_ring) (by ipra_ring))

/-- `p · (p' · V) = (p p') · V`. -/
theorem scaled (p p' V : PTm n) :
    Γ ⊢[PRAAx] qmul (signed p zero) (qmul (signed p' zero) V) ≐ qmul (signed (p * p') zero) V :=
  (qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr (signed_prod p p') (.eqRefl V))

/-- `p · V + p' · V = (p + p') · V`. -/
theorem scaled_add (p p' V : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul (signed p zero) V) (qmul (signed p' zero) V) ≐ qmul (signed (p + p') zero) V :=
  (distribute_right _ _ _).eqSymm.eqTrans
    (qmul_congr ((signed_add p zero p' zero).eqTrans (signed_congr_parts (.eqRefl _) (add_zero zero))) (.eqRefl V))

theorem multiple_add (p p' V : PTm n) :
    Γ ⊢[PRAAx] qadd (multiple p V) (multiple p' V) ≐ multiple (p + p') V := scaled_add p p' V

theorem zero_sum : Γ ⊢[PRAAx] qadd (qzero : PTm n) qzero ≐ qzero :=
  GaussianRationalMonicReconstruction.zero_add_zero

/-- A common Gaussian factor preserves the relation x + p y = q y. -/
theorem scale_relation (c : PTm n) {x y p q : PTm n}
    (h : Γ ⊢[PRAAx] qadd x (multiple p y) ≐ multiple q y) :
    Γ ⊢[PRAAx] qadd (qmul c x) (multiple p (qmul c y)) ≐ multiple q (qmul c y) :=
  (qadd_congr (.eqRefl _) (commute_nested c _ y).eqSymm).eqTrans
    ((qmul_add c x _).eqSymm.eqTrans ((qmul_congr (.eqRefl c) h).eqTrans (commute_nested c _ y)))

/-- If `x + p V = y + p' V` and `y + q V = q' V`, then `x + (p + q + j) V = (p' + q' + j) V`. -/
theorem combine (x y V p p' q q' j P Q : PTm n)
    (first : Γ ⊢[PRAAx] qadd x (multiple p V) ≐ qadd y (multiple p' V))
    (second : Γ ⊢[PRAAx] qadd y (multiple q V) ≐ multiple q' V)
    (hP : Γ ⊢[PRAAx] P ≐ p + (q + j)) (hQ : Γ ⊢[PRAAx] Q ≐ q' + (p' + j)) :
    Γ ⊢[PRAAx] qadd x (multiple P V) ≐ multiple Q V := by
  have step := (qadd_congr first (.eqRefl (multiple q V))).eqTrans
    ((qadd_swap_tail _ _ _).eqTrans (qadd_congr second (.eqRefl _)))
  have total := qadd_congr step (.eqRefl (multiple j V))
  have join (a b c : PTm n) :
      Γ ⊢[PRAAx] qadd (qadd a (multiple b V)) (multiple c V) ≐ qadd a (multiple (b+c) V) :=
    (qadd_associative _ _ _).eqTrans (qadd_congr (.eqRefl a) (multiple_add b c V))
  have lhs := (join (qadd x (multiple p V)) q j).eqTrans (join x p (q+j))
  have rhs := (join (multiple q' V) p' j).eqTrans (multiple_add q' (p'+j) V)
  exact (qadd_congr (.eqRefl x) (multiple_congr hP (.eqRefl V))).eqTrans
    (lhs.eqSymm.eqTrans (total.eqTrans (rhs.eqTrans (multiple_congr hQ.eqSymm (.eqRefl V)))))

#print axioms natScale_multiple
#print axioms scaled
#print axioms scale_relation
#print axioms combine

end LeanProofs.IPRA.Analysis.GaussianNaturalMultiples
