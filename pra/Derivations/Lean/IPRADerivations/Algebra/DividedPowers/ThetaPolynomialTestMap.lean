import IPRADerivations.Algebra.DividedPowers.CurveThetaTestMap
import IPRADerivations.Algebra.DividedPowers.TableCertificateReduction
import IPRADerivations.Algebra.DividedPowers.TableLength

/-! # The polynomial theta test and the theta motion under a change of coefficients

`thetaPolynomialTest c a x X r k β m P e` is the identity of the table ring
behind the theta test of a curve, stated for arbitrary tables `a, x, X, r, k,
β`. A coefficient homomorphism `f` from the packet of `c` to the packet of
`b`, with `b.N ≤ c.N`, carries it to the same identity for the mapped tables
(`theta_polynomial_test_coefficient_map`); no relation between the two moduli
is needed, because no curve history is recomputed. The value rule behind it
is stated on its own:

* `of_table_eval_long`: the class of an evaluation does not depend on the
  table length used to compute it;
* `coefficientMap_eval`: the image of an evaluation is the evaluation of the
  mapped coefficient list at the mapped table.

The two differential equations `thetaMotion` pass in the same way
(`theta_motion_coefficient_map`). Over a monic packet the homomorphism is
`reductionMap` (`theta_polynomial_test_reduce`). -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough same_through_at)
open Coefficients CoordinateCoefficients PackedMonicCoefficients
open RationalMap

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem derivative_congr' (q F M : PTm n) {U V : PTm n} (h : Γ ⊢[PRAAx] U ≐ V) :
    Γ ⊢[PRAAx] polyDerivative q F M U ≐ polyDerivative q F M V := by
  ipra_rw [h] using [subst_polyDerivative]

/-- The class of an evaluation does not depend on the table length used to compute it. -/
theorem of_table_eval_long (b : TableContext Γ) (M d Z A : PTm n) (hM : Γ ⊢[PRAAx] le b.N M) :
    ofTable b (evalTable b.q b.F b.R b.S d (succ M) Z A) =
      ofTable b (evalTable b.q b.F b.R b.S d (succ b.N) Z A) := by
  have refl : Γ ⊢[PRAAx] sameThrough Z Z b.N := by
    unfold sameThrough
    ipra_enter [hl]
    exact .eqRefl _
  have agree := eval_table_agree b.q b.F b.R b.S d (succ M) (succ b.N) Z Z A b.N
    (Common.lt_succ_of_le hM) (Common.lt_succ_of_le (le_refl b.N)) refl
  apply of_table_prefix
  ipra_enter [hl] with [agree] using [Foundations.SequencePrefix.subst_sameThrough,subst_evalTable]
  exact same_through_at agree (le_of_lt hl)

variable [ModularCoefficients]
variable (c b : TableContext Γ) (f : PTm 2) (x : PTm n)
  (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
  (len : Γ ⊢[PRAAx] le b.N c.N)

/-- The image of an evaluation is the evaluation of the mapped list at the mapped table. -/
theorem coefficientMap_eval (d Z A : PTm n) :
    coefficientMap c b f x hom len (ofTable c (evalTable c.q c.F c.R c.S d (succ c.N) Z A)) =
      ofTable b (evalTable b.q b.F b.R b.S d (succ b.N) (jetMap f (succ c.N) x Z)
        (jetMap f (succ d) x A)) :=
  ((coefficient_map_value c b f x hom len _).trans (of_table_congr b
    (jet_map_eval_table f _ _ _ _ _ _ _ _ _ _ _ _ _ (table_modulus_pos c) (table_modulus_pos b)
      hom))).trans (of_table_eval_long b c.N d _ _ len)

/-- The two differential equations of a theta history are carried by a coefficient
homomorphism. -/
theorem theta_motion_coefficient_map {β u v t : PTm n} {r : Carrier c}
    (h : thetaMotion c β u v t r) :
    thetaMotion b (jetMap f (succ c.N) x β) (jetMap f (succ c.N) x u) (jetMap f (succ c.N) x v)
      (jetMap f (succ c.N) x t) (coefficientMap c b f x hom len r) := by
  have val := coefficient_map_value c b f x hom len
  have slo := coefficientMap_slope c b f x hom len
  constructor
  · simpa only [map_mul, map_add, val, slo] using
      congrArg (coefficientMap c b f x hom len) h.1
  · simpa only [map_mul, map_neg, val, slo] using
      congrArg (coefficientMap c b f x hom len) h.2

variable [UnitalCoefficients]

/-- The polynomial theta test is carried by a coefficient homomorphism, to any shorter table. -/
theorem theta_polynomial_test_coefficient_map {a u X r k β : PTm n} (m P : PTm n)
    {e : Carrier c} (h : thetaPolynomialTest c a u X r k β m P e) :
    thetaPolynomialTest b (jetMap f (succ c.N) x a) (jetMap f (succ c.N) x u)
      (jetMap f (succ c.N) x X) (jetMap f (succ c.N) x r) (jetMap f (succ c.N) x k)
      (jetMap f (succ c.N) x β) m (jetMap f (succ (succ (succ m))) x P)
      (coefficientMap c b f x hom len e) := by
  have val := coefficient_map_value c b f x hom len
  have d1 : Γ ⊢[PRAAx] jetMap f (succ (succ m)) x (polyDerivative c.q c.F (succ (succ m)) P) ≐
      polyDerivative b.q b.F (succ (succ m)) (jetMap f (succ (succ (succ m))) x P) :=
    jet_map_poly_derivative f _ _ _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR b.hq b.hF b.hR hom
  have d2 : Γ ⊢[PRAAx] jetMap f (succ m) x
      (polyDerivative c.q c.F (succ m) (polyDerivative c.q c.F (succ (succ m)) P)) ≐
      polyDerivative b.q b.F (succ m)
        (polyDerivative b.q b.F (succ (succ m)) (jetMap f (succ (succ (succ m))) x P)) :=
    (jet_map_poly_derivative f _ _ _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR b.hq b.hF b.hR hom).eqTrans
      (derivative_congr' _ _ _ d1)
  have v0 := coefficientMap_eval c b f x hom len (succ (succ m)) u P
  have v1 := (coefficientMap_eval c b f x hom len (succ m) u
    (polyDerivative c.q c.F (succ (succ m)) P)).trans
      (of_table_congr b (eval_table_congr _ _ _ _ _ _ (.eqRefl _) d1))
  have v2 := (coefficientMap_eval c b f x hom len m u
    (polyDerivative c.q c.F (succ m) (polyDerivative c.q c.F (succ (succ m)) P))).trans
      (of_table_congr b (eval_table_congr _ _ _ _ _ _ (.eqRefl _) d2))
  have key := congrArg (coefficientMap c b f x hom len) h
  simp only [H, K, map_add, map_mul, map_sub, map_pow, map_ofNat, v0, v1, v2, val] at key
  simp only [thetaPolynomialTest, H, K]
  exact key

variable [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]

omit [UnitalCoefficients] in
/-- The polynomial theta test over a monic packet reduces modulo every divisor of the modulus, at
every shorter length. -/
theorem theta_polynomial_test_reduce (c : TableContext Γ) (Q T i : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (dv : Γ ⊢[PRAAx] dvd Q c.q) (hi : Γ ⊢[PRAAx] le i c.N)
    {a u X r k β : PTm n} (m P : PTm n) {e : Carrier c}
    (h : thetaPolynomialTest c a u X r k β m P e) :
    let π := projectJet Q c.F (succ c.N)
    thetaPolynomialTest (reducedContext c Q T i hQ) (π a) (π u) (π X) (π r) (π k) (π β) m
      (projectJet Q c.F (succ (succ (succ m))) P) (reductionMap c Q T i hQ dv hi e) := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  exact theta_polynomial_test_coefficient_map c (reducedContext c Q T i hQ) projectBody
    (pairT Q c.F) (full_hom c.q Q c.F c.R c.S T c.hq hQ dv c.hF c.hR) hi m P h

#print axioms of_table_eval_long
#print axioms coefficientMap_eval
#print axioms theta_motion_coefficient_map
#print axioms theta_polynomial_test_coefficient_map
#print axioms theta_polynomial_test_reduce

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
