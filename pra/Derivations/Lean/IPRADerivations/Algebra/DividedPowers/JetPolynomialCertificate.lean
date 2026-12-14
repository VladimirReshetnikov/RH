import IPRADerivations.Algebra.DividedPowers.CurvePolynomialCertificate
import IPRADerivations.Algebra.DividedPowers.TableEvaluationHom

/-! # Verifying a curve certificate in an ordinary jet ring

The indeterminate maps to the x-coordinate of the computed curve.
That coordinate has positive order, so the extra term in degree
d+1 disappears at length d+1. Its derivative may contribute in
degree d, and we therefore differentiate before truncating. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_table_succ_cut (q F R S d N X A a : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (low : Γ ⊢[PRAAx] jetVanish q F N X a)
    (cut : Γ ⊢[PRAAx] le N (a * succ d)) :
    Γ ⊢[PRAAx] evalTable q F R S (succ d) N X A ≐ evalTable q F R S d N X A := by
  have power : Γ ⊢[PRAAx] tablePower q F R S N X (succ d) ≐ jetZero q F N :=
    (table_power_succ _ _ _ _ _ _ _).eqTrans
      (table_vanish_zero_mul _ _ _ _ _ _ _ _ _ (table_vanish_power _ _ _ _ _ _ _ _ low) low
        (le_congr (.eqRefl _) (mul_succ _ _) cut))
  refine (table_taylor_succ _ _ _ _ _ _ _ _).eqTrans ?_
  refine (jet_add_congr _ _ _ (.eqRefl _) ?_).eqTrans (jet_add_zero_sum _ _ _ _ _ _ hq)
  exact (jet_act_congr _ _ _ _ _ (.eqRefl _) power).eqTrans (jet_act_empty _ _ _ _ _ _)

namespace TableRing

open OrdinaryRing (ofJet)

omit [Coefficients] in
theorem polynomial_identities_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {a x z A B C Ax Bx Cx : R} (h : polynomialIdentities a x z A B C Ax Bx Cx) :
    polynomialIdentities (f a) (f x) (f z) (f A) (f B) (f C) (f Ax) (f Bx) (f Cx) := by
  have p := congrArg f h.1
  have q := congrArg f h.2
  simp only [RationalMap.H,RationalMap.K,map_pow,map_mul,map_add,map_sub,map_ofNat] at p q
  exact ⟨p,q⟩

variable [ModularCoefficients] (c : TableContext Γ)

/-- Both identities are checked at the indeterminate, independently of the curve history. -/
def jetPolynomialCertificate (a z A B C : PTm n) : Prop :=
  let M := succ c.N
  let j := ofJet (atLength c M)
  let u t := j (jetConst c.q c.F M t)
  let X := j (indeterminateJet c.q c.F c.R c.S M)
  let diff P := j (polyDerivative c.q c.F M P)
  polynomialIdentities (u a) X (u z) (j A) (j B) (j C) (diff A) (diff B) (diff C)

theorem curve_polynomial_of_jet (a b z A B C : PTm n) (hd : Γ ⊢[PRAAx] le one c.N)
    (cert : jetPolynomialCertificate c a z A B C) :
    curvePolynomialCertificate c a b z c.N A B C := by
  let M := succ c.N
  let r := atLength c M
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let x := sequence readX M H
  have low := jet_vanish_of_constant c.q c.F M x (curve_point_initial c a b).1
  have cut := le_refl (Γ := Γ) M
  have len := le_succ_self (Γ := Γ) c.N
  let f := (restrict r c.N len).comp (fromJet r c.N x low cut)
  have variable_map : f (ofJet r (indeterminateJet c.q c.F c.R c.S M)) = ofTable c x :=
    congrArg (restrict r c.N len) (from_jet_indeterminate r c.N x low cut hd)
  have constant_map (t : PTm n) : f (ofJet r (jetConst c.q c.F M t)) = ofTable c (jetConst c.q c.F M t) :=
    congrArg (restrict r c.N len) (from_jet_const r c.N x low cut t)
  have drop (P : PTm n) : ofTable c (evalTable c.q c.F c.R c.S (succ c.N) M x P) =
      ofTable c (evalTable c.q c.F c.R c.S c.N M x P) :=
    of_table_congr c (eval_table_succ_cut _ _ _ _ _ _ _ _ _ (table_modulus_pos c) low
      (le_congr (.eqRefl _) (one_mul _).eqSymm cut))
  unfold jetPolynomialCertificate at cert
  have ids := polynomial_identities_map f cert
  unfold curvePolynomialCertificate
  dsimp only
  rw [drop,drop,drop]
  rw [variable_map,constant_map,constant_map,of_table_const_long c _ z len] at ids
  exact ids

#print axioms polynomial_identities_map
#print axioms curve_polynomial_of_jet

end TableRing

#print axioms eval_table_succ_cut

end LeanProofs.IPRA.Algebra.DividedPowers
