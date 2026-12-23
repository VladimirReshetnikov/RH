import IPRADerivations.Algebra.DividedPowers.JetPolynomialCertificate

/-! # Differential identities as a pair of finite jet equalities

Reduce each side by the coefficient unit. This expresses equality
in the ordinary jet ring without imposing a normal form on the
input rows. The derivative reads one more row before truncation. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients OrdinaryRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The differential identities for a rational map on the translated cubic.
All nine arguments after the length are ordinary jets. -/
def jetPolynomialIdentities (q F R S N a x z A B C Ax Bx Cx : PTm n) : Fm PTm n :=
  let mul := jetMul q F R S N
  let add := jetAdd q F N
  let sub U V := add U (jetScale q F N (pred q) V)
  let red := jetAct q F R S N (coeffUnit q F R S)
  let u := jetUnit q F R S N
  let d := add u u
  let f := add d d
  let s := add f d
  let a2 := mul a a
  let x2 := mul x x
  let H := add (add (mul f x) (mul f (mul x2 x))) (mul a2 x2)
  let K := add (add d (mul s x2)) (mul a2 x)
  let T := add (add (mul d (mul B B)) (mul s (mul A A))) (mul (mul a2 A) B)
  red (sub (mul B Ax) (mul A Bx)) ≐ red (mul z C) ⋏
    red (add (mul (sub (mul B Cx) (mul (mul d C) Bx)) H) (mul (mul C B) K)) ≐
      red (mul (mul z B) T)

omit [Coefficients] in
ipra_subst jetPolynomialIdentities [subst_jetMul,subst_jetAdd,subst_jetScale,subst_jetAct,
  subst_jetUnit,subst_coeffUnit]

def jetPolynomialTest (q F R S N a z A B C : PTm n) :=
  let M := succ N
  let X := indeterminateJet q F R S M
  let diff := polyDerivative q F M
  jetPolynomialIdentities q F R S M (jetConst q F M a) X (jetConst q F M z)
    A B C (diff A) (diff B) (diff C)

omit [Coefficients] in
ipra_subst jetPolynomialTest [subst_jetPolynomialIdentities,subst_jetConst,
  subst_indeterminateJet,subst_polyDerivative]

variable [ModularCoefficients] (c : TableContext Γ)

theorem jet_polynomial_identities_iff (a x z A B C Ax Bx Cx : PTm n) :
    let j := ofJet c
    (Γ ⊢[PRAAx] jetPolynomialIdentities c.q c.F c.R c.S c.N a x z A B C Ax Bx Cx) ↔
      polynomialIdentities (j a) (j x) (j z) (j A) (j B) (j C) (j Ax) (j Bx) (j Cx) := by
  have read (U V W Y : PTm n) :
      let red := jetAct c.q c.F c.R c.S c.N (coeffUnit c.q c.F c.R c.S)
      (Γ ⊢[PRAAx] red U ≐ red V ⋏ red W ≐ red Y) ↔
        ofJet c U = ofJet c V ∧ ofJet c W = ofJet c Y :=
    ⟨fun h => ⟨(of_jet_eq c).2 h.andE₁, (of_jet_eq c).2 h.andE₂⟩,
     fun h => .andI ((of_jet_eq c).1 h.1) ((of_jet_eq c).1 h.2)⟩
  have h₂ : (1 : Jet c) + 1 = 2 := by ring
  have h₄ : (2 : Jet c) + 2 = 4 := by ring
  have h₆ : (4 : Jet c) + 2 = 6 := by ring
  have cube (v : Jet c) : v ^ 3 = v * v * v := by ring
  unfold jetPolynomialIdentities
  dsimp only
  refine (read _ _ _ _).trans ?_
  simp only [of_jet_mul,of_jet_add,of_jet_neg,of_jet_one,polynomialIdentities,
    RationalMap.H,RationalMap.K,h₂,h₄,h₆,cube,_root_.pow_two,_root_.sub_eq_add_neg]

theorem jet_polynomial_test_iff (a z A B C : PTm n) :
    (Γ ⊢[PRAAx] jetPolynomialTest c.q c.F c.R c.S c.N a z A B C) ↔
      jetPolynomialCertificate c a z A B C :=
  jet_polynomial_identities_iff (atLength c (succ c.N))
    (jetConst c.q c.F (succ c.N) a) (indeterminateJet c.q c.F c.R c.S (succ c.N))
    (jetConst c.q c.F (succ c.N) z) A B C (polyDerivative c.q c.F (succ c.N) A)
    (polyDerivative c.q c.F (succ c.N) B) (polyDerivative c.q c.F (succ c.N) C)

#print axioms jet_polynomial_identities_iff
#print axioms jet_polynomial_test_iff

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
