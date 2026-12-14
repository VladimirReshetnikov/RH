import IPRADerivations.Algebra.DividedPowers.OrdinaryExpression
import IPRADerivations.Algebra.DividedPowers.OrdinaryInverse

/-! # A polynomial program for addition of two translated points

Use the same inverse in both formulas and take its square and cube to
remove the two denominators. Both numerators use exactly the
polynomials in the divided-power proof. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open Euler

omit [Coefficients] in
private theorem map_numX {U V : Type} (f : U → V) (a x y z w : U) :
    (numXExpr a x y z w).map f = numXExpr (f a) (f x) (f y) (f z) (f w) := rfl

def addX (q F R S N a x y z w : PTm n) :=
  let I := inverseProduct q F R S N x z
  let mul := jetMul q F R S N
  mul (mul I I) (jetExpr q F R S N (numXExpr (jetConst q F N a) x y z w))

theorem subst_addX {m : ℕ} (σ : Fin n → PTm m) (q F R S N a x y z w : PTm n) :
    Syn.subst σ (addX q F R S N a x y z w) =
      addX (Syn.subst σ q) (Syn.subst σ F) (Syn.subst σ R) (Syn.subst σ S) (Syn.subst σ N)
        (Syn.subst σ a) (Syn.subst σ x) (Syn.subst σ y) (Syn.subst σ z) (Syn.subst σ w) := by
  simp only [addX, subst_jetMul, subst_inverseProduct, subst_jetExpr, map_numX, subst_jetConst]

omit [Coefficients] in
private theorem map_numY {U V : Type} (f : U → V) (a x y z w : U) :
    (numYExpr a x y z w).map f = numYExpr (f a) (f x) (f y) (f z) (f w) := rfl

def addY (q F R S N a x y z w : PTm n) :=
  let I := inverseProduct q F R S N x z
  let mul := jetMul q F R S N
  mul (mul (mul I I) I) (jetExpr q F R S N (numYExpr (jetConst q F N a) x y z w))

theorem subst_addY {m : ℕ} (σ : Fin n → PTm m) (q F R S N a x y z w : PTm n) :
    Syn.subst σ (addY q F R S N a x y z w) =
      addY (Syn.subst σ q) (Syn.subst σ F) (Syn.subst σ R) (Syn.subst σ S) (Syn.subst σ N)
        (Syn.subst σ a) (Syn.subst σ x) (Syn.subst σ y) (Syn.subst σ z) (Syn.subst σ w) := by
  simp only [addY, subst_jetMul, subst_inverseProduct, subst_jetExpr, map_numY, subst_jetConst]

variable [ModularCoefficients] (c : TableContext Γ)

theorem of_jet_addX (a x y z w : PTm n) :
    let j := ofJet c
    let I := inverseProduct c.q c.F c.R c.S c.N x z
    let A := jetConst c.q c.F c.N a
    j (addX c.q c.F c.R c.S c.N a x y z w) =
      j I ^ 2 * numX (j A) (j x) (j y) (j z) (j w) := by
  simp only [addX, of_jet_mul, of_jet_expr, value_numX, pow_two]

theorem of_jet_addY (a x y z w : PTm n) :
    let j := ofJet c
    let I := inverseProduct c.q c.F c.R c.S c.N x z
    let A := jetConst c.q c.F c.N a
    j (addY c.q c.F c.R c.S c.N a x y z w) =
      j I ^ 3 * numY (j A) (j x) (j y) (j z) (j w) := by
  simp only [addY, of_jet_mul, of_jet_expr, value_numY, _root_.pow_succ _ 2, pow_two]

#print axioms subst_addX
#print axioms subst_addY
#print axioms of_jet_addX
#print axioms of_jet_addY

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
