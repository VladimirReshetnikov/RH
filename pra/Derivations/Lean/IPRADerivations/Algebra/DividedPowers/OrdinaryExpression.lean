import IPRADerivations.Algebra.DividedPowers.OrdinaryRing
import IPRADerivations.Algebra.DividedPowers.EulerExpressions

/-! # Evaluate the fixed polynomials of the addition law on ordinary jets

The same expressions represent the numerators on both sides of
the derivative comparison. Products here are Cauchy products. -/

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

def jetExpr (q F R S N : PTm n) : SeriesExpr (PTm n) → PTm n
  | .atom X => X
  | .unit => jetUnit q F R S N
  | .sum e f => jetAdd q F N (jetExpr q F R S N e) (jetExpr q F R S N f)
  | .neg e => jetScale q F N (pred q) (jetExpr q F R S N e)
  | .prod e f => jetMul q F R S N (jetExpr q F R S N e) (jetExpr q F R S N f)

theorem subst_jetExpr {m : ℕ} (σ : Fin n → PTm m) (q F R S N : PTm n) (e : SeriesExpr (PTm n)) :
    Syn.subst σ (jetExpr q F R S N e) = jetExpr (Syn.subst σ q) (Syn.subst σ F)
      (Syn.subst σ R) (Syn.subst σ S) (Syn.subst σ N) (e.map (Syn.subst σ)) := by
  induction e <;> simp only [jetExpr, SeriesExpr.map, subst_jetUnit, subst_jetAdd,
    subst_jetScale, subst_jetMul, PTm.subst_pred, *]

variable [ModularCoefficients] (c : TableContext Γ)

theorem of_jet_expr (e : SeriesExpr (PTm n)) :
    ofJet c (jetExpr c.q c.F c.R c.S c.N e) = e.value (ofJet c) := by
  induction e with
  | atom => rfl
  | unit => rfl
  | sum _ _ ih ik => rw [jetExpr, of_jet_add, ih, ik, SeriesExpr.value]
  | neg _ ih => rw [jetExpr, of_jet_neg, ih, SeriesExpr.value]
  | prod _ _ ih ik => rw [jetExpr, of_jet_mul, ih, ik, SeriesExpr.value]

open Euler

omit [Coefficients] [ModularCoefficients] in
theorem value_numX {T A : Type} [CommRing A] (v : T → A) (a x y z w : T) :
    (numXExpr a x y z w).value v = numX (v a) (v x) (v y) (v z) (v w) := by
  change (1 + v x * v z) * (v x + v z) + (1 + 1) * (v y * v w) +
    v a * (v x * v w + v y * v z) + v a * v a * (v x * v z) = _
  unfold numX
  ring

omit [Coefficients] [ModularCoefficients] in
theorem value_numY {T A : Type} [CommRing A] (v : T → A) (a x y z w : T) :
    (numYExpr a x y z w).value v = numY (v a) (v x) (v y) (v z) (v w) := by
  change (1 + -(v x * v z)) * ((1 + v x * v z) * (v y + v w) + -(v a * (v y * v w))) +
    ((1 + 1 + 1 + v x * v z) * (v x + v z) + v a * v a * (v x * v z)) *
      (v x * v w + v z * v y + v a * (v x * v z)) = _
  unfold numY den
  ring

#print axioms subst_jetExpr
#print axioms of_jet_expr
#print axioms value_numX
#print axioms value_numY

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
