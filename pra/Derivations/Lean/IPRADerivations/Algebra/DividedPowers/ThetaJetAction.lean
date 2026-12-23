import IPRADerivations.Algebra.DividedPowers.OrdinaryTaylorComposition
import IPRADerivations.Algebra.DividedPowers.ThetaActionExpressions
import IPRADerivations.Algebra.DividedPowers.ThetaMotionCoordinates
import IPRADerivations.Algebra.DividedPowers.RationalAction
import IPRADerivations.Algebra.FiniteSeries.ConstantCoefficient
import IPRADerivations.Algebra.FiniteSeries.EvaluationOrigin
import IPRADerivations.Algebra.FiniteSeries.CubicInitial

/-! # The parameter action computed from a theta polynomial

First substitute the outer cubic coordinate into the denominator and
its first three derivatives. At the actual parameter these four jets
give precisely the inputs to the two cleared coordinate equations. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients ThetaCoordinates TableRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def thetaAction (q F R S d a k m P e w : PTm n) :=
  let N := succ d
  let U := cubicIteration q F R S d a d
  let K := jetConst q F N
  let J := jetExpr q F R S N
  let E i := taylorAt jetEntry q F R S N i U
  let dP := polyDerivative q F (succ (succ m)) P
  let ddP := polyDerivative q F (succ m) dP
  let D := E (succ (succ (succ m))) P
  let D₁ := E (succ (succ m)) dP
  let D₂ := E (succ m) ddP
  let D₃ := E m (polyDerivative q F m ddP)
  let L := K (coeffScalar q F R S k)
  let A := J (coordinateExpr (K a) L (K e) (K w) U D D₁ D₂)
  let C := J (velocityExpr (K a) L (K w) U D D₁ D₂ D₃)
  rationalAction q F R S d a U A (jetMul q F R S N D D) C

omit [Coefficients] in
ipra_subst thetaAction [subst_rationalAction, subst_jetMul, subst_cubicIteration, subst_jetExpr,
  map_coordinateExpr, map_velocityExpr, subst_jetConst, subst_coeffScalar,
  subst_taylorAt, subst_polyDerivative]

variable [ModularCoefficients] (c : TableContext Γ)

theorem theta_action_of_coordinates (a z k m P e w X Y : PTm n)
    (hd : Γ ⊢[PRAAx] le one c.N) (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) Y one)
    (recover : Γ ⊢[PRAAx] X ≐ evalJet c.q c.F c.R c.S c.N (succ c.N) Y
      (cubicIteration c.q c.F c.R c.S c.N a c.N))
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit c.q c.F c.R c.S)
    (h :
      let N := succ c.N
      let j := ofJet (atLength c N)
      let K v := j (jetConst c.q c.F N v)
      let Z v := j (jetRescale c.q c.F c.R c.S N z v)
      let E i Q := j (taylorAt jetEntry c.q c.F c.R c.S N i X Q)
      let dP := polyDerivative c.q c.F (succ (succ m)) P
      let ddP := polyDerivative c.q c.F (succ m) dP
      cleared (K a) (K (coeffScalar c.q c.F c.R c.S k)) (K e) (K w)
        (j X) (j Y) (Z X) (Z Y)
        (E (succ (succ (succ m))) P) (E (succ (succ m)) dP) (E (succ m) ddP)
        (E m (polyDerivative c.q c.F m ddP))) :
    Γ ⊢[PRAAx] jetRescale c.q c.F c.R c.S (succ c.N) z Y ≐
      evalJet c.q c.F c.R c.S c.N (succ c.N) Y (thetaAction c.q c.F c.R c.S c.N a k m P e w) := by
  let N := succ c.N
  let b := atLength c N
  let U := cubicIteration c.q c.F c.R c.S c.N a c.N
  let K := jetConst c.q c.F N
  let J := jetExpr c.q c.F c.R c.S N
  let E i := taylorAt jetEntry c.q c.F c.R c.S N i U
  let dP := polyDerivative c.q c.F (succ (succ m)) P
  let ddP := polyDerivative c.q c.F (succ m) dP
  let D := E (succ (succ (succ m))) P
  let D₁ := E (succ (succ m)) dP
  let D₂ := E (succ m) ddP
  let D₃ := E m (polyDerivative c.q c.F m ddP)
  let l := coeffScalar c.q c.F c.R c.S k
  let A := J (coordinateExpr (K a) (K l) (K e) (K w) U D D₁ D₂)
  let B := jetMul c.q c.F c.R c.S N D D
  let C := J (velocityExpr (K a) (K l) (K w) U D D₁ D₂ D₃)
  have hu := cubic_iteration_initial c.q c.F c.R c.S c.N a c.N (table_modulus_pos c)
  have unit : Γ ⊢[PRAAx] entry D zero ≐ coeffUnit c.q c.F c.R c.S :=
    eval_jet_unit_at_zero _ _ _ _ (succ (succ m)) _ _ _ c.hq c.hF c.hR hu hP
  refine rational_action_under_evaluation c a X Y U z A B C hd odd low recover
    (jet_mul_unit_at_zero _ _ _ _ _ _ _ c.hq c.hF c.hR (Common.one_le_succ _) unit unit) ?_
  let j := ofJet b
  let Z v := j (jetRescale c.q c.F c.R c.S N z v)
  let g := evaluation c Y low
  let f v := g (j v)
  have ax : f A = f (K w) ^ 2 *
      numerator (f (K a)) (f (K l)) (f (K e)) (f U) (f D) (f D₁) (f D₂) :=
    (hom_jet_expr b g (coordinateExpr (K a) (K l) (K e) (K w) U D D₁ D₂)).trans
      (value_coordinateExpr f _ _ _ _ _ _ _ _)
  have bx : f B = f D ^ 2 := (map_mul g (j D) (j D)).trans (pow_two _).symm
  have cx : f C = f (K w) ^ 3 *
      (f D ^ 2 * numeratorX (f (K a)) (f (K l)) (f (K e)) (f U) (f D) (f D₁) (f D₂) (f D₃) -
        2 * f D₁ * f D * numerator (f (K a)) (f (K l)) (f (K e)) (f U) (f D) (f D₁) (f D₂)) :=
    (hom_jet_expr b g (velocityExpr (K a) (K l) (K w) U D D₁ D₂ D₃)).trans
      (value_velocityExpr f (f (K e)) _ _ _ _ _ _ _ _)
  have const (v : PTm n) : f (K v) = j (K v) := evaluation_const c Y low v
  have u : f U = j X := of_jet_congr b recover.eqSymm
  have ev (i Q : PTm n) : f (E i Q) = j (taylorAt jetEntry c.q c.F c.R c.S N i X Q) :=
    evaluation_taylor c jetEntry Y U X i Q low recover
  change f B * Z X = f A ∧ f B ^ 2 * (2 * Z Y + j (K a) * Z X) = f C * (2 * j Y + j (K a) * j X)
  rw [ax, bx, cx, const w, const a, const l, const e, u]
  unfold D D₁ D₂ D₃
  simp only [ev]
  exact h

#print axioms subst_thetaAction
#print axioms theta_action_of_coordinates

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
