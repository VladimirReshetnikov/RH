import IPRADerivations.Algebra.DividedPowers.OrdinaryMultipleVelocity
import IPRADerivations.Algebra.FiniteSeries.CubicInitial

/-! # Multiplication by `m` has speed `m T`, by induction in iPRA

The point iteration starts at the formal point `(U, T)` and adds it
`j` times. The induction predicate is one quantifier-free formula: the
point is on the curve, and its two Euler velocities, weighted by
`w = 1 + 3U² − aT`, are `(j + 1) T` times the vector field of the curve.
The step is `multiple_velocity_step` in the context of the induction. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TableRing (atLength)
open Coefficients
open Euler (Velocity)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- `Z² + A X Z`. -/
def curveLeft (q F R S N A X Z : PTm n) :=
  jetAdd q F N (jetMul q F R S N Z Z) (jetMul q F R S N (jetMul q F R S N A X) Z)

/-- `X + X³`. -/
def curveRight (q F R S N X : PTm n) :=
  jetAdd q F N X (jetMul q F R S N X (jetMul q F R S N X X))

/-- `1 + 3 U² − A Y`. -/
def weightTable (q F R S N A U Y : PTm n) :=
  let UU := jetMul q F R S N U U
  jetAdd q F N (jetAdd q F N (jetUnit q F R S N) (jetAdd q F N UU (jetAdd q F N UU UU)))
    (jetScale q F N (pred q) (jetMul q F R S N A Y))

/-- `M Y (2 Z + A X)`. -/
def velocityX (q F R S N A M Y X Z : PTm n) :=
  jetMul q F R S N (jetMul q F R S N M Y) (jetAdd q F N (jetAdd q F N Z Z) (jetMul q F R S N A X))

/-- `M Y (1 + 3 X² − A Z)`. -/
def velocityY (q F R S N A M Y X Z : PTm n) :=
  let XX := jetMul q F R S N X X
  jetMul q F R S N (jetMul q F R S N M Y)
    (jetAdd q F N (jetAdd q F N (jetUnit q F R S N) (jetAdd q F N XX (jetAdd q F N XX XX)))
      (jetScale q F N (pred q) (jetMul q F R S N A Z)))

ipra_subst curveLeft [subst_jetAdd,subst_jetMul]
ipra_subst curveRight [subst_jetAdd,subst_jetMul]
ipra_subst weightTable [subst_jetAdd,subst_jetMul,subst_jetUnit,subst_jetScale,PTm.subst_pred]
ipra_subst velocityX [subst_jetAdd,subst_jetMul]
ipra_subst velocityY [subst_jetAdd,subst_jetMul,subst_jetUnit,subst_jetScale,PTm.subst_pred]

/-- The induction predicate for the point `(X, Z)` at speed `succ m` times `Y`. -/
def motionFm (q F R S N a U Y X Z m : PTm n) : Fm PTm n :=
  let red := jetAct q F R S N (coeffUnit q F R S)
  let A := jetConst q F N a
  let W := weightTable q F R S N A U Y
  let M := jetConst q F N (coeffScalar q F R S (succ m))
  (red (curveLeft q F R S N A X Z) ≐ red (curveRight q F R S N X)) ⋏
  (red (jetMul q F R S N W (jetEuler q F N X)) ≐ red (velocityX q F R S N A M Y X Z)) ⋏
  (red (jetMul q F R S N W (jetEuler q F N Z)) ≐ red (velocityY q F R S N A M Y X Z))

ipra_subst motionFm [subst_jetAct,subst_coeffUnit,subst_jetConst,subst_coeffScalar,subst_curveLeft,
  subst_curveRight,subst_weightTable,subst_velocityX,subst_velocityY,subst_jetMul,subst_jetEuler]

omit [Coefficients] in
/-- The same table context after one universal variable is opened in an induction step. -/
def stepContext (c : TableContext Γ) (φ : Fm PTm (n+1)) : TableContext (φ :: Γ.map Fm.shift) where
  q := Syn.shift c.q
  F := Syn.shift c.F
  R := Syn.shift c.R
  S := Syn.shift c.S
  N := Syn.shift c.N
  hq := by simpa [Syn.shift] using (Order.shift_le c.hq).wk
  hF := by simpa [Syn.shift] using (Order.shift_le c.hF).wk
  hR := by simpa only [Syn.shift,pw,subst_ap2] using (Order.shift_lt c.hR).wk

variable [ModularCoefficients] (c : TableContext Γ)

/-- The predicate formula is equivalent to the curve equation and the weighted velocity. -/
theorem motion_iff (a U Y X Z m : PTm n) :
    (Γ ⊢[PRAAx] motionFm c.q c.F c.R c.S c.N a U Y X Z m) ↔
      (ofJet c Z ^ 2 + constant c a * ofJet c X * ofJet c Z = ofJet c X + ofJet c X ^ 3 ∧
        Velocity (fun t => (1 + 3 * ofJet c U ^ 2 - constant c a * ofJet c Y) * eulerD c t)
          (constant c a) (ofJet c X) (ofJet c Z) (scalarJet c (succ m) * ofJet c Y)) := by
  have w : ofJet c (weightTable c.q c.F c.R c.S c.N (jetConst c.q c.F c.N a) U Y) =
      1 + 3 * ofJet c U ^ 2 - constant c a * ofJet c Y := by
    simp only [weightTable, of_jet_add, of_jet_mul, of_jet_neg, of_jet_one]
    unfold constant
    ring
  have cl : ofJet c (curveLeft c.q c.F c.R c.S c.N (jetConst c.q c.F c.N a) X Z) =
      ofJet c Z ^ 2 + constant c a * ofJet c X * ofJet c Z := by
    simp only [curveLeft, of_jet_add, of_jet_mul]
    unfold constant
    ring
  have cr : ofJet c (curveRight c.q c.F c.R c.S c.N X) = ofJet c X + ofJet c X ^ 3 := by
    simp only [curveRight, of_jet_add, of_jet_mul]
    ring
  have vx : ofJet c (velocityX c.q c.F c.R c.S c.N (jetConst c.q c.F c.N a)
        (jetConst c.q c.F c.N (coeffScalar c.q c.F c.R c.S (succ m))) Y X Z) =
      scalarJet c (succ m) * ofJet c Y * (2 * ofJet c Z + constant c a * ofJet c X) := by
    simp only [velocityX, of_jet_add, of_jet_mul]
    unfold scalarJet constant
    ring
  have vy : ofJet c (velocityY c.q c.F c.R c.S c.N (jetConst c.q c.F c.N a)
        (jetConst c.q c.F c.N (coeffScalar c.q c.F c.R c.S (succ m))) Y X Z) =
      scalarJet c (succ m) * ofJet c Y * (1 + 3 * ofJet c X ^ 2 - constant c a * ofJet c Z) := by
    simp only [velocityY, of_jet_add, of_jet_mul, of_jet_neg, of_jet_one]
    unfold scalarJet constant
    ring
  have ex : ∀ T, ofJet c (jetMul c.q c.F c.R c.S c.N
      (weightTable c.q c.F c.R c.S c.N (jetConst c.q c.F c.N a) U Y) (jetEuler c.q c.F c.N T)) =
      (1 + 3 * ofJet c U ^ 2 - constant c a * ofJet c Y) * eulerD c (ofJet c T) := by
    intro T
    rw [of_jet_mul, w]
    rfl
  unfold motionFm
  simp only
  constructor
  · intro h
    have e1 := (of_jet_eq c).mpr h.andE₁
    have e2 := (of_jet_eq c).mpr h.andE₂.andE₁
    have e3 := (of_jet_eq c).mpr h.andE₂.andE₂
    rw [cl, cr] at e1
    rw [ex, vx] at e2
    rw [ex, vy] at e3
    refine ⟨e1, ?_, ?_⟩
    · beta_reduce
      linear_combination e2
    · beta_reduce
      linear_combination e3
  · rintro ⟨h1, h2, h3⟩
    beta_reduce at h2 h3
    refine .andI ((of_jet_eq c).mp ?_) (.andI ((of_jet_eq c).mp ?_) ((of_jet_eq c).mp ?_))
    · rw [cl, cr]
      exact h1
    · rw [ex, vx]
      linear_combination h2
    · rw [ex, vy]
      linear_combination h3

#print axioms motion_iff

/-- The `j`-th point of the iteration, that is `(j + 1)` times the formal point, is on the
curve and has weighted Euler velocity `(j + 1) T`. -/
theorem multiple_motion (a j : PTm n) :
    Γ ⊢[PRAAx] motionFm c.q c.F c.R c.S (succ c.N) a (cubicIteration c.q c.F c.R c.S c.N a c.N)
      (indeterminateJet c.q c.F c.R c.S (succ c.N))
      (fstT (pointIteration c.q c.F c.R c.S (succ c.N) a (cubicIteration c.q c.F c.R c.S c.N a c.N)
        (indeterminateJet c.q c.F c.R c.S (succ c.N)) j))
      (sndT (pointIteration c.q c.F c.R c.S (succ c.N) a (cubicIteration c.q c.F c.R c.S c.N a c.N)
        (indeterminateJet c.q c.F c.R c.S (succ c.N)) j)) j := by
  let b := atLength c (succ c.N)
  have pos := table_modulus_pos c
  have hU : Γ ⊢[PRAAx] entry (cubicIteration c.q c.F c.R c.S c.N a c.N) zero ≐ coeffZero c.q c.F :=
    cubic_iteration_initial _ _ _ _ _ _ _ pos
  have hb : Γ ⊢[PRAAx] le one (succ c.N) := Common.one_le_succ c.N
  have base : Γ ⊢[PRAAx] motionFm c.q c.F c.R c.S (succ c.N) a
      (cubicIteration c.q c.F c.R c.S c.N a c.N) (indeterminateJet c.q c.F c.R c.S (succ c.N))
      (cubicIteration c.q c.F c.R c.S c.N a c.N) (indeterminateJet c.q c.F c.R c.S (succ c.N)) zero := by
    have hc := ordinary_cubic c a
    have hv := formal_point_velocity c a
    simp only at hc hv
    refine (motion_iff b a _ _ _ _ zero).mpr ⟨hc, ?_⟩
    rw [scalar_jet_one b, _root_.one_mul]
    exact hv
  ipra_induct j using [subst_motionFm,subst_pointIteration,subst_cubicIteration,subst_indeterminateJet]
  · ipra_rw [point_iteration_zero,fst_pair,snd_pair] using [subst_motionFm]
    exact base
  · ipra_step [ih] with [base,hU,hb] using [subst_motionFm,subst_pointIteration,subst_cubicIteration,
      subst_indeterminateJet,subst_entry,subst_coeffZero]
    ipra_rw [point_iteration_succ] using [subst_motionFm]
    unfold addPair
    ipra_rw [fst_pair,snd_pair] using [subst_motionFm]
    have f := (motion_iff (stepContext b _) (Syn.shift a) _ _ _ _ zero).mp base
    have g := (motion_iff (stepContext b _) (Syn.shift a) _ _ _ _ (var 0)).mp ih
    obtain ⟨fc, fv⟩ := f
    rw [scalar_jet_one, _root_.one_mul] at fv
    exact (motion_iff (stepContext b _) (Syn.shift a) _ _ _ _ (succ (var 0))).mpr
      (multiple_velocity_step (stepContext b _) (Syn.shift a) _ _ _ _ (var 0) _ hb hU fc fv g.1 g.2)

#print axioms multiple_motion

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
