import IPRADerivations.Algebra.DividedPowers.OrdinaryMultipleIteration
import IPRADerivations.Algebra.DividedPowers.OrdinarySum
import IPRADerivations.Algebra.DividedPowers.OrdinaryRestriction
import IPRADerivations.Algebra.FiniteSeries.UnitAction

/-! # Multiples of the formal point stay at the origin

Every multiple `[j]P` of the formal point `P = (x(T), T)` of
`y² + a x y = x + x³` has both coordinates with zero constant term (after
reduction by the unit). Restrict to jets of length one, the constants:
there the formal point is `(0, 0)`, and the addition formulas
(`map_addition`) send `(0, 0) + (0, 0)` to `(numX, numY)(a, 0, 0, 0, 0) = 0`.
By induction over the iteration index. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients
open TableRing (atLength)
open Euler

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both coordinates of a pair have zero constant term after reduction. -/
def originFm (q F R S P : PTm n) : Fm PTm n :=
  let red := jetAct q F R S one (coeffUnit q F R S)
  (red (fstT P) ≐ red (jetZero q F one)) ⋏ (red (sndT P) ≐ red (jetZero q F one))
omit [Coefficients] in
ipra_subst originFm [subst_jetAct,subst_coeffUnit,subst_jetZero]

variable [ModularCoefficients]

theorem origin_iff (c : TableContext Γ) (P : PTm n) :
    (Γ ⊢[PRAAx] originFm c.q c.F c.R c.S P) ↔
      (ofJet (atLength c one) (fstT P) = 0 ∧ ofJet (atLength c one) (sndT P) = 0) := by
  constructor
  · intro h
    exact ⟨(of_jet_eq (atLength c one)).2 h.andE₁, (of_jet_eq (atLength c one)).2 h.andE₂⟩
  · intro h
    exact .andI ((of_jet_eq (atLength c one)).1 h.1) ((of_jet_eq (atLength c one)).1 h.2)

/-- A jet with zero constant term is zero among constants. -/
theorem zero_at_one (c : TableContext Γ) (Z : PTm n) (hz : Γ ⊢[PRAAx] entry Z zero ≐ coeffZero c.q c.F) :
    ofJet (atLength c one) Z = 0 := by
  rw [← of_jet_zero]
  refine (of_jet_eq (atLength c one)).2 ?_
  refine sequence_congr_bounded jetActBody jetActBody _ _ _ ?_
  ipra_enter [hi] with [hz] using [subst_jetActData]
  refine (jet_act_body _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_act_body _ _ _ _ _ _ _).eqSymm)
  have i0 : _ ⊢[PRAAx] var 0 ≐ zero := le_antisymm (Common.le_of_lt_succ hi) (zero_le _)
  refine mul_pair_congr _ _ _ _ (.eqRefl _) ?_
  exact (entry_congr (.eqRefl _) i0).eqTrans (hz.eqTrans
    (jet_zero_at _ _ _ _ (Common.lt_succ_of_le (zero_le _))).eqSymm |>.eqTrans
    (entry_congr (.eqRefl _) i0.eqSymm))

omit [Coefficients] [ModularCoefficients] in
private theorem addition_at_origin {B : Type} [CommRing B] (a : B) {x y z w : B}
    (hx : x = 0) (hy : y = 0) (hz : z = 0) (hw : w = 0) :
    den x z ^ 2 * 0 = numX a x y z w ∧ den x z ^ 3 * 0 = numY a x y z w := by
  simp [hx, hy, hz, hw, numX, numY]

/-- Every multiple of the formal point has zero constant terms. -/
theorem multiple_origin (c : TableContext Γ) (a j : PTm n) :
    Γ ⊢[PRAAx] originFm c.q c.F c.R c.S
      (pointIteration c.q c.F c.R c.S (succ c.N) a (cubicIteration c.q c.F c.R c.S c.N a c.N)
        (indeterminateJet c.q c.F c.R c.S (succ c.N)) j) := by
  let b := atLength c (succ c.N)
  have pos := table_modulus_pos c
  have hU : Γ ⊢[PRAAx] entry (cubicIteration c.q c.F c.R c.S c.N a c.N) zero ≐ coeffZero c.q c.F :=
    cubic_iteration_initial _ _ _ _ _ _ _ pos
  have hT : Γ ⊢[PRAAx] entry (indeterminateJet c.q c.F c.R c.S (succ c.N)) zero ≐ coeffZero c.q c.F :=
    jet_monomial_miss _ _ _ _ _ _ (Common.lt_succ_of_le (zero_le _))
      (.impI (succ_ne_zero (a := zero) Prf.hyp0))
  have hb : Γ ⊢[PRAAx] le one (succ c.N) := Common.one_le_succ c.N
  ipra_induct j using [subst_originFm,subst_pointIteration,subst_cubicIteration,subst_indeterminateJet]
  · ipra_rw [point_iteration_zero] using [subst_originFm]
    refine (origin_iff b _).mpr ⟨?_, ?_⟩
    · exact (congrArg (ofJet (atLength b one)) (by rfl)).trans
        ((of_jet_congr _ (fst_pair _ _)).trans (zero_at_one b _ hU))
    · exact (of_jet_congr _ (snd_pair _ _)).trans (zero_at_one b _ hT)
  · ipra_step [ih] with [hU,hT,hb] using [subst_originFm,subst_pointIteration,subst_cubicIteration,
      subst_indeterminateJet,subst_entry,subst_coeffZero]
    ipra_rw [point_iteration_succ] using [subst_originFm]
    unfold addPair
    have g := (origin_iff (stepContext b _) _).mp ih
    refine (origin_iff (stepContext b _) _).mpr ?_
    rw [of_jet_congr _ (fst_pair _ _), of_jet_congr _ (snd_pair _ _)]
    have vU := zero_at_one (stepContext b _) _ hU
    have vT := zero_at_one (stepContext b _) _ hT
    exact map_addition (stepContext b _) (restrictJet (stepContext b _) one hb) _ _ _ _ _ 0 0 hb hU
      (addition_at_origin _ vU vT g.1 g.2)

#print axioms origin_iff
#print axioms zero_at_one
#print axioms multiple_origin

/-- The first coordinate of a sum is fixed by the unit. -/
theorem addX_fixed (c : TableContext Γ) (a X Y Z W : PTm n) :
    let A := addX c.q c.F c.R c.S c.N a X Y Z W
    Γ ⊢[PRAAx] reduceTable c A ≐ A := by
  have pos := table_modulus_pos c
  refine (jet_const_mul _ _ _ _ _ _ _ pos).eqSymm.eqTrans ?_
  refine (jet_mul_comm _ _ _ _ _ _ _ pos c.hF).eqTrans ?_
  unfold addX
  refine jet_mul_unit_left _ _ _ _ _ _ _ c.hq c.hF c.hR ?_
  refine jet_mul_unit_left _ _ _ _ _ _ _ c.hq c.hF c.hR ?_
  exact (jet_mul_comm _ _ _ _ _ _ _ pos c.hF).eqTrans
    (jet_power_unit _ _ _ _ _ _ _ c.hq c.hF c.hR)

/-- A multiple `[succ j]P` of the formal point has first coordinate fixed by the unit and with
zero constant term. -/
theorem multiple_x_origin (c : TableContext Γ) (a j : PTm n) :
    let P := pointIteration c.q c.F c.R c.S (succ c.N) a (cubicIteration c.q c.F c.R c.S c.N a c.N)
      (indeterminateJet c.q c.F c.R c.S (succ c.N)) (succ j)
    (Γ ⊢[PRAAx] jetAct c.q c.F c.R c.S (succ c.N) (coeffUnit c.q c.F c.R c.S) (fstT P) ≐ fstT P) ∧
      (Γ ⊢[PRAAx] entry (fstT P) zero ≐ coeffZero c.q c.F) := by
  intro P
  let b := atLength c (succ c.N)
  have split : Γ ⊢[PRAAx] fstT P ≐ addX c.q c.F c.R c.S (succ c.N) a
      (cubicIteration c.q c.F c.R c.S c.N a c.N) (indeterminateJet c.q c.F c.R c.S (succ c.N))
      (fstT (pointIteration c.q c.F c.R c.S (succ c.N) a (cubicIteration c.q c.F c.R c.S c.N a c.N)
        (indeterminateJet c.q c.F c.R c.S (succ c.N)) j))
      (sndT (pointIteration c.q c.F c.R c.S (succ c.N) a (cubicIteration c.q c.F c.R c.S c.N a c.N)
        (indeterminateJet c.q c.F c.R c.S (succ c.N)) j)) :=
    (congrFst (point_iteration_succ _ _ _ _ _ _ _ _ _)).eqTrans (fst_pair _ _)
  have fix : Γ ⊢[PRAAx] jetAct c.q c.F c.R c.S (succ c.N) (coeffUnit c.q c.F c.R c.S) (fstT P) ≐ fstT P :=
    (jet_act_congr _ _ _ _ _ (.eqRefl _) split).eqTrans ((addX_fixed b a _ _ _ _).eqTrans split.eqSymm)
  refine ⟨fix, ?_⟩
  have o := (origin_iff b P).mp (multiple_origin c a (succ j))
  have r := (of_jet_eq (atLength b one)).1 (o.1.trans (of_jet_zero (atLength b one)).symm)
  have h0 : Γ ⊢[PRAAx] lt zero one := le_refl _
  have hN : Γ ⊢[PRAAx] lt zero (succ c.N) := Common.lt_succ_of_le (zero_le _)
  have reduced : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) (entry (fstT P) zero) ≐
      coeffZero c.q c.F :=
    (jet_act_at _ _ _ _ _ _ _ _ h0).eqSymm.eqTrans ((entry_congr r (.eqRefl _)).eqTrans
      ((jet_act_at _ _ _ _ _ _ _ _ h0).eqTrans ((mul_pair_congr _ _ _ _ (.eqRefl _)
        (jet_zero_at _ _ _ _ h0)).eqTrans (empty_product _ _ _ _ _))))
  exact (jet_act_at _ _ _ _ _ _ _ _ hN).eqSymm.eqTrans (entry_congr fix (.eqRefl _)) |>.eqSymm.eqTrans reduced

#print axioms addX_fixed
#print axioms multiple_x_origin

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
