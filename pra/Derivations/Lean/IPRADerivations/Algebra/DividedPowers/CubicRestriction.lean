import IPRADerivations.Algebra.DividedPowers.OrdinaryRestriction
import IPRADerivations.Algebra.DividedPowers.CubicIterationMap

/-! # Restriction of the recovered cubic coordinate

At a shorter length each iteration gives the same class. At the
requested degree the cubic equation makes the iterate stationary. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open TableRing (atLength)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  (c : TableContext Γ)

theorem cubic_restrict_step (a i X Z : PTm n) (hi : Γ ⊢[PRAAx] le i c.N)
    (eq : ofJet (atLength c i) X = ofJet (atLength c i) Z) :
    let Y := indeterminateJet c.q c.F c.R c.S
    ofJet (atLength c i) (cubicStep c.q c.F c.R c.S c.N a (Y c.N) X) =
      ofJet (atLength c i) (cubicStep c.q c.F c.R c.S i a (Y i) Z) := by
  intro Y
  rw [← restrict_jet c i hi,of_jet_cubic_step,of_jet_cubic_step]
  simp only [Y,map_add,map_mul,map_neg,restrict_constant,restrict_indeterminate]
  rw [restrict_jet,eq]

theorem cubic_restrict_same (a e j : PTm n) (he : Γ ⊢[PRAAx] le e c.N) :
    let t := atLength c (succ e)
    ofJet t (cubicIteration c.q c.F c.R c.S c.N a j) =
      ofJet t (cubicIteration c.q c.F c.R c.S e a j) := by
  intro t
  apply (of_jet_eq t).mpr
  dsimp only [reduceTable,t,atLength]
  ipra_induct j using [subst_jetAct,subst_coeffUnit,subst_cubicIteration]
  · ipra_rw [cubic_iteration_zero,cubic_iteration_zero] using [subst_jetAct]
    exact (of_jet_eq t).mp (congrArg Jet.mk
      (TableRing.of_table_sequence_long t _ (succ c.N) _ (Common.lt_succ_of_le he)))
  · ipra_step [ih] with [he] using [subst_jetAct,subst_coeffUnit,subst_cubicIteration]
    ipra_rw [cubic_iteration_succ,cubic_iteration_succ] using [subst_jetAct]
    refine (of_jet_eq (atLength (withIndex c _) (succ (Syn.shift e)))).mp ?_
    exact cubic_restrict_step (atLength (withIndex c _) (succ (Syn.shift c.N))) (Syn.shift a)
      (succ (Syn.shift e)) _ _ (Common.lt_succ_of_le he) ((of_jet_eq _).mpr ih)

theorem cubic_step_stationary (a X : PTm n) :
    let t := atLength c (succ c.N)
    let U := cubicIteration c.q c.F c.R c.S c.N a c.N
    let Y := indeterminateJet c.q c.F c.R c.S (succ c.N)
    ofJet t X = ofJet t U →
      ofJet t (cubicStep c.q c.F c.R c.S (succ c.N) a Y X) = ofJet t U := by
  intro t U Y eq
  rw [of_jet_cubic_step,eq]
  have h : ofJet t Y ^ 2 + constant t a * ofJet t U * ofJet t Y =
      ofJet t U + ofJet t U ^ 3 := ordinary_cubic c a
  linear_combination h

theorem cubic_extra_iterations (a j : PTm n) :
    let t := atLength c (succ c.N)
    ofJet t (cubicIteration c.q c.F c.R c.S c.N a (c.N+j)) =
      ofJet t (cubicIteration c.q c.F c.R c.S c.N a c.N) := by
  intro t
  apply (of_jet_eq t).mpr
  dsimp only [reduceTable,t,atLength]
  ipra_induct j using [subst_jetAct,subst_coeffUnit,subst_cubicIteration]
  · ipra_rw [add_zero] using [subst_jetAct,subst_cubicIteration]
  · ipra_step [ih] using [subst_jetAct,subst_coeffUnit,subst_cubicIteration]
    ipra_rw [add_succ (Syn.shift c.N) (var 0),cubic_iteration_succ] using [subst_jetAct,subst_cubicIteration]
    refine (of_jet_eq (atLength (withIndex c _) (succ (Syn.shift c.N)))).mp ?_
    exact cubic_step_stationary (withIndex c _) (Syn.shift a) _ ((of_jet_eq _).mpr ih)

theorem cubic_restrict (a e : PTm n) (he : Γ ⊢[PRAAx] le e c.N) :
    let t := atLength c (succ e)
    ofJet t (cubicIteration c.q c.F c.R c.S c.N a c.N) =
      ofJet t (cubicIteration c.q c.F c.R c.S e a e) := by
  intro t
  refine (cubic_restrict_same c a e c.N he).trans ?_
  refine Eq.trans ?_ (cubic_extra_iterations (atLength c e) a (PTm.monus c.N e))
  apply of_jet_congr
  ipra_rw [← eq_add_of_le he] using [subst_cubicIteration]

#print axioms cubic_restrict

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
