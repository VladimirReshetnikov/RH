import IPRADerivations.Algebra.DividedPowers.OrdinaryConstants
import IPRADerivations.Algebra.DividedPowers.TableRestriction
import IPRADerivations.Algebra.FiniteSeries.CubicEvaluation
import IPRADerivations.Algebra.FiniteSeries.CubicInitial
import IPRADerivations.Algebra.FiniteSeries.Indeterminate
import IPRADerivations.Algebra.FiniteSeries.EvaluationOrigin

/-! # The outer coordinate lies on the cubic

Consecutive iterates agree in one additional degree at each step.
At the requested precision the step therefore fixes the coordinate
in the ordinary jet ring, before any substitution. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra

open_ipra
open FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough subst_sameThrough same_through_at
  prefixThrough subst_prefixThrough prefix_through_eq same_through_of_prefix_eq)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem FiniteSeries.cubic_iteration_prefix (q F R S d a j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (bound : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] sameThrough (cubicIteration q F R S d a j)
      (cubicIteration q F R S d a (succ j)) j := by
  apply same_through_of_prefix_eq
  ipra_induct_upto j using [subst_prefixThrough,subst_cubicIteration]
  · apply prefix_through_eq
    unfold sameThrough
    ipra_enter [hi] with [hq] using [subst_cubicIteration]
    have eq := le_antisymm hi (zero_le _)
    refine (entry_congr (.eqRefl _) eq).eqTrans (Prf.eqTrans ?_ (entry_congr (.eqRefl _) eq).eqSymm)
    exact (cubic_iteration_initial _ _ _ _ _ _ _ hq).eqTrans
      (cubic_iteration_initial _ _ _ _ _ _ _ hq).eqSymm
  · ipra_step [ih,ltj] with [hq,bound] using [subst_prefixThrough,subst_cubicIteration]
    ipra_scope i sh Δ shifting [q,F,R,S,d,a]
    have live := Common.lt_succ_of_le (lt_of_lt_of_le ltj bound)
    have hx := jet_vanish_of_constant _ _ (succ d') _ (cubic_iteration_initial q' F' R' S' d' a' i hq)
    have hstep := cubic_step_prefix q' F' R' S' (succ d') a' _ _ _ i
      (jet_monomial_vanish _ _ _ _ (coeffUnit q' F' R' S')) hx (same_through_of_prefix_eq ih) live
    apply prefix_through_eq
    ipra_rw [(cubic_iteration_succ q' F' R' S' d' a' (succ i)).eqSymm,
      (cubic_iteration_succ q' F' R' S' d' a' i).eqSymm] at hstep using [subst_sameThrough]
    exact hstep

namespace DividedPowers.OrdinaryRing

open TableRing (atLength)

variable [ModularCoefficients] (c : TableContext Γ)

theorem ordinary_cubic (a : PTm n) :
    let b := atLength c (succ c.N)
    let T := ofJet b (indeterminateJet c.q c.F c.R c.S (succ c.N))
    let X := ofJet b (cubicIteration c.q c.F c.R c.S c.N a c.N)
    T^2 + constant b a * X * T = X + X^3 := by
  intro b T X
  let U := cubicIteration c.q c.F c.R c.S c.N a
  let Y := indeterminateJet c.q c.F c.R c.S (succ c.N)
  have eq : ofJet b (U c.N) = ofJet b (cubicStep c.q c.F c.R c.S (succ c.N) a Y (U c.N)) := by
    refine Eq.trans ?_ (of_jet_congr b (cubic_iteration_succ _ _ _ _ _ _ _))
    have rows := cubic_iteration_prefix c.q c.F c.R c.S c.N a c.N (table_modulus_pos c) (le_refl _)
    apply (of_jet_eq b).2
    change Γ ⊢[PRAAx] jetAct c.q c.F c.R c.S (succ c.N) (coeffUnit c.q c.F c.R c.S) (U c.N) ≐
      jetAct c.q c.F c.R c.S (succ c.N) (coeffUnit c.q c.F c.R c.S) (U (succ c.N))
    unfold U
    refine sequence_eq_of_entries _ _ _ _ _ ?_
    ipra_enter [hi] with [rows] using [Foundations.SequencePrefix.subst_sameThrough,subst_jetAct,subst_cubicIteration,subst_coeffUnit]
    refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)
    exact mul_pair_congr _ _ _ _ (.eqRefl _) (Foundations.SequencePrefix.same_through_at rows (Common.le_of_lt_succ hi))
  change X = T*T + ofJet b (jetAct b.q b.F b.R b.S b.N a
    (jetMul b.q b.F b.R b.S b.N (U c.N) Y)) + -(X*X*X) at eq
  rw [of_jet_act, of_jet_mul] at eq
  change X = T*T + constant b a * (X*T) + -(X*X*X) at eq
  linear_combination -eq

#print axioms FiniteSeries.cubic_iteration_prefix
#print axioms ordinary_cubic

end DividedPowers.OrdinaryRing
end LeanProofs.IPRA.Algebra
