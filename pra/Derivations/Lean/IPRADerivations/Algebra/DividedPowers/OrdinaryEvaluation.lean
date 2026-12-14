import IPRADerivations.Algebra.DividedPowers.OrdinaryRing
import IPRADerivations.Algebra.DividedPowers.TableRestriction
import IPRADerivations.Algebra.FiniteSeries.EvaluationFixed
import IPRADerivations.Algebra.FiniteSeries.EvaluationLinear
import IPRADerivations.Algebra.FiniteSeries.EvaluationLinearTerm
import IPRADerivations.Algebra.FiniteSeries.EvaluationProduct
import IPRADerivations.Algebra.FiniteSeries.Indeterminate

/-! # Substitution as an endomorphism of the ordinary jet ring

A zero constant term makes substitution insensitive to terms above
degree d. Reduction of the coefficient codes commutes with evaluation,
so the map descends to the quotient at precision d + 1. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open TableRing (atLength)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ) (Y : PTm n)

theorem reduce_evaluation (A : PTm n) :
    let E := evalJet c.q c.F c.R c.S c.N (succ c.N) Y A
    Γ ⊢[PRAAx] reduceTable (atLength c (succ c.N)) E ≐ E :=
  eval_jet_fixed _ _ _ _ _ _ _ _ c.hq c.hF c.hR

theorem eval_reduced (A : PTm n) :
    let E := evalJet c.q c.F c.R c.S c.N (succ c.N) Y
    Γ ⊢[PRAAx] E (reduceTable (atLength c (succ c.N)) A) ≐ E A :=
  (eval_jet_act _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR).eqTrans (reduce_evaluation c Y A)

variable [ModularCoefficients] (low : Γ ⊢[PRAAx] jetVanish c.q c.F (succ c.N) Y one)

def evaluation : Jet (atLength c (succ c.N)) →+* Jet (atLength c (succ c.N)) where
  toFun a := Quotient.lift
    (fun A => ofJet (atLength c (succ c.N)) (evalJet c.q c.F c.R c.S c.N (succ c.N) Y A))
    (fun A B h => of_jet_congr _ ((eval_reduced c Y A).eqSymm.eqTrans
      ((eval_jet_congr _ _ _ _ _ _ (.eqRefl _) h).eqTrans (eval_reduced c Y B)))) a.val
  map_zero' := of_jet_congr _ (eval_jet_zero _ _ _ _ _ _ _ (table_modulus_pos c))
  map_one' := of_jet_congr _ (eval_jet_unit _ _ _ _ _ _ _ c.hq c.hF c.hR)
  map_add' a b := by
    induction a using jet_ind (atLength c (succ c.N))
    induction b using jet_ind (atLength c (succ c.N))
    exact of_jet_congr _ (eval_jet_add _ _ _ _ _ _ _ _ _ (table_modulus_pos c))
  map_mul' a b := by
    induction a using jet_ind (atLength c (succ c.N))
    induction b using jet_ind (atLength c (succ c.N))
    exact of_jet_congr _ (eval_jet_mul _ _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR low
      (le_congr (.eqRefl _) (one_mul _).eqSymm (le_refl _)))

theorem evaluation_jet (A : PTm n) :
    let v := ofJet (atLength c (succ c.N))
    evaluation c Y low (v A) = v (evalJet c.q c.F c.R c.S c.N (succ c.N) Y A) := rfl

theorem evaluation_const (a : PTm n) :
    let A := ofJet (atLength c (succ c.N)) (jetConst c.q c.F (succ c.N) a)
    evaluation c Y low A = A := by
  let t := atLength c (succ c.N)
  let u := jetUnit c.q c.F c.R c.S (succ c.N)
  have e : ofJet t (jetAct c.q c.F c.R c.S (succ c.N) a u) =
      ofJet t (jetConst c.q c.F (succ c.N) a) := by
    refine (of_jet_congr t (jet_const_mul _ _ _ _ _ _ _ (table_modulus_pos c)).eqSymm).trans ?_
    exact _root_.mul_one (ofJet t (jetConst c.q c.F (succ c.N) a))
  dsimp only
  rw [← e, evaluation_jet]
  exact of_jet_congr _ ((eval_jet_act _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR).eqTrans
    (jet_act_congr _ _ _ _ _ (.eqRefl _) (eval_jet_unit _ _ _ _ _ _ _ c.hq c.hF c.hR)))

theorem evaluation_indeterminate (hd : Γ ⊢[PRAAx] le one c.N) :
    let v := ofJet (atLength c (succ c.N))
    evaluation c Y low (v (indeterminateJet c.q c.F c.R c.S (succ c.N))) = v Y := by
  refine Eq.trans ?_ (of_jet_reduced (atLength c (succ c.N)) Y)
  exact of_jet_congr _ (eval_jet_linear_term _ _ _ _ _ _ _ _ c.hq c.hF c.hR hd
    (unit_square _ _ _ _ c.hq c.hF c.hR))

#print axioms reduce_evaluation
#print axioms eval_reduced
#print axioms evaluation
#print axioms evaluation_jet
#print axioms evaluation_const
#print axioms evaluation_indeterminate

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
