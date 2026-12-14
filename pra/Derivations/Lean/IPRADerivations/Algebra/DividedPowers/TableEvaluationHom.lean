import IPRADerivations.Algebra.DividedPowers.TableEvaluationMonomial
import IPRADerivations.Algebra.DividedPowers.TableEvaluationProduct
import IPRADerivations.Algebra.DividedPowers.OrdinaryRing
import IPRADerivations.Algebra.DividedPowers.TableRestriction
import IPRADerivations.Algebra.DividedPowers.TableScalars
import IPRADerivations.Algebra.FiniteSeries.Indeterminate

/-! # Substitution from ordinary jets to derivative tables

Only the output uses binomial multiplication. An argument of
positive order allows any output length through d + 1 when the
input polynomial is retained through degree d. -/

set_option autoImplicit false
set_option maxHeartbeats 1470000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open OrdinaryRing (Jet ofJet jet_ind)

variable [ModularCoefficients] (c : TableContext Γ) (d X : PTm n)

omit [ModularCoefficients] in
theorem eval_table_reduced (A : PTm n) :
    let E := evalTable c.q c.F c.R c.S d c.N X
    ofTable c (E (reduceTable (atLength c (succ d)) A)) = ofTable c (E A) :=
  (of_table_congr c (eval_table_act _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR)).trans
    (of_table_reduced c _)

variable (low : Γ ⊢[PRAAx] jetVanish c.q c.F c.N X one)
  (cut : Γ ⊢[PRAAx] le c.N (succ d))

def fromJet : Jet (atLength c (succ d)) →+* Carrier c where
  toFun a := Quotient.lift
    (fun A => ofTable c (evalTable c.q c.F c.R c.S d c.N X A))
    (fun A B h => (eval_table_reduced c d X A).symm.trans
      ((of_table_congr c (eval_table_congr _ _ _ _ _ _ (.eqRefl _) h)).trans
        (eval_table_reduced c d X B))) a.val
  map_zero' := of_table_congr c (eval_table_zero _ _ _ _ _ _ _ (table_modulus_pos c))
  map_one' := of_table_congr c (eval_table_unit _ _ _ _ _ _ _ c.hq c.hF c.hR)
  map_add' a b := by
    induction a using jet_ind (atLength c (succ d))
    induction b using jet_ind (atLength c (succ d))
    exact of_table_congr c (eval_table_add _ _ _ _ _ _ _ _ _ (table_modulus_pos c))
  map_mul' a b := by
    induction a using jet_ind (atLength c (succ d))
    induction b using jet_ind (atLength c (succ d))
    exact of_table_congr c (eval_table_mul _ _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR low
      (le_congr (.eqRefl _) (one_mul _).eqSymm cut))

theorem from_jet_apply (A : PTm n) :
    fromJet c d X low cut (ofJet (atLength c (succ d)) A) =
      ofTable c (evalTable c.q c.F c.R c.S d c.N X A) := rfl

theorem from_jet_indeterminate (hd : Γ ⊢[PRAAx] le one d) :
    fromJet c d X low cut (ofJet (atLength c (succ d))
      (indeterminateJet c.q c.F c.R c.S (succ d))) = ofTable c X :=
  (of_table_congr c (eval_table_linear_term _ _ _ _ _ _ _ c.hq c.hF c.hR hd)).trans
    (of_table_reduced c X)

theorem from_jet_const (a : PTm n) :
    fromJet c d X low cut (ofJet (atLength c (succ d)) (jetConst c.q c.F (succ d) a)) =
      ofTable c (jetConst c.q c.F c.N a) := by
  let b := atLength c (succ d)
  let u := jetUnit c.q c.F c.R c.S (succ d)
  have e : ofJet b (jetAct c.q c.F c.R c.S (succ d) a u) =
      ofJet b (jetConst c.q c.F (succ d) a) := by
    refine (OrdinaryRing.of_jet_congr b (jet_const_mul _ _ _ _ _ _ _ (table_modulus_pos c)).eqSymm).trans ?_
    exact _root_.mul_one (ofJet b (jetConst c.q c.F (succ d) a))
  rw [← e, from_jet_apply, of_table_congr c (eval_table_act _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR),
    of_table_act, of_table_congr c (eval_table_unit _ _ _ _ _ _ _ c.hq c.hF c.hR),
    of_table_one, _root_.mul_one]

#print axioms fromJet

#print axioms eval_table_reduced
#print axioms from_jet_apply
#print axioms from_jet_indeterminate
#print axioms from_jet_const

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
