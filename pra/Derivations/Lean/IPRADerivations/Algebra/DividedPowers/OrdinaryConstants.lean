import IPRADerivations.Algebra.DividedPowers.EulerLogDerivative
import IPRADerivations.Algebra.FiniteSeries.FrobeniusGram
import IPRADerivations.Algebra.FiniteSeries.ActionAdd
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers

/-! # Scalar and coefficient actions in the ordinary jet ring

A coefficient acts by multiplication by its constant jet. A natural
scalar acts through its multiple of the coefficient unit. -/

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

variable (c : TableContext Γ)

def constant (a : PTm n) : Jet c := ofJet c (jetConst c.q c.F c.N a)

theorem constant_congr {a b : PTm n} (e : Γ ⊢[PRAAx] a ≐ b) : constant c a = constant c b := by
  apply of_jet_congr
  ipra_rw [e] using [subst_jetConst]

theorem of_jet_act (a A : PTm n) :
    ofJet c (jetAct c.q c.F c.R c.S c.N a A) = constant c a * ofJet c A :=
  of_jet_congr c (jet_const_mul _ _ _ _ _ _ _ (table_modulus_pos c)).eqSymm

variable [ModularCoefficients]

theorem constant_product (a b : PTm n) :
    constant c (coeffMul c.q c.F c.R c.S a b) = constant c a * constant c b := by
  let u := jetUnit c.q c.F c.R c.S c.N
  have act := of_jet_congr c (jet_act_pair c.q c.F c.R c.S c.N a b u c.hq c.hF c.hR)
  rw [of_jet_act, of_jet_act, of_jet_act, show ofJet c u = 1 from rfl] at act
  simpa using act.symm

theorem constant_power_succ (a k : PTm n) :
    constant c (coeffPower c.q c.F c.R c.S a (succ k)) =
      constant c (coeffPower c.q c.F c.R c.S a k) * constant c a := by
  rw [← constant_product]
  exact constant_congr c (coeff_power_succ _ _ _ _ _ _)

theorem constant_offset (a p : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    constant c (coeffPower c.q c.F c.R c.S a (p+one)) =
      (constant c a)^2 * constant c (coeffPower c.q c.F c.R c.S a (pred p)) := by
  have eq := (succ_eq_add_one (Γ := Γ) p).eqSymm.eqTrans (congrSucc (Common.pos_of_one_le hp))
  have e := constant_congr c
    (coeff_power_congr c.q c.F c.R c.S (.eqRefl a) eq)
  rw [e, constant_power_succ, constant_power_succ]
  ring

def scalar (a : PTm n) := constant c (coeffScale c.q c.F a (coeffUnit c.q c.F c.R c.S))

omit [ModularCoefficients] in
theorem of_jet_scale (a A : PTm n) :
    ofJet c (jetScale c.q c.F c.N a A) = scalar c a * ofJet c A := by
  unfold scalar
  rw [← of_jet_act, ← of_jet_reduced c (jetScale _ _ _ _ _)]
  refine of_jet_congr c ?_
  exact (jet_act_scale _ _ _ _ _ _ _ _ (table_modulus_pos c) c.hF).eqTrans
    (jet_act_scaled_coeff _ _ _ _ _ _ _ _ (table_modulus_pos c)).eqSymm

#print axioms constant_congr
#print axioms of_jet_act
#print axioms constant_product
#print axioms constant_power_succ
#print axioms constant_offset
#print axioms of_jet_scale

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
