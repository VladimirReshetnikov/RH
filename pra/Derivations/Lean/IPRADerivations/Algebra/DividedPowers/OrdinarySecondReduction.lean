import IPRADerivations.Algebra.DividedPowers.OrdinaryEuler
import IPRADerivations.Algebra.FiniteSeries.LogSecondTarget

/-! # Exact representatives for the second derivative

The offset power absorbs the unit on the left. On the right, group
the two indeterminates and the two coefficient actions into a single
monomial. Its coefficient is a power too. -/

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

theorem reduce_euler_fixed {H : PTm n} (h : Γ ⊢[PRAAx] reduceTable c H ≐ H) :
    Γ ⊢[PRAAx] reduceTable c (jetEuler c.q c.F c.N H) ≐ jetEuler c.q c.F c.N H :=
  (jet_euler_act _ _ _ _ _ _ _ (table_modulus_pos c) c.hF).eqSymm.eqTrans
    (jet_euler_congr _ _ _ h)

theorem reduce_scale_fixed (a : PTm n) {H : PTm n} (h : Γ ⊢[PRAAx] reduceTable c H ≐ H) :
    Γ ⊢[PRAAx] reduceTable c (jetScale c.q c.F c.N a H) ≐ jetScale c.q c.F c.N a H :=
  (reduce_table_scale c _ _).eqTrans (jet_scale_congr _ _ _ (.eqRefl _) h)

theorem reduce_euler_second (X k H : PTm n) :
    let L := jetAct c.q c.F c.R c.S c.N (coeffPower c.q c.F c.R c.S X k) H
    let E := jetEuler c.q c.F c.N
    let V := E (jetAdd c.q c.F c.N (E L) (jetScale c.q c.F c.N (pred c.q) L))
    Γ ⊢[PRAAx] reduceTable c V ≐ V := by
  intro L E V
  have hl : Γ ⊢[PRAAx] reduceTable c L ≐ L :=
    (jet_act_pair _ _ _ _ _ _ _ _ c.hq c.hF c.hR).eqTrans
      (jet_act_congr _ _ _ _ _ (coeff_power_unit _ _ _ _ _ _ c.hq c.hF c.hR) (.eqRefl _))
  exact reduce_euler_fixed c ((reduce_table_add c _ _).eqTrans
    (jet_add_congr _ _ _ (reduce_euler_fixed c hl) (reduce_scale_fixed c _ hl)))

theorem reduce_second_target (p X G : PTm n) :
    let V := logSecondTarget c.q c.F c.R c.S c.N p X G
    Γ ⊢[PRAAx] reduceTable c V ≐ V := by
  refine reduce_scale_fixed c _ (reduce_scale_fixed c _ ?_)
  have shift := jet_double_act_shift _ _ _ c.S c.N X G c.hq c.hF c.hR
  refine (reduce_table_congr c shift).eqTrans (Prf.eqTrans ?_ shift.eqSymm)
  refine (jet_act_mul _ _ _ _ _ _ _ _ c.hq c.hF c.hR).eqSymm.eqTrans ?_
  refine jet_mul_congr _ _ _ _ _ ?_ (.eqRefl _)
  exact (jet_act_monomial _ _ _ _ _ _ _ _ (table_modulus_pos c)).eqTrans
    (jet_monomial_congr _ _ _ (.eqRefl _) (coeff_power_unit _ _ _ _ _ _ c.hq c.hF c.hR))

#print axioms reduce_euler_fixed
#print axioms reduce_scale_fixed
#print axioms reduce_euler_second
#print axioms reduce_second_target

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
