import IPRADerivations.Algebra.DividedPowers.PointIterationMap
import IPRADerivations.Algebra.DividedPowers.ScalarAction
import IPRADerivations.Algebra.FiniteSeries.MonomialUnit
import IPRADerivations.Algebra.FiniteSeries.CongruenceMap
import IPRADerivations.Algebra.FiniteSeries.UnitAction

/-! # Change of coefficients for scalar multiplication on the curve

The second coordinate is already normalized, so transport gives
exact equality of codes even when the inverse exponents differ. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open TableRing (atLength)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  (c b : TableContext Γ)

theorem addY_fixed (a X Y Z W : PTm n) :
    let A := addY c.q c.F c.R c.S c.N a X Y Z W
    Γ ⊢[PRAAx] reduceTable c A ≐ A := by
  have pos := table_modulus_pos c
  refine (jet_const_mul _ _ _ _ _ _ _ pos).eqSymm.eqTrans ?_
  refine (jet_mul_comm _ _ _ _ _ _ _ pos c.hF).eqTrans ?_
  unfold addY
  refine jet_mul_unit_left _ _ _ _ _ _ _ c.hq c.hF c.hR ?_
  refine jet_mul_unit_left _ _ _ _ _ _ _ c.hq c.hF c.hR ?_
  refine jet_mul_unit_left _ _ _ _ _ _ _ c.hq c.hF c.hR ?_
  exact (jet_mul_comm _ _ _ _ _ _ _ pos c.hF).eqTrans
    (jet_power_unit _ _ _ _ _ _ _ c.hq c.hF c.hR)

theorem scalar_action_fixed (a m : PTm n) :
    let A := scalarAction c.q c.F c.R c.S c.N a m
    Γ ⊢[PRAAx] reduceTable (atLength c (succ c.N)) A ≐ A := by
  dsimp only [reduceTable,scalarAction,atLength]
  ipra_cases (zero_or_succ (pred m)) as [z,s]
  · ipra_rw [z,point_iteration_zero,snd_pair] using [subst_pointIteration,subst_jetAct]
    exact jet_act_unit_monomial _ _ _ _ _ _ c.hq.wk c.hF.wk c.hR.wk
  · ipra_rw [s,point_iteration_succ] using [subst_pointIteration,subst_jetAct]
    unfold addPair
    ipra_rw [snd_pair] using [subst_jetAct]
    exact addY_fixed ⟨c.q,c.F,c.R,c.S,succ c.N,c.hq.wk,c.hF.wk,c.hR.wk⟩ _ _ _ _ _

variable [ModularCoefficients]

theorem scalar_action_map (f : PTm 2) (x a m : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x) :
    Γ ⊢[PRAAx] jetMap f (succ c.N) x (scalarAction c.q c.F c.R c.S c.N a m) ≐
      scalarAction b.q b.F b.R b.S c.N (inst2 f a x) m := by
  let s := atLength c (succ c.N)
  have h := transport_iteration s b f x hom a _ _ _ _ (pred m) (Common.lt_succ_of_le (zero_le c.N))
    (cubic_iteration_initial _ _ _ _ _ _ _ (table_modulus_pos c))
    (cubic_iteration_initial _ _ _ _ _ _ _ (table_modulus_pos b))
    (cubic_transport c b f x hom a c.N)
    ((jet_transport_iff s b f x hom _ _).mpr (jetMapHom_indeterminate s b f x hom))
  exact (jet_map_action_fixed _ _ _ _ _ _ _ _ _ _ _ _ hom (scalar_action_fixed c a m)).eqSymm.eqTrans
    (h.andE₂.eqTrans (scalar_action_fixed (atLength b c.N) _ m))

#print axioms scalar_action_fixed
#print axioms scalar_action_map

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
