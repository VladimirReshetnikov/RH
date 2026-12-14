import IPRADerivations.Algebra.DividedPowers.OrdinaryMap
import IPRADerivations.Algebra.DividedPowers.OrdinaryFinite
import IPRADerivations.Algebra.DividedPowers.OrdinaryRationalMap
import IPRADerivations.Algebra.FiniteSeries.CongruenceMap
import IPRADerivations.Algebra.FiniteSeries.MonomialUnit
import IPRADerivations.Algebra.FiniteSeries.UnitAction

/-! # Recovering the reduced outer action from its two coordinates

A pure power on the parameter is detected by the horizontal
coordinate and the velocity. The denominator only has to reduce
to one. No division by the scaling factor is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TableRing (atLength)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem inverse_two_product_fixed (A : PTm n) :
    let T := jetMul c.q c.F c.R c.S c.N (inverseTwo c.q c.F c.R c.S c.N) A
    Γ ⊢[PRAAx] reduceTable c T ≐ T := by
  intro T
  have pos := table_modulus_pos c
  refine (jet_const_mul _ _ _ _ _ _ _ pos).eqSymm.eqTrans ?_
  refine (jet_mul_comm _ _ _ _ _ _ _ pos c.hF).eqTrans ?_
  exact jet_mul_unit_left _ _ _ _ _ _ _ c.hq c.hF c.hR (jet_scale_unit _ _ _ _ _ _ _ pos
    (jet_unit_square _ _ _ _ _ c.hq c.hF c.hR))

variable [ModularCoefficients]

theorem jet_map_rational_action (b : TableContext Γ) (f : PTm 2) (x a U A B C : PTm n) (p : ℕ)
    (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (res :
      let N := succ c.N
      let j := ofJet (atLength c N)
      let F := jetMapHom (atLength c N) b f x hom
      let e := F (constant (atLength c N) a)
      let y := F (j (indeterminateJet c.q c.F c.R c.S N))
      F (j B) = 1 ∧
        F (j C) * (2*y + e * F (j U)) = 2*y^p + e * F (j A)) :
    let N := succ c.N
    Γ ⊢[PRAAx] jetMap f N x (rationalAction c.q c.F c.R c.S c.N a U A B C) ≐
      jetMonomial b.q b.F N (num p) (coeffUnit b.q b.F b.R b.S) := by
  intro N
  let s := atLength c N
  let t := atLength b N
  let F := jetMapHom s b f x hom
  let Y := indeterminateJet c.q c.F c.R c.S N
  let T := indeterminateJet b.q b.F b.R b.S N
  let I := inverseUnit c.q c.F c.R c.S N B
  let H := inverseTwo c.q c.F c.R c.S N
  let Z := rationalAction c.q c.F c.R c.S c.N a U A B C
  obtain ⟨hb,hv⟩ := res
  have hi : F (ofJet s I) * F (ofJet s B) = 1 := by
    rw [← map_mul, inverse_unit s B (Common.one_le_succ _) hB, map_one]
  rw [hb,_root_.mul_one] at hi
  have hh : F (ofJet s H) * 2 = 1 := by
    rw [← map_ofNat F, ← map_mul, inverse_two s odd, map_one]
  refine of_jet_exact t (jet_map_action_fixed _ _ _ _ _ _ _ _ _ _ _ _ hom
    (inverse_two_product_fixed s _)) (jet_act_unit_monomial _ _ _ _ _ _ b.hq b.hF b.hR) ?_
  change F (ofJet s Z) = _
  rw [← of_jet_congr t (indeterminate_power _ _ _ _ _ _ b.hq b.hF b.hR)]
  change F (ofJet s Z) = ofJet t (jetPower t.q t.F t.R t.S t.N T (num p))
  rw [of_jet_power_num, show ofJet t T = F (ofJet s Y) from (jetMapHom_indeterminate s b f x hom).symm]
  unfold constant at hv
  unfold Z
  rw [of_jet_rational_action c, map_mul, map_sub, map_mul, map_pow, map_mul, map_add, map_mul,
    map_ofNat, map_mul, map_mul, map_mul, hi, _root_.one_pow, _root_.one_mul, _root_.one_mul,
    hv, add_sub_cancel_right, ← _root_.mul_assoc, hh, _root_.one_mul]

#print axioms inverse_two_product_fixed
#print axioms jet_map_rational_action

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
