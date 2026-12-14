import IPRADerivations.Algebra.FiniteSeries.RamifiedLogProjection

/-! # The two powers in the reduced ramified primitive

The leading pairs live at degrees p+1 and 2p. A coefficient
map killing the other weights therefore leaves two actions
on powers of the image of the parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_ramified_pair (f : PTm 2) (p h D I R S r s x N d ρ U V Y χ ω C B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hom : Γ ⊢[PRAAx] coeffHom f (pw p h) D R S p I r s x)
    (first : Γ ⊢[PRAAx] inst2 f (ramifiedOuter p h D R S ρ U V one zero
      (entry χ (pred p)) (entry ω zero)) x ≐ C)
    (second : Γ ⊢[PRAAx] inst2 f (ramifiedOuter p h D R S ρ U V one one
      (entry χ (pred p)) (entry ω (pred p))) x ≐ B)
    (off : Γ ⊢[PRAAx] ramifiedOuterOff f p h D I R S x N d ρ U V Y χ ω) :
    let power := jetPower p I r s N (jetMap f N x Y)
    Γ ⊢[PRAAx] jetMap f N x (ramifiedOuterSum p h D R S N d ρ U V Y χ ω) ≐
      jetAdd p I N (jetAct p I r s N C (power (p+one))) (jetAct p I r s N B (power (two*p))) := by
  have idx := Common.pos_of_two_le hp
  refine jet_map_ramified_outer_sum f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (le_trans Common.one_le_two hp) hd hom ?_ ?_ off
  · refine (jet_map_act _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans (jet_act_congr _ _ _ _ _ ?_ ?_)
    · ipra_rw [one_mul,zero_mul] using [subst_inst2,subst_ramifiedOuter,subst_entry]
      exact first
    · refine (jet_map_power _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans (jet_power_congr _ _ _ _ _ (.eqRefl _) ?_)
      ipra_lc -natEq idx
  · refine (jet_map_act _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans (jet_act_congr _ _ _ _ _ ?_ ?_)
    · ipra_rw [one_mul] using [subst_inst2,subst_ramifiedOuter,subst_entry]
      exact second
    · refine (jet_map_power _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans (jet_power_congr _ _ _ _ _ (.eqRefl _) ?_)
      ipra_lc -2 * natEq idx

#print axioms jet_map_ramified_pair

end LeanProofs.IPRA.Algebra.FiniteSeries
