import IPRADerivations.Algebra.FiniteSeries.CongruencePart
import IPRADerivations.Algebra.FiniteSeries.JetMapSums
import IPRADerivations.Foundations.SequenceEntries

/-! # Residue classes under a coefficient homomorphism

Preservation of zero handles the discarded degrees. Preservation of
the unit transports the fixed-point equation for its action. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_congruence_part (f : PTm 2) (Q D R S p I r s x N m a Y : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] jetMap f N x (congruencePart Q D N m a Y) ≐
      congruencePart p I N m a (jetMap f N x Y) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hom] using [subst_coeffHom,subst_jetMap,subst_congruencePart]
  ipra_scope i sh Δ shifting [m,a]
  refine (jet_map_at f _ _ _ _ hi).eqTrans ?_
  ipra_cases (eq_or_ne (rem i m') (rem a' m')) as [same,diff] with [hi,hom]
  · refine (congrInst2 f (congruence_part_keep _ _ _ _ _ _ _ hi same) (.eqRefl _)).eqTrans ?_
    exact ((congruence_part_keep _ _ _ _ _ _ _ hi same).eqTrans (jet_map_at f _ _ _ _ hi)).eqSymm
  · refine (congrInst2 f (congruence_part_drop _ _ _ _ _ _ _ hi diff) (.eqRefl _)).eqTrans ?_
    exact hom.andE₁.eqTrans (congruence_part_drop _ _ _ _ _ _ _ hi diff).eqSymm

theorem jet_map_action_fixed (f : PTm 2) (Q D R S p I r s x N Y : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (fixed : Γ ⊢[PRAAx] jetAct Q D R S N (coeffUnit Q D R S) Y ≐ Y) :
    Γ ⊢[PRAAx] jetAct p I r s N (coeffUnit p I r s) (jetMap f N x Y) ≐ jetMap f N x Y := by
  refine (jet_act_congr _ _ _ _ _ hom.andE₂.andE₁.eqSymm (.eqRefl _)).eqTrans ?_
  exact (jet_map_act f _ _ _ _ _ _ _ _ _ _ _ _ hom).eqSymm.eqTrans (jet_map_congr f _ _ fixed)

#print axioms jet_map_congruence_part
#print axioms jet_map_action_fixed

end LeanProofs.IPRA.Algebra.FiniteSeries
