import IPRADerivations.Algebra.FiniteSeries.ShiftRescaleSplit
import IPRADerivations.Algebra.FiniteSeries.CoefficientActionSum

/-! # The nonlinear tail after shifted rescaling

If g = H + Pz starts with a linear term and H vanishes below m,
the identity P J + X^(m−1) = 0 gives an explicit tail E. Its
coefficient in degree j ≥ m is J X^(j−m) Hⱼ. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem offset_rescale_monomial (q F R S N X a P : PTm n)
    (fixed : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) P ≐ P) :
    let M := jetMonomial q F N a P
    Γ ⊢[PRAAx] offsetRescale q F R S N X a M ≐ M := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [fixed] using [subst_offsetRescale,subst_jetMonomial,subst_coeffMul,subst_coeffUnit]
  ipra_scope i sh Δ shifting [a,q,F,N,P]
  refine (offset_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans ?_
  ipra_cases (eq_or_ne a' i) as [hit,miss] with [fixed,hi]
  · have read := jet_monomial_hit q' F' N' a' P' i hi hit
    refine (mul_pair_congr _ _ _ _ ?_ read).eqTrans (fixed.eqTrans read.eqSymm)
    ipra_rw [hit.eqSymm,monus_self,coeff_power_zero] using [subst_coeffPower]
  · have read := jet_monomial_miss q' F' N' a' P' i hi miss
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) read).eqTrans ((empty_product _ _ _ _ _).eqTrans read.eqSymm)

theorem zero_add_offset_rescale (q F R S N X a T : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let A := offsetRescale q F R S N X a T
    Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) A ≐ A := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_jetAdd,subst_jetZero,subst_offsetRescale]
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans ?_
  refine (sum_congr _ _ (jet_zero_at _ _ _ _ hi) (offset_rescale_at _ _ _ _ _ _ _ _ _ hi)).eqTrans ?_
  exact (zero_add_product _ _ _ _ _ _ hq).eqTrans (offset_rescale_at _ _ _ _ _ _ _ _ _ hi).eqSymm

def rescaledTail (q F R S N X J m H : PTm n) :=
  jetAct q F R S N J (offsetRescale q F R S N X m H)
omit [Coefficients] in
ipra_subst rescaledTail [subst_jetAct,subst_offsetRescale]

theorem rescaled_tail_vanish (q F R S N X J m H : PTm n) (low : Γ ⊢[PRAAx] jetVanish q F N H m) :
    Γ ⊢[PRAAx] jetVanish q F N (rescaledTail q F R S N X J m H) m :=
  jet_vanish_act _ _ _ _ _ _ _ _ (offset_rescale_vanish _ _ _ _ _ _ _ _ _ low)

theorem rescaled_tail_cancel (q F R S N X P J m H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le one m) (low : Γ ⊢[PRAAx] jetVanish q F N H m)
    (root : Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S P J)
      (coeffPower q F R S X (monus m one)) ≐ coeffZero q F) :
    let E := rescaledTail q F R S N X J m H
    Γ ⊢[PRAAx] jetAdd q F N (jetAct q F R S N P E) (shiftRescale q F R S N X H) ≐ jetZero q F N := by
  refine (jet_add_congr _ _ _ (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR)
    (offset_rescale_extract _ _ _ _ _ _ _ _ _ hq hF hR hm low)).eqTrans ?_
  refine (jet_act_coeff_add _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqSymm.eqTrans ?_
  exact (jet_act_congr _ _ _ _ _ root (.eqRefl _)).eqTrans (jet_act_coeff_zero _ _ _ _ _ _)

theorem rescaled_tail_split (q F R S N X P J m H g : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le one m) (low : Γ ⊢[PRAAx] jetVanish q F N H m)
    (root : Γ ⊢[PRAAx] coeffAdd q F (coeffMul q F R S P J)
      (coeffPower q F R S X (monus m one)) ≐ coeffZero q F)
    (fixed : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) P ≐ P)
    (eq : Γ ⊢[PRAAx] g ≐ jetAdd q F N H (jetMonomial q F N one P)) :
    let E := rescaledTail q F R S N X J m H
    Γ ⊢[PRAAx] jetMonomial q F N one P ≐ jetAdd q F N
      (jetAct q F R S N P E) (shiftRescale q F R S N X g) := by
  have pos := le_trans Common.one_le_two hq
  have cancel := rescaled_tail_cancel _ _ _ _ _ _ _ _ _ _ hq hF hR hm low root
  ipra_rw [eq] using [subst_shiftRescale,subst_jetAdd]
  refine Prf.eqSymm ?_
  refine (jet_add_congr _ _ _ (.eqRefl _) (offset_rescale_add _ _ _ _ _ _ _ _ _ pos)).eqTrans ?_
  refine (jet_add_assoc _ _ _ _ _ _ pos).eqSymm.eqTrans ?_
  refine (jet_add_congr _ _ _ cancel (.eqRefl _)).eqTrans ?_
  exact (zero_add_offset_rescale _ _ _ _ _ _ _ _ pos).eqTrans
    (offset_rescale_monomial _ _ _ _ _ _ _ _ fixed)

#print axioms offset_rescale_monomial
#print axioms zero_add_offset_rescale
#print axioms rescaled_tail_vanish
#print axioms rescaled_tail_cancel
#print axioms rescaled_tail_split

end LeanProofs.IPRA.Algebra.FiniteSeries
