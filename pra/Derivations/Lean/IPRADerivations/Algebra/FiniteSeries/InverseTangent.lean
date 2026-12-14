import IPRADerivations.Algebra.FiniteSeries.InverseIteration
import IPRADerivations.Algebra.FiniteSeries.EvaluationOrder
import IPRADerivations.Algebra.FiniteSeries.VanishingSums
import IPRADerivations.Algebra.FiniteSeries.MonomialOrder
import IPRADerivations.Algebra.FiniteSeries.ZeroSeries

/-! # The tangent of the inverse iteration

Every iterate vanishes at zero. After one step the nonlinear correction
has order at least two, so the tangent comes from the linear monomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_iteration_vanish (q F R S d E i : PTm n)
    (he : Γ ⊢[PRAAx] jetVanish q F (succ d) E two) :
    Γ ⊢[PRAAx] jetVanish q F (succ d) (inverseIteration q F R S d E i) one := by
  ipra_binduct i using [subst_jetVanish,subst_inverseIteration]
  · ipra_rw [inverse_iteration_zero] using [subst_jetVanish]
    exact jet_vanish_zero _ _ _ _
  · ipra_step [ih] with [he] using [subst_jetVanish,subst_inverseIteration]
    ipra_rw [inverse_iteration_succ] using [subst_jetVanish]
    refine jet_vanish_add _ _ _ _ _ _ (jet_monomial_vanish _ _ _ _ _) ?_
    have low := jet_vanish_weaken _ _ _ _ _ _ he Common.one_le_two
    exact jet_vanish_weaken _ _ _ _ _ _ (eval_jet_vanish _ _ _ _ _ _ _ _ _ _ ih low
      (Common.one_le_succ _)) (le_congr (.eqRefl _) (one_mul _).eqSymm (le_refl _))

theorem inverse_iteration_initial (q F R S d E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d) (he : Γ ⊢[PRAAx] jetVanish q F (succ d) E two) :
    let V := inverseIteration q F R S d E d
    Γ ⊢[PRAAx] jetVanish q F (succ d) V one ⋏ entry V one ≐ coeffUnit q F R S := by
  refine .andI (inverse_iteration_vanish _ _ _ _ _ _ _ he) ?_
  have hi := Common.succ_le_succ hd
  have low := inverse_iteration_vanish q F R S d E (pred d) he
  have high := eval_jet_vanish q F R S d (succ d) _ _ _ _ low he hi
  ipra_rw [one_mul] at high using [subst_jetVanish]
  have last := inverse_iteration_succ (Γ := Γ) q F R S d E (pred d)
  ipra_rw [(Common.pos_of_one_le hd).eqSymm] at last using [subst_inverseIteration]
  ipra_rw [last] using [subst_entry]
  have sq := unit_square q F R S hq hF hR
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans ((add_comm_vec _ _ _ _).eqTrans ?_)
  refine (sum_congr _ _ (jet_vanish_at _ _ _ _ _ _ high hi (le_refl _))
    ((jet_monomial_hit _ _ _ _ _ _ hi (.eqRefl _)).eqTrans sq.eqSymm)).eqTrans ?_
  exact (zero_add_product _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans sq

#print axioms inverse_iteration_vanish
#print axioms inverse_iteration_initial

end LeanProofs.IPRA.Algebra.FiniteSeries
