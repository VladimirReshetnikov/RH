import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter
import IPRADerivations.Algebra.FiniteSeries.CongruenceRow

/-! # The first possible nonlinear row of scalar multiplication

Read the equation at degree m = I + 1. The coefficient unit
may reduce the input codes. Assume its action agrees with natural
scaling by one. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_action_entry (q F R S c A : PTm n)
    (pos : Γ ⊢[PRAAx] le one q)
    (norm : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) A ≐ coeffScale q F one A) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffScalar q F R S c) A ≐ coeffScale q F c A := by
  refine (coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans ?_
  refine (scalar_right_congr _ _ _ norm).eqTrans ((scale_mul _ _ _ _ _ pos).eqTrans ?_)
  ipra_rw [(by ipra_ring : Γ ⊢[PRAAx] c * one ≐ c)] using [subst_coeffScale]

theorem scalar_rescale_gap (q F R S p d I T g : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d) (width : Γ ⊢[PRAAx] le two I)
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) T one)
    (tan : Γ ⊢[PRAAx] entry T one ≐ coeffScalar q F R S p)
    (div : Γ ⊢[PRAAx] jetDivisible q F p (succ d) T)
    (supp : Γ ⊢[PRAAx] congruenceSupport q F (succ d) I one T)
    (eq : Γ ⊢[PRAAx] jetRescale q F R S (succ d) (coeffScalar q F R S p) T ≐
      evalJet q F R S d (succ d) T g)
    (hm : Γ ⊢[PRAAx] lt (succ I) (succ d))
    (norm : ∀ A : PTm n, Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) A ≐ coeffScale q F one A) :
    let m := succ I
    Γ ⊢[PRAAx] coeffScale q F (pw p m) (entry T m) ≐
      coeffAdd q F (coeffScale q F (pw p m) (entry g m)) (coeffScale q F p (entry T m)) := by
  intro m
  have pos := le_trans Common.one_le_two hq
  have fixed := (coeff_scalar_left q F R S p _ _ pos).eqTrans
    (scalar_right_congr q F p (unit_square q F R S hq hF hR))
  have row := congruence_rescale_row _ _ _ _ _ _ _ _ _ _ _ hq hF hR hd (Common.succ_le_succ hd)
    width low tan div supp eq (Common.le_of_lt_succ hm) hm fixed
  have pow := coeff_scalar_power q F R S p m hq hF hR
  have scale (k A : PTm n) := scalar_action_entry q F R S k A pos (norm A)
  refine (scale (pw p m) (entry T m)).eqSymm.eqTrans ?_
  refine (mul_pair_congr _ _ _ _ pow.eqSymm (.eqRefl _)).eqTrans ?_
  refine (jet_rescale_at _ _ _ _ _ _ _ _ hm).eqSymm.eqTrans (row.eqTrans ?_)
  refine sum_congr _ _ ?_ (scale _ _)
  refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ ((coeff_power_congr _ _ _ _ tan (.eqRefl _)).eqTrans pow)
    (.eqRefl _)).eqTrans (scale _ _)

#print axioms scalar_action_entry
#print axioms scalar_rescale_gap

end LeanProofs.IPRA.Algebra.FiniteSeries
