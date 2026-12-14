import IPRADerivations.Algebra.FiniteSeries.EvaluationTangent
import IPRADerivations.Algebra.FiniteSeries.EvaluationLinearTerm
import IPRADerivations.Algebra.FiniteSeries.CongruenceRescale

/-! # Replacing the linear term of a rescaling equation

Suppose T has tangent p times the unit and all its coefficients
are divisible by p. Comparing degree one in T(Pz) = g(T) suffices
to replace the linear coefficient of g by P after substitution.
It need not imply equality of these two coefficient codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem rescale_linear_term (q F R S p d N P T g : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt one N)
    (low : Γ ⊢[PRAAx] jetVanish q F N T one)
    (tan : Γ ⊢[PRAAx] entry T one ≐ coeffScale q F p (coeffUnit q F R S))
    (div : Γ ⊢[PRAAx] jetDivisible q F p N T)
    (eq : Γ ⊢[PRAAx] jetRescale q F R S N P T ≐ evalJet q F R S d N T g) :
    Γ ⊢[PRAAx] evalJet q F R S d N T (jetMonomial q F (succ d) one (entry g one)) ≐
      evalJet q F R S d N T (jetMonomial q F (succ d) one P) := by
  have pos := le_trans Common.one_le_two hq
  have fix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (entry T one) ≐ entry T one := by
    refine (mul_pair_congr _ _ _ _ (.eqRefl _) tan).eqTrans ?_
    exact (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans
      ((scalar_right_congr _ _ _ (unit_square _ _ _ _ hq hF hR)).eqTrans tan.eqSymm)
  refine eval_jet_linear_term_congr _ _ _ _ _ _ _ _ _ _ hq hF hR hd div ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) tan.eqSymm).eqTrans ?_
  refine (eval_jet_tangent _ _ _ _ _ _ _ _ pos hd hi low fix).eqSymm.eqTrans ?_
  refine (entry_congr eq.eqSymm (.eqRefl _)).eqTrans ?_
  exact (jet_rescale_tangent _ _ _ _ _ _ _ hq hF hR hi fix).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) tan)

theorem congruence_rescale_divisible (q F R S p d N I P T g b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt one N) (width : Γ ⊢[PRAAx] le two I)
    (low : Γ ⊢[PRAAx] jetVanish q F N T one)
    (tan : Γ ⊢[PRAAx] entry T one ≐ coeffScale q F p (coeffUnit q F R S))
    (div : Γ ⊢[PRAAx] jetDivisible q F p N T)
    (supp : Γ ⊢[PRAAx] congruenceSupport q F N I one T)
    (row : Γ ⊢[PRAAx] lt (succ I) (succ d) ⟶ entry g (succ I) ≐ b)
    (eq : Γ ⊢[PRAAx] jetRescale q F R S N P T ≐ evalJet q F R S d N T g) :
    let H := congruenceTail q F (succ d) I g
    Γ ⊢[PRAAx] jetRescale q F R S N P T ≐ evalJet q F R S d N T
      (jetAdd q F (succ d) (jetAdd q F (succ d) (jetMonomial q F (succ d) (succ I) b) H)
        (jetMonomial q F (succ d) one P)) := by
  have pos := le_trans Common.one_le_two hq
  have linear := rescale_linear_term _ _ _ _ _ _ _ _ _ _ hq hF hR hd hi low tan div eq
  refine (congruence_rescale _ _ _ _ _ _ _ _ _ _ _ pos width supp row eq).eqTrans ?_
  refine (eval_jet_add _ _ _ _ _ _ _ _ _ pos).eqTrans ?_
  exact (jet_add_congr _ _ _ (.eqRefl _) linear).eqTrans (eval_jet_add _ _ _ _ _ _ _ _ _ pos).eqSymm

#print axioms rescale_linear_term
#print axioms congruence_rescale_divisible

end LeanProofs.IPRA.Algebra.FiniteSeries
