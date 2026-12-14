import IPRADerivations.Algebra.FiniteSeries.EvaluationClassZero
import IPRADerivations.Algebra.FiniteSeries.CoefficientSubtraction

/-! # The first nonconstant coefficient of an inverse

If the first factor is supported on multiples of I, the Cauchy
product in degree I has just the two endpoint terms. For inverse
units this determines the coefficient after reduction, even when
the supplied series contain unreduced codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_mul_class_zero (q F R S N I B W : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hI : Γ ⊢[PRAAx] le one I) (live : Γ ⊢[PRAAx] lt I N)
    (supp : Γ ⊢[PRAAx] congruenceSupport q F N I zero B) :
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] entry (jetMul q F R S N B W) I ≐
      coeffAdd q F (mul (entry B zero) (entry W I)) (mul (entry B I) (entry W zero)) := by
  dsimp only
  refine (jet_mul_at _ _ _ _ _ _ _ _ live).eqTrans ((coeff_sum_succ _ _ _ _ _).eqTrans ?_)
  refine sum_congr _ _ ?_ ?_
  · refine (fold_single_slot _ _ _ _ _ zero hq hI ?_).eqTrans ?_
    · ipra_enter [hj,ne] with [live,supp] using [subst_crossData,subst_congruenceSupport]
      ipra_scope j sh Δ
      have pos : Δ ⊢[PRAAx] le one j := by
        ipra_cases (zero_or_succ j) as [z,s] with [ne]
        · exact .botE _ (ne.impE z.eqSymm)
        · exact Common.one_le_of_pos s
      have vanish := congruence_support_zero_gap _ _ _ _ _ _ supp pos hj (lt_of_lt_of_le hj (le_of_lt live))
      refine (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
      exact (mul_pair_congr _ _ _ _ ((jet_entry _ _).eqTrans vanish) (.eqRefl _)).eqTrans
        (empty_left_product _ _ _ _ _)
    · refine Prf.eqTrans ?_ (zero_add_product _ _ _ _ _ _ hq)
      refine sum_congr _ _ (.eqRefl _) ((cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
      exact mul_pair_congr _ _ _ _ (jet_entry _ _)
        ((jet_entry _ _).eqTrans (entry_congr (.eqRefl _) (monus_zero _)))
  · refine (cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
    exact mul_pair_congr _ _ _ _ (jet_entry _ _)
      ((jet_entry _ _).eqTrans (entry_congr (.eqRefl _) (monus_self _)))

variable [ModularCoefficients]

theorem class_zero_inverse (q F R S N I B W : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hI : Γ ⊢[PRAAx] le one I) (live : Γ ⊢[PRAAx] lt I N)
    (supp : Γ ⊢[PRAAx] congruenceSupport q F N I zero B)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit q F R S)
    (hW : Γ ⊢[PRAAx] entry W zero ≐ coeffUnit q F R S)
    (inv : Γ ⊢[PRAAx] jetMul q F R S N W B ≐ jetUnit q F R S N)
    (norm : ∀ A : PTm n, Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) A ≐ coeffScale q F one A) :
    Γ ⊢[PRAAx] coeffScale q F one (entry W I) ≐ coeffScale q F (pred q) (entry B I) := by
  let reduce := coeffMul q F R S (coeffUnit q F R S)
  have sum : Γ ⊢[PRAAx] coeffAdd q F (reduce (entry W I)) (reduce (entry B I)) ≐ coeffZero q F := by
    have row := jet_mul_class_zero q F R S N I B W hq hI live supp
    have product := (jet_mul_comm q F R S N B W hq hF).eqTrans inv
    refine Prf.eqTrans ?_ ((row.eqSymm.eqTrans (entry_congr product (.eqRefl I))).eqTrans ?_)
    · refine sum_congr _ _ (mul_pair_congr _ _ _ _ hB.eqSymm (.eqRefl _)) ?_
      exact (mul_pair_congr _ _ _ _ hW.eqSymm (.eqRefl _)).eqTrans (coeff_mul_comm _ _ _ _ _ _ hq hF)
    · refine (sequence_decode constantBody live).eqTrans ?_
      ipra_rw [Common.pos_of_one_le hI,constant_succ] using [subst_inst2]
  refine (norm _).eqSymm.eqTrans ?_
  refine (coeff_sub_of_add _ _ _ _ _ hq (one_product _ _ _ _ _ _ hq) (one_product _ _ _ _ _ _ hq) sum).eqTrans ?_
  refine (zero_scalar _ _ _ _ hq).eqTrans ((scalar_right_congr _ _ _ (norm _)).eqTrans ?_)
  refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
  ipra_rw [Common.mul_one_right] using [subst_coeffScale]

#print axioms jet_mul_class_zero
#print axioms class_zero_inverse

end LeanProofs.IPRA.Algebra.FiniteSeries
