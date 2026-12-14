import IPRADerivations.Algebra.DividedPowers.TableProduct
import IPRADerivations.Algebra.FiniteSeries.BinomialLinear
import IPRADerivations.Foundations.SequenceEntries

/-! # Linear combinations of finite divided-power tables

The left distributive law uses values only through the index of
the coefficient being computed. Multiplication by a constant
can be expressed by a table product with the constant table. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem table_add_mul (q F R S N A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let mul := tableMul q F R S N
    Γ ⊢[PRAAx] mul (jetAdd q F N A B) C ≐ jetAdd q F N (mul A C) (mul B C) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hm] with [hq] using [subst_jetAdd,subst_tableMul]
  ipra_scope m sh Δ shifting [q,F,R,S,N,A,B,C]
  refine (table_mul_at _ _ _ _ _ _ _ _ hm).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hm).eqSymm)
  refine Prf.eqTrans ?_ (sum_congr _ _ (table_mul_at _ _ _ _ _ _ _ _ hm)
    (table_mul_at _ _ _ _ _ _ _ _ hm)).eqSymm
  refine binomial_add _ _ _ _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hm] using [subst_jetAdd]
  have live := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  exact (jet_entry _ _).eqTrans ((jet_add_at _ _ _ _ _ _ live).eqTrans
    (sum_congr _ _ (jet_entry _ _).eqSymm (jet_entry _ _).eqSymm))

theorem table_mul_add (q F R S N A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    let mul := tableMul q F R S N
    Γ ⊢[PRAAx] mul A (jetAdd q F N B C) ≐ jetAdd q F N (mul A B) (mul A C) := by
  refine (table_mul_comm _ _ _ _ _ _ _ hq hF).eqTrans ((table_add_mul _ _ _ _ _ _ _ _ hq).eqTrans ?_)
  exact jet_add_congr _ _ _ (table_mul_comm _ _ _ _ _ _ _ hq hF) (table_mul_comm _ _ _ _ _ _ _ hq hF)

theorem table_act_mul (q F R S N X A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] tableMul q F R S N (jetAct q F R S N X A) B ≐
      jetAct q F R S N X (tableMul q F R S N A B) := by
  have pos := le_trans Common.one_le_two hq
  refine (table_mul_congr _ _ _ _ _ (table_const_mul _ _ _ _ _ _ _ pos).eqSymm (.eqRefl _)).eqTrans ?_
  exact (table_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans (table_const_mul _ _ _ _ _ _ _ pos)

#print axioms table_add_mul
#print axioms table_mul_add
#print axioms table_act_mul

end LeanProofs.IPRA.Algebra.DividedPowers
