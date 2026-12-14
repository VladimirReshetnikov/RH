import IPRADerivations.Algebra.DividedPowers.TableDifferential
import IPRADerivations.Algebra.FiniteSeries.SingleSlot
import IPRADerivations.Combinatorics.BinomialOne

/-! # Multiplication by a divided-power monomial

For a monomial in row i, row m of the product picks up a factor
of the binomial coefficient m choose i. In particular, multiplying
a table by e t scales each shifted derivative by its new index. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_one)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem binomial_monomial_at (q F R S M i e A m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] lt m M) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] binomialConvolution jetEntry jetEntry q F R S (jetMonomial q F M i e) A m ≐
      coeffScale q F (binom m i) (coeffMul q F R S e (entry A (monus m i))) := by
  unfold binomialConvolution
  refine (fold_single_slot _ _ _ _ _ i hq (Common.succ_le_succ hi) ?_).eqTrans ?_
  · ipra_enter [ht,ne] with [hm] using [subst_crossData,subst_jetMonomial]
    have live := lt_of_le_of_lt (Common.le_of_lt_succ ht) hm
    refine (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
    refine (scalar_right_congr _ _ _ ?_).eqTrans (scalar_zero_vec _ _ _)
    exact (mul_pair_congr _ _ _ _ ((jet_entry _ _).eqTrans
      (jet_monomial_miss _ _ _ _ _ _ live ne)) (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)
  refine (sum_congr _ _ (.eqRefl _) ?_).eqTrans (zero_scalar _ _ _ _ hq)
  refine (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  exact scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _ ((jet_entry _ _).eqTrans
    (jet_monomial_hit _ _ _ _ _ _ (lt_of_le_of_lt hi hm) (.eqRefl _))) (jet_entry _ _))

theorem binomial_linear_at (q F R S M e A i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt (succ i) M) :
    Γ ⊢[PRAAx] binomialConvolution jetEntry jetEntry q F R S (jetMonomial q F M one e) A (succ i) ≐
      coeffScale q F (succ i) (coeffMul q F R S e (entry A i)) := by
  refine (binomial_monomial_at _ _ _ _ _ _ _ _ _ hq hi (Common.one_le_succ _)).eqTrans ?_
  ipra_rw [binom_one _ (Common.one_le_succ i),succ_monus_succ,monus_zero]
    using [subst_coeffScale,subst_coeffMul,subst_entry]

namespace TableRing

theorem linear_initial (q F M e : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] entry (jetMonomial q F M one e) zero ≐ coeffZero q F :=
  jet_monomial_miss _ _ _ _ _ _ hM (.impI (succ_ne_zero .hyp0))

theorem table_diff_linear (q F N e : PTm n) :
    Γ ⊢[PRAAx] tableDiff N (jetMonomial q F (succ N) one e) ≐ jetConst q F N e := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_tableDiff,subst_jetMonomial,subst_jetConst]
  have live := Common.succ_le_succ hi
  refine (table_diff_at _ _ _ hi).eqTrans (Prf.eqTrans ?_ (sequence_decode constantBody hi).eqSymm)
  ipra_cases (zero_or_succ (var 0)) as [z,s] with [live]
  · refine (jet_monomial_hit _ _ _ _ _ _ live (congrSucc z.eqSymm)).eqTrans ?_
    ipra_rw [z,constant_zero] using [subst_inst2]
  · refine (jet_monomial_miss _ _ _ _ _ _ live ?_).eqTrans ?_
    · exact .impI (succ_ne_zero (s.wk.eqSymm.eqTrans (succ_inj Prf.hyp0.eqSymm)))
    · ipra_rw [s,constant_succ] using [subst_inst2]

theorem slope_linear (c : TableContext Γ) (e : PTm n) :
    slope c (jetMonomial c.q c.F (succ c.N) one e) = ofTable c (jetConst c.q c.F c.N e) :=
  of_table_congr c (table_diff_linear _ _ _ _)

#print axioms binomial_monomial_at
#print axioms binomial_linear_at
#print axioms linear_initial
#print axioms table_diff_linear
#print axioms slope_linear

end TableRing
end LeanProofs.IPRA.Algebra.DividedPowers
