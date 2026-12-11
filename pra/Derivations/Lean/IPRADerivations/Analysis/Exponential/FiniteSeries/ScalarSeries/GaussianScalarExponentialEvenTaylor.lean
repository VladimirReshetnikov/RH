import IPRADerivations.Analysis.Exponential.FiniteSeries.ScalarSeries.GaussianScalarExponentialOddTaylor

/-! Exact cancellation of the odd Taylor rows from the sum of the two
scalar exponential prefixes at opposite inputs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianScalarExponentialEvenTaylor

open_ipra
open GaussianRationalHorner (qadd qmul qzero qadd_canonical)
open GaussianRationalMetric (qnegative)
open GaussianRationalReciprocal (power power_zero)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qone qone_canonical)
open GaussianRationalPolynomialExponential
  (inverse_factorial_zero scalarSum scalarBody scalar_sum_zero scalar_body_at)
open GaussianRationalFiniteSum (sum sum_index_congr sum_singleton add_shuffle)
open GaussianReciprocalHorner (qadd_zero_right qmul_one_right)
open GaussianScalarExponentialOddTaylor (scalarTerm even_term odd_term scalar_sum_two_terms)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def evenBody : PTm 2 := scalarTerm (var 1) (two*var 0)
def evenSum (q K : PTm n) : PTm n := sum evenBody (succ K) q

ipra_subst evenSum

theorem even_body_at (q j : PTm n) : inst2 evenBody j q = scalarTerm q (two*j) := by
  simp [evenBody, scalarTerm, inst2]

private theorem even_sum_succ (q K : PTm n) :
    Γ ⊢[PRAAx] evenSum q (succ K) ≐ qadd (evenSum q K) (scalarTerm q (two*succ K)) := by
  simpa only [evenSum, even_body_at] using GaussianRationalFiniteSum.sum_succ (Γ := Γ) evenBody (succ K) q

def evenLaw (q K : PTm n) : Fm PTm n :=
  qadd (scalarSum q (two*K)) (scalarSum (qnegative q) (two*K)) ≐ qadd (evenSum q K) (evenSum q K)

ipra_subst evenLaw

private theorem even_law_zero (q : PTm n) : Γ ⊢[PRAAx] evenLaw q zero := by
  have idx : Γ ⊢[PRAAx] two*zero ≐ (zero : PTm n) := mul_zero two
  have e (a : PTm n) : Γ ⊢[PRAAx] scalarSum a (two*zero) ≐ qone :=
    (sum_index_congr scalarBody (congrSucc idx) (.eqRefl a)).eqTrans (scalar_sum_zero a)
  have row : Γ ⊢[PRAAx] inst2 evenBody zero q ≐ qone := by
    rw [even_body_at]
    have r : Γ ⊢[PRAAx] scalarTerm q (two*zero) ≐ scalarTerm q zero := by
      simpa only [scalar_body_at, scalarTerm] using congrInst2 scalarBody idx (.eqRefl q)
    exact r.eqTrans ((qmul_congr inverse_factorial_zero (power_zero q)).eqTrans (qmul_one_right _ qone_canonical))
  have t := GaussianRationalFiniteSum.sum_singleton evenBody q row qone_canonical
  exact (qadd_congr (e q) (e (qnegative q))).eqTrans (qadd_congr t.eqSymm t.eqSymm)

private theorem even_law_step (q K : PTm n) (ih : Γ ⊢[PRAAx] evenLaw q K) :
    Γ ⊢[PRAAx] evenLaw q (succ K) := by
  let F := scalarSum q (two*K)
  let G := scalarSum (qnegative q) (two*K)
  let a := scalarTerm q (succ (two*K))
  let b := scalarTerm (qnegative q) (succ (two*K))
  let c := scalarTerm q (two*succ K)
  let s := evenSum q K
  have hp := scalar_sum_two_terms (Γ := Γ) q K
  have hn := (scalar_sum_two_terms (Γ := Γ) (qnegative q) K).eqTrans
    (qadd_congr (.eqRefl _) (even_term q (succ K)))
  have odd_zero := (qadd_congr (.eqRefl a) (odd_term (Γ := Γ) q K)).eqTrans (GaussianCoefficientNormOrder.qsub_self a)
  change Γ ⊢[PRAAx] qadd F G ≐ qadd s s at ih
  have update : Γ ⊢[PRAAx] qadd (qadd F G) (qadd a b) ≐ qadd (qadd s s) qzero := qadd_congr ih odd_zero
  have base := (add_shuffle F a G b).eqTrans
    (update.eqTrans (qadd_zero_right (qadd s s) (qadd_canonical s s)))
  have next := even_sum_succ (Γ := Γ) q K
  exact (qadd_congr hp hn).eqTrans ((add_shuffle (qadd F a) c (qadd G b) c).eqTrans
    ((qadd_congr base (.eqRefl _)).eqTrans ((add_shuffle s s c c).eqTrans
      (qadd_congr next.eqSymm next.eqSymm))))

/-- Equal even cutoffs leave exactly twice the finite sum of even Taylor rows. -/
theorem even_taylor_identity (q K : PTm n) : Γ ⊢[PRAAx] evenLaw q K := by
  have hall : Γ ⊢[PRAAx] .all (evenLaw (Syn.shift q) (var 0)) := by
    ipra_qfind [subst_evenLaw]
    · exact even_law_zero q
    · exact even_law_step _ _ Prf.hyp0
  simpa only [subst_evenLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hall.allE K

#print axioms even_taylor_identity

end LeanProofs.IPRA.Analysis.GaussianScalarExponentialEvenTaylor
