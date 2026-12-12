import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitGreenUnits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldAccepted

/-! For a field the quotient unit search accepts every
nonzero word and rejects zero. This applies in particular
to the label at a primitive place. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit ex_intro ex_elim ex_cases one_ne_zero)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank_lt_size sel sel_spec)
open SpreadSingular (size subst_size partition)
open WordField.Annihilator (unit_lt act_one)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank_zero rank_succ)
open WordField (valid subst_valid base pos comm right_zero)
open HeckeColengthPrimePolynomialInverse (prime_polynomial_inverse_correct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p N H : PTm n}

theorem nonzero_unit (h : Γ ⊢[PRAAx] valid p N H) {x : PTm n}
    (hx : Γ ⊢[PRAAx] lt x (pw p N)) (nz : Γ ⊢[PRAAx] neg (x ≐ zero)) :
    Γ ⊢[PRAAx] inst2 hasInverse x (parameters p N H) ≐ one := by
  have u := prime_polynomial_inverse_correct p (WordField.width N) N H x (base h) h.andE₁ h.andE₂.andE₁
    (le_refl _) h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂ hx nz
  have e := (test_at p N H x _).eqTrans (eqb_of_eq u.andE₂)
  exact (inverse_at _ _ _ _).eqTrans
    (ex_intro inverseTest (.impI (one_ne_zero _ (e.wk.eqSymm.eqTrans .hyp0))) u.andE₁)

theorem zero_rejected (h : Γ ⊢[PRAAx] valid p N H) :
    Γ ⊢[PRAAx] inst2 hasInverse zero (parameters p N H) ≐ zero := by
  refine (inverse_at _ _ _ _).eqTrans ?_
  ipra_cases (ex_cases inverseTest (pw p N) (pairT (parameters p N H) zero)) as [z,o] with [h]
  · exact z
  · have t := ex_elim inverseTest o
    let b := wit inverseTest (pw p N) (pairT (parameters p N H) zero)
    have e := (comm h zero b).eqTrans (right_zero h b)
    exact .botE _ (t.andE₂.impE ((test_at _ _ _ _ _).eqTrans
      (eqb_of_ne (.impI (one_ne_zero _ (Prf.hyp0.eqSymm.eqTrans e.wk))))))

private theorem count_nonzero (h : Γ ⊢[PRAAx] valid p N H) (i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (pw p N)) :
    Γ ⊢[PRAAx] size hasInverse (succ i) (parameters p N H) ≐ i := by
  ipra_induct_upto i using [subst_size,subst_parameters]
  · refine (rank_succ _ _ _).eqTrans ((congrAdd (rank_zero _ _)
      (sg_of_zero (zero_rejected h))).eqTrans (zero_add _))
  · ipra_step [ih,hj] with [h,hi] using [subst_size,subst_parameters,subst_valid]
    have a := lt_of_le_of_lt hj hi
    ipra_scope i sh Δ
    have nz := Common.ne_of_lt (Γ := Δ) (Common.one_le_succ (var 0))
    have t := nonzero_unit h a (.impI (nz.wk.impE Prf.hyp0.eqSymm))
    exact (rank_succ _ _ _).eqTrans ((congrAdd ih
      (sg_of_ne (.impI (one_ne_zero _ (t.wk.eqSymm.eqTrans .hyp0))))).eqTrans
        (succ_eq_add_one _).eqSymm)

theorem field_units (h : Γ ⊢[PRAAx] valid p N H) :
    Γ ⊢[PRAAx] units p N H ≐ monus (pw p N) one := by
  have e := Common.pos_of_one_le (pw_one_le (pos h) N)
  have b : Γ ⊢[PRAAx] pw p N ≐ succ (monus (pw p N) one) :=
    e.eqTrans (congrSucc ((monus_succ (pw p N) zero).eqTrans (congrPred (monus_zero _))).eqSymm)
  unfold units
  exact (show Γ ⊢[PRAAx] size hasInverse (pw p N) (parameters p N H) ≐
    size hasInverse (succ (monus (pw p N) one)) (parameters p N H) by
      ipra_congr (size hasInverse (var 0) (var 1) : PTm 2) with [b,.eqRefl _] using [subst_size]).eqTrans
      (count_nonzero h _ (le_congr (.eqRefl _) b.eqSymm (le_refl _)))

theorem accepted_units {g w : PTm n} (h : Γ ⊢[PRAAx] valid p N H)
    (hg : Γ ⊢[PRAAx] WordField.generator p N H g)
    (hw : Γ ⊢[PRAAx] Labels.Primitive.accepted p N H g w) :
    Γ ⊢[PRAAx] units p N w ≐ monus (pw p N) one :=
  field_units (Labels.Primitive.accepted_primitive h hg hw).andE₁.andE₁

#print axioms nonzero_unit
#print axioms zero_rejected
#print axioms field_units
#print axioms accepted_units

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green
