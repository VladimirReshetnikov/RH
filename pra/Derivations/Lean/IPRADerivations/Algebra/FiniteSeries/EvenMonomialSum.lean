import IPRADerivations.Algebra.FiniteSeries.SingleSlot

/-! # Reading sums supported at the even degrees

Only the j-th summand can contribute at degree j + j. Addition of
zero can reduce its coefficient code, so the raw reading retains this
addition unless the coefficient is already fixed by scaling by one. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def evenMonomials (f g : PTm 2) (q F N m B C : PTm n) :=
  Fm.all (le (var 0) (Syn.shift m) ⟶ inst2 f (var 0) (Syn.shift B) ≐
    jetMonomial (Syn.shift q) (Syn.shift F) (Syn.shift N) (var 0 + var 0)
      (inst2 g (var 0) (Syn.shift C)))
omit [Coefficients] in
ipra_subst evenMonomials [subst_inst2,subst_jetMonomial,Syn.subst_shift,Syn.shift_subst]

omit [Coefficients] in
private theorem double_eq (i : PTm n) : Γ ⊢[PRAAx] two * i ≐ i + i := by ipra_ring

omit [Coefficients] in
private theorem double_ne {i j : PTm n} (h : Γ ⊢[PRAAx] neg (j ≐ i)) :
    Γ ⊢[PRAAx] neg (i + i ≐ j + j) :=
  .impI (h.wk.impE (Common.two_mul_cancel ((double_eq j).eqTrans
    (Prf.hyp0.eqSymm.eqTrans (double_eq i).eqSymm))))

omit [Coefficients] in
private theorem double_ne_odd (i j : PTm n) :
    Γ ⊢[PRAAx] neg (i + i ≐ succ (j + j)) :=
  .impI (even_ne_odd (k := i) (m := j) _ ((double_eq i).eqTrans
    (Prf.hyp0.eqTrans ((succ_eq_add_one _).eqTrans (congrAdd (double_eq j).eqSymm (.eqRefl _))))))

variable (f g : PTm 2) (q F N m B C j : PTm n)

theorem jet_sum_even (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] le j m)
    (hi : Γ ⊢[PRAAx] lt (j + j) N) (h : Γ ⊢[PRAAx] evenMonomials f g q F N m B C) :
    Γ ⊢[PRAAx] entry (jetSum f q F N (succ m) B) (j + j) ≐
      coeffAdd q F (coeffZero q F) (inst2 g j C) := by
  refine (jet_sum_at _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (fold_single_slot _ _ _ _ _ _ hq (Common.lt_succ_of_le hj) ?_).eqTrans ?_
  · ipra_enter [hu,ne] with [hi] using [subst_pairT]
    have row := h.allOpen.wk2.impE (Common.le_of_lt_succ hu)
    exact (jet_slice_at _ _ _ _).eqTrans ((entry_congr row (.eqRefl _)).eqTrans
      (jet_monomial_miss _ _ _ _ _ _ hi (double_ne ne)))
  have row : Γ ⊢[PRAAx] inst2 f j B ≐ jetMonomial q F N (j + j) (inst2 g j C) := by
    ipra_elim h at j with [hj] using [evenMonomials,subst_inst2,subst_jetMonomial]
  exact sum_congr _ _ (.eqRefl _) ((jet_slice_at _ _ _ _).eqTrans
    ((entry_congr row (.eqRefl _)).eqTrans (jet_monomial_hit _ _ _ _ _ _ hi (.eqRefl _))))

theorem jet_sum_even_scale (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] le j m)
    (hi : Γ ⊢[PRAAx] lt (j + j) N) (h : Γ ⊢[PRAAx] evenMonomials f g q F N m B C) :
    Γ ⊢[PRAAx] coeffScale q F one (entry (jetSum f q F N (succ m) B) (j + j)) ≐
      coeffScale q F one (inst2 g j C) := by
  ipra_rw [jet_sum_even _ _ _ _ _ _ _ _ _ hq hj hi h,scalar_sum_vec _ _ _ _ _ hq,
    scalar_zero_vec,zero_scalar _ _ _ _ hq] using [subst_coeffScale,subst_coeffAdd]

theorem jet_sum_even_fixed (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] le j m)
    (hi : Γ ⊢[PRAAx] lt (j + j) N) (h : Γ ⊢[PRAAx] evenMonomials f g q F N m B C)
    (fixed : Γ ⊢[PRAAx] coeffScale q F one (inst2 g j C) ≐ inst2 g j C) :
    Γ ⊢[PRAAx] entry (jetSum f q F N (succ m) B) (j + j) ≐ inst2 g j C := by
  refine (jet_sum_even _ _ _ _ _ _ _ _ _ hq hj hi h).eqTrans ?_
  exact (sum_congr _ _ (.eqRefl _) fixed.eqSymm).eqTrans ((zero_scalar _ _ _ _ hq).eqTrans fixed)

theorem jet_sum_odd (hi : Γ ⊢[PRAAx] lt (succ (j + j)) N)
    (h : Γ ⊢[PRAAx] evenMonomials f g q F N m B C) :
    Γ ⊢[PRAAx] entry (jetSum f q F N (succ m) B) (succ (j + j)) ≐ coeffZero q F := by
  refine (jet_sum_at _ _ _ _ _ _ _ hi).eqTrans (fold_zero _ _ _ _ _ ?_)
  ipra_enter [hu] with [hi] using [subst_pairT]
  have row := h.allOpen.wk.impE (Common.le_of_lt_succ hu)
  exact (jet_slice_at _ _ _ _).eqTrans ((entry_congr row (.eqRefl _)).eqTrans
    (jet_monomial_miss _ _ _ _ _ _ hi (double_ne_odd _ _)))

#print axioms jet_sum_even
#print axioms jet_sum_even_scale
#print axioms jet_sum_even_fixed
#print axioms jet_sum_odd

end LeanProofs.IPRA.Algebra.FiniteSeries
