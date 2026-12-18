import IPRADerivations.Algebra.FiniteFields.Annihilators.AnnihilatorAction
import IPRADerivations.Foundations.FilteredEnumeration

/-! # Counting units of a monic polynomial quotient over `𝔽_p`

General monic-quotient unit counter over `𝔽_p[X]/(X^N + H)` without irreducibility
assumptions on `H`, extracted from `SpreadSplit.Green` with zero `GRH/` imports:

- `inverseTest`, `hasInverse`, `parameters`, and `units p N H`:
  counts `x < p^N` possessing a multiplicative inverse `b < p^N` with
  `WordField.mul p N H x b ≐ one` (definitionally identical to
  `SpreadSplit.Green.units p N H`);
- `unit_bounds`: `1 ≤ units p N H ≤ p^N` for any monic polynomial ring
  (`WordField.Annihilator.ring p N H`);
- `hasInverse_cases`, `hasInverse_iff`, `unit_of_mul_one`, `mul_inv_of_unit`:
  exact `{0, 1}` Boolean characterization of `hasInverse`;
- `nonzero_unit`, `zero_rejected`, and `field_units`:
  when `(N, H)` is irreducible (`WordField.valid p N H`),
  `units p N H ≐ monus (pw p N) one` (`p^N − 1`). -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Algebra.PolynomialWords.QuotientUnits

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.BoundedReflection
  (allB exB wit ex_intro ex_elim ex_cases sgB sg_cases one_ne_zero)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank rank_zero rank_succ rank_mono rank_lt_of_kept)
open LeanProofs.IPRA.Signum (sg)
open WordField (valid subst_valid base pos comm right_zero)
open WordField.Annihilator (ring unit_lt act_one act_comm act_zero)
open HeckeColengthPrimePolynomialInverse (prime_polynomial_inverse_correct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseTest : PTm 2 :=
  let z := fstT (var 1)
  eqb (WordField.mul (fstT z) (fstT (sndT z)) (sndT (sndT z))
    (sndT (var 1)) (var 0)) one

def hasInverse : PTm 2 :=
  exB inverseTest (pw (fstT (var 1)) (fstT (sndT (var 1)))) (pairT (var 1) (var 0))

def parameters (p N H : PTm n) : PTm n := pairT p (pairT N H)

/-- Number of invertible residue words `x < p^N` modulo the monic polynomial `(N, H)`. -/
def units (p N H : PTm n) : PTm n := rank hasInverse (pw p N) (parameters p N H)

ipra_subst parameters
ipra_subst units [rank, subst_ap2, subst_parameters]

theorem test_at (p N H a b : PTm n) :
    Γ ⊢[PRAAx] inst2 inverseTest b (pairT (parameters p N H) a) ≐
      eqb (WordField.mul p N H a b) one := by
  ipra_eval [inverseTest, parameters, WordField.subst_mul]

theorem inverse_at (p N H a : PTm n) :
    Γ ⊢[PRAAx] inst2 hasInverse a (parameters p N H) ≐
      exB inverseTest (pw p N) (pairT (parameters p N H) a) := by
  ipra_eval [hasInverse, parameters, exB, allB]

theorem hasInverse_cases (p N H a : PTm n) :
    Γ ⊢[PRAAx] (inst2 hasInverse a (parameters p N H) ≐ zero) ⋎
      (inst2 hasInverse a (parameters p N H) ≐ one) := by
  have hi := inverse_at (Γ := Γ) p N H a
  exact .orE (ex_cases inverseTest (pw p N) (pairT (parameters p N H) a))
    (.orI₁ (hi.wk.eqTrans Prf.hyp0))
    (.orI₂ (hi.wk.eqTrans Prf.hyp0))

theorem sg_hasInverse_eq (p N H a : PTm n) :
    Γ ⊢[PRAAx] sg (inst2 hasInverse a (parameters p N H)) ≐
      inst2 hasInverse a (parameters p N H) := by
  ipra_cases (hasInverse_cases p N H a) as [hz, ho]
  · exact (sg_of_zero hz).eqTrans hz.eqSymm
  · exact (sg_of_ne (.impI (one_ne_zero _ (ho.wk.eqSymm.eqTrans Prf.hyp0)))).eqTrans ho.eqSymm

theorem unit_of_mul_one {p N H a b : PTm n}
    (hb : Γ ⊢[PRAAx] lt b (pw p N))
    (hmul : Γ ⊢[PRAAx] WordField.mul p N H a b ≐ one) :
    Γ ⊢[PRAAx] inst2 hasInverse a (parameters p N H) ≐ one := by
  have e := (test_at p N H a b).eqTrans (eqb_of_eq hmul)
  exact (inverse_at p N H a).eqTrans
    (ex_intro inverseTest (.impI (one_ne_zero _ (e.wk.eqSymm.eqTrans Prf.hyp0))) hb)

/-- Chosen multiplicative inverse witness `< p^N` when `hasInverse = 1`. -/
def inverseWitness (p N H a : PTm n) : PTm n :=
  wit inverseTest (pw p N) (pairT (parameters p N H) a)

theorem mul_inv_of_unit {p N H a : PTm n}
    (hu : Γ ⊢[PRAAx] inst2 hasInverse a (parameters p N H) ≐ one) :
    Γ ⊢[PRAAx] lt (inverseWitness p N H a) (pw p N) ⋏
      WordField.mul p N H a (inverseWitness p N H a) ≐ one := by
  have hex : Γ ⊢[PRAAx] exB inverseTest (pw p N) (pairT (parameters p N H) a) ≐ one :=
    (inverse_at p N H a).eqSymm.eqTrans hu
  have hel := ex_elim inverseTest hex
  let b := inverseWitness p N H a
  have hne : Γ ⊢[PRAAx] neg (eqb (WordField.mul p N H a b) one ≐ zero) :=
    .impI (hel.andE₂.wk.impE ((test_at p N H a b).wk.eqTrans Prf.hyp0))
  have heq : Γ ⊢[PRAAx] WordField.mul p N H a b ≐ one := by
    ipra_cases (eq_or_ne (WordField.mul p N H a b) one) as [hyes, hno] with [hne]
    · exact hyes
    · exact .botE _ (hne.impE (eqb_of_ne hno))
  exact .andI hel.andE₁ heq

private theorem rank_le_bound (K : PTm 2) (B z : PTm n) :
    Γ ⊢[PRAAx] le (rank K B z) B := by
  ipra_induct B using [rank, subst_ap2]
  · exact le_congr (rank_zero K z).eqSymm (.eqRefl zero) (le_refl zero)
  · ipra_step [ih] using [rank, subst_ap2]
    ipra_scope i sh Δ shifting [z]
    have hsg : Δ ⊢[PRAAx] le (sg (inst2 K i z')) one := by
      ipra_cases (sg_cases (inst2 K i z')) as [hz, ho]
      · exact le_congr hz.eqSymm (.eqRefl one) (zero_le one)
      · exact le_congr ho.eqSymm (.eqRefl one) (le_refl one)
    exact le_congr (rank_succ K i z').eqSymm (succ_eq_add_one i).eqSymm (Common.add_le_add ih hsg)

theorem unit_bounds (p N H : PTm n) (h : Γ ⊢[PRAAx] ring p N H) :
    Γ ⊢[PRAAx] le one (units p N H) ⋏ le (units p N H) (pw p N) := by
  have a := unit_lt h
  have c := unit_of_mul_one (a := one) a (act_one h a)
  have d := rank_lt_of_kept hasInverse
    (.impI (one_ne_zero _ (c.wk.eqSymm.eqTrans Prf.hyp0))) a
  exact .andI (le_trans (Common.one_le_succ _) d) (rank_le_bound hasInverse (pw p N) (parameters p N H))

theorem zero_not_unit_of_ring {p N H : PTm n} (h : Γ ⊢[PRAAx] ring p N H) :
    Γ ⊢[PRAAx] inst2 hasInverse zero (parameters p N H) ≐ zero := by
  ipra_cases (hasInverse_cases p N H zero) as [hz, ho] with [h]
  · exact hz
  · have hw := mul_inv_of_unit ho
    let b := inverseWitness p N H zero
    have e0 : _ ⊢[PRAAx] WordField.mul p N H zero b ≐ zero :=
      (act_comm h zero b).eqTrans (act_zero h b)
    exact .botE _ (one_ne_zero _ (hw.andE₂.eqSymm.eqTrans e0))

theorem nonzero_unit {p N H : PTm n} (h : Γ ⊢[PRAAx] valid p N H) {x : PTm n}
    (hx : Γ ⊢[PRAAx] lt x (pw p N)) (nz : Γ ⊢[PRAAx] neg (x ≐ zero)) :
    Γ ⊢[PRAAx] inst2 hasInverse x (parameters p N H) ≐ one := by
  have u := prime_polynomial_inverse_correct p (WordField.width N) N H x (base h) h.andE₁
    h.andE₂.andE₁ (le_refl _) h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂ hx nz
  exact unit_of_mul_one u.andE₁ u.andE₂

theorem zero_rejected {p N H : PTm n} (h : Γ ⊢[PRAAx] valid p N H) :
    Γ ⊢[PRAAx] inst2 hasInverse zero (parameters p N H) ≐ zero :=
  zero_not_unit_of_ring (.andI (base h) (.andI h.andE₂.andE₁ h.andE₂.andE₂.andE₁))

private theorem count_nonzero {p N H : PTm n} (h : Γ ⊢[PRAAx] valid p N H) (i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (pw p N)) :
    Γ ⊢[PRAAx] rank hasInverse (succ i) (parameters p N H) ≐ i := by
  ipra_induct_upto i using [rank, subst_ap2, subst_parameters]
  · refine (rank_succ _ _ _).eqTrans ((congrAdd (rank_zero _ _)
      (sg_of_zero (zero_rejected h))).eqTrans (zero_add _))
  · ipra_step [ih, hj] with [h, hi] using [rank, subst_ap2, subst_parameters, subst_valid]
    have a := lt_of_le_of_lt hj hi
    ipra_scope i sh Δ
    have nz := Common.ne_of_lt (Γ := Δ) (Common.one_le_succ (var 0))
    have t := nonzero_unit h a (.impI (nz.wk.impE Prf.hyp0.eqSymm))
    exact (rank_succ _ _ _).eqTrans ((congrAdd ih
      (sg_of_ne (.impI (one_ne_zero _ (t.wk.eqSymm.eqTrans Prf.hyp0))))).eqTrans
        (succ_eq_add_one _).eqSymm)

/-- An irreducible monic polynomial `(N, H)` over `𝔽_p` has `p^N − 1` quotient units. -/
theorem field_units {p N H : PTm n} (h : Γ ⊢[PRAAx] valid p N H) :
    Γ ⊢[PRAAx] units p N H ≐ monus (pw p N) one := by
  have e := Common.pos_of_one_le (pw_one_le (pos h) N)
  have b : Γ ⊢[PRAAx] pw p N ≐ succ (monus (pw p N) one) :=
    e.eqTrans (congrSucc ((monus_succ (pw p N) zero).eqTrans (congrPred (monus_zero _))).eqSymm)
  unfold units
  exact (congrAp2 (sumF (sgB hasInverse)) b (.eqRefl _)).eqTrans
    (count_nonzero h _ (le_congr (.eqRefl _) b.eqSymm (le_refl _)))

#print axioms test_at
#print axioms inverse_at
#print axioms hasInverse_cases
#print axioms sg_hasInverse_eq
#print axioms unit_of_mul_one
#print axioms mul_inv_of_unit
#print axioms unit_bounds
#print axioms zero_not_unit_of_ring
#print axioms nonzero_unit
#print axioms zero_rejected
#print axioms field_units

end LeanProofs.IPRA.Algebra.PolynomialWords.QuotientUnits
