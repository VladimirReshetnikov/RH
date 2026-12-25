import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicResidualRadius
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianIntegralGridRemainder

/-! # The monic Gaussian polynomial X^(k+1) − y

Appending −y to the coefficients of X^k makes the last Horner step
multiply by the argument and subtract y. Both codes may be arbitrary. -/

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.GaussianRationalPowerDifferencePolynomial

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length append subst_append append_length append_left append_right entry_congr)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianMonicResidualRadius (euclideanCoefficientBounds zero_bounded)
open GaussianRationalHorner (evaluate hornerF horner_congr_entries horner_succ)
open GaussianRationalMetric (bounded subst_bounded qnegative subst_qnegative qsub)
open GaussianRationalMonicReduction (singleton subst_singleton singleton_length singleton_lookup)
open GaussianRationalPowerMinusOne (monomial subst_monomial monomial_length coefficient_at)
open GaussianRationalReciprocal (power power_succ qone qone_bounded bound_congr bounded_negative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def polynomial (k y : PTm n) := append (monomial k) (singleton (qnegative y))

ipra_subst polynomial [subst_append,subst_monomial,subst_singleton,subst_qnegative]

theorem polynomial_length (k y : PTm n) :
    Γ ⊢[PRAAx] length (polynomial k y) ≐ succ (succ k) :=
  (append_length _ _).eqTrans ((congrAdd (monomial_length k) (singleton_length _)).eqTrans
    (succ_eq_add_one _).eqSymm)

private theorem prefix_entry (k y : PTm n) {i : PTm n} (hi : Γ ⊢[PRAAx] lt i (succ k)) :
    Γ ⊢[PRAAx] entry (polynomial k y) i ≐ entry (monomial k) i :=
  append_left (lt_congr (.eqRefl _) (monomial_length k).eqSymm hi)

theorem monic (k y : PTm n) :
    Γ ⊢[PRAAx] entry (polynomial k y) zero ≐ qone :=
  (prefix_entry k y (zero_lt_succ k)).eqTrans ((coefficient_at k zero (zero_lt_succ k)).eqTrans
    (RationalArithmetic.select_zero _ _ _ Signum.sg_zero))

private theorem last_entry (k y : PTm n) :
    Γ ⊢[PRAAx] entry (polynomial k y) (succ k) ≐ qnegative y := by
  have hz : Γ ⊢[PRAAx] lt zero (length (singleton (qnegative y))) :=
    lt_congr (.eqRefl _) (singleton_length _).eqSymm (le_refl one)
  have e := (monomial_length (Γ := Γ) k).eqSymm.eqTrans (add_zero _).eqSymm
  exact (entry_congr (.eqRefl _) e).eqTrans
    ((append_right (a := monomial k) hz).eqTrans (singleton_lookup _))

theorem evaluation (k y z : PTm n) :
    Γ ⊢[PRAAx] evaluate (polynomial k y) z ≐ qsub (power z (succ k)) y := by
  have same : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ k)) ⟶
      entry (Syn.shift (polynomial k y)) (var 0) ≐ entry (Syn.shift (monomial k)) (var 0)) := by
    ipra_enter [hi] using [subst_polynomial,subst_monomial]
    exact prefix_entry _ _ hi
  have headValue := (horner_congr_entries _ _ z _ _ same (le_refl _)).eqTrans
    (GaussianIntegralGridRemainder.monomial_prefix k z k (le_refl k))
  exact (congrAp3 hornerF (polynomial_length k y) (.eqRefl _) (.eqRefl _)).eqTrans
    ((horner_succ _ _ _).eqTrans (qadd_congr
      ((qmul_congr headValue (.eqRefl z)).eqTrans (power_succ z k).eqSymm) (last_entry k y)))

private theorem entry_bound (k : PTm n) {y M i : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hy : Γ ⊢[PRAAx] bounded y M one)
    (hi : Γ ⊢[PRAAx] lt i (length (polynomial k y))) :
    Γ ⊢[PRAAx] bounded (entry (polynomial k y) i) M one := by
  ipra_rcases lt_or_le i (succ k) as h | h with [hM,hy,hi]
  · have e := (prefix_entry k y h).eqTrans (coefficient_at k i h)
    ipra_rcases Common.sg_zero_or_one i as hz | ho with [e,hM]
    · exact bound_congr (e.eqTrans (RationalArithmetic.select_zero _ _ _ hz)).eqSymm
        (.eqRefl _) (.eqRefl _) (bounded_radius_mono_one hM qone_bounded)
    · exact bound_congr (e.eqTrans (RationalArithmetic.select_one _ _ _ ho)).eqSymm
        (.eqRefl _) (.eqRefl _) (zero_bounded M one (le_refl one))
  · have e := le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl _) (polynomial_length k y) hi)) h
    exact bound_congr ((entry_congr (.eqRefl _) e).eqTrans (last_entry k y)).eqSymm
      (.eqRefl _) (.eqRefl _) (bounded_negative y M one (le_refl one) hy)

theorem coefficient_bounds (k : PTm n) {M y : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hy : Γ ⊢[PRAAx] bounded y M one) :
    Γ ⊢[PRAAx] euclideanCoefficientBounds (polynomial k y) M := by
  unfold euclideanCoefficientBounds
  ipra_enter [hi] with [hM,hy] using [subst_polynomial,subst_bounded]
  exact entry_bound _ hM hy hi

#print axioms polynomial
#print axioms subst_polynomial
#print axioms polynomial_length
#print axioms monic
#print axioms evaluation
#print axioms coefficient_bounds

end LeanProofs.IPRA.Analysis.GaussianRationalPowerDifferencePolynomial
