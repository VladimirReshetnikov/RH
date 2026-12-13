import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotWords

/-! Every spaced coordinate of the lifted determinant reads the corresponding integral polynomial minor coefficient, including zero padding beyond the computed horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 1580000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminant (wordCode)
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient exponent_inside exponent_outside)
open TerminalFillingPolynomialMinor
  (termAddress term_address_bound signedWordsAtDegree polynomialMinor
    horizon subst_horizon horizon_covers computed_minor_coefficient_at_degree)
open TerminalBorderingCofactorCoefficient (retainedLabelRange)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def minorCoefficient (E b m j : PTm n) :=
  let L := horizon E b m
  exponentCoefficient (polynomialMinor E b m L) (m*L) j

theorem address_above (q E b m j : PTm n) (h : Γ ⊢[PRAAx] lt (m*horizon E b m) j) :
    Γ ⊢[PRAAx] addressSum q one E b m j ≐ zero := by
  unfold addressSum
  apply sum_zero_of_bounded
  ipra_enter [_hs] with [h] using [subst_addressParams,subst_horizon]
  ipra_scope s sh Δ shifting [q,E,b,m,j]
  have less := lt_of_le_of_lt (term_address_bound E' b' m' _ (wordCode m' s) m'
    (horizon_covers _ _ _) (le_refl _)) h
  have read := signed_address_scaled (Γ := Δ) q' one E' b' m' j' s (le_refl _)
  ipra_rw [one_mul _] at read using [subst_signedAddress]
  exact (signed_address_at _ _ _ _ _ _ _).eqTrans
    (read.eqTrans (mul_eq_zero_of_right (eqb_of_ne (Common.ne_of_lt less))))

theorem minor_reduction (q E b m j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (addressSum q one E b m j) q ≐
      rem (integerLift q (minorCoefficient E b m j)) q := by
  unfold minorCoefficient
  ipra_cases (lt_or_le (m*horizon E b m) j) as [above,inside] with [hq]
  · ipra_rw [address_above q E b m j above,exponent_outside _ _ _ above,
      integer_lift_zero] using [subst_integerLift]
  · ipra_rw [exponent_inside _ _ _ inside,computed_minor_coefficient_at_degree E b m j inside]
      using [subst_integerLift]
    exact (lift_signed_sum q E b m j hq).eqSymm

theorem lifted_minor (p F S H J E T m N j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le (pw p J * pw (succ T) N) F)
    (hm : Γ ⊢[PRAAx] le m T) (labels : Γ ⊢[PRAAx] retainedLabelRange E m N)
    (hj : Γ ⊢[PRAAx] lt (pw p J*j) F) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] entry (liftDet p F S H (monomialMatrix p F J (succ T) E m) m) (pw p J*j) ≐
      rem (integerLift q (minorCoefficient E (succ T) m j)) q := by
  intro q
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁)
  exact (monomial_det_at p F S H J E T m N _ hp hF hm labels hj).eqTrans
    ((congrAp2 remF (address_sum_scaled q _ E (succ T) m j (pos J)) (.eqRefl q)).eqTrans
      (minor_reduction _ _ _ _ _ (pos _)))

#print axioms address_above
#print axioms minor_reduction
#print axioms lifted_minor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
