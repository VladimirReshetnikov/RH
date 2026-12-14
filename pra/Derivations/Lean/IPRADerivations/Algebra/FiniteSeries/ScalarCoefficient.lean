import IPRADerivations.Algebra.FiniteSeries.ScalarGap
import IPRADerivations.Algebra.FiniteSeries.CoefficientTest

/-! # Test a scalar action using only its input series

For m = I + 1 below the precision exponent k, use the degree m
equation to compare the coefficient of the outer polynomial with B
after scaling by p^(k−1). The test on T involves no coefficient of
the polynomial and needs no cancellation in the coefficient ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def scalarInputTest (p k F m T B : PTm n) :=
  let q := pw p k
  coeffAdd q F (coeffScale q F (pw p (monus k m)) (entry T m))
    (coeffScale q F (pw p (pred k)) B) ≐ coeffZero q F
omit [Coefficients] in
ipra_subst scalarInputTest [subst_coeffAdd,subst_coeffScale,subst_coeffZero,subst_entry,pw]

variable [ModularCoefficients]

theorem scalar_coefficient_test (p k F R S d I T g B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hd : Γ ⊢[PRAAx] le one d) (width : Γ ⊢[PRAAx] le two I)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (succ d) T one)
    (tan : Γ ⊢[PRAAx] entry T one ≐ coeffScalar (pw p k) F R S p)
    (div : Γ ⊢[PRAAx] jetDivisible (pw p k) F p (succ d) T)
    (supp : Γ ⊢[PRAAx] congruenceSupport (pw p k) F (succ d) I one T)
    (eq : let q := pw p k
      Γ ⊢[PRAAx] jetRescale q F R S (succ d) (coeffScalar q F R S p) T ≐ evalJet q F R S d (succ d) T g)
    (norm : ∀ A : PTm n, let q := pw p k
      Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) A ≐ coeffScale q F one A)
    (hm : Γ ⊢[PRAAx] lt (succ I) (succ d)) (prec : Γ ⊢[PRAAx] lt (succ I) k)
    (test : Γ ⊢[PRAAx] scalarInputTest p k F (succ I) T B) :
    let s := coeffScale (pw p k) F (pw p (pred k))
    Γ ⊢[PRAAx] s (entry g (succ I)) ≐ s B :=
  coeff_test_of_gap _ _ _ _ _ _ _ hp prec (jet_divisible_at _ _ _ _ _ _ div hm)
    (scalar_rescale_gap _ _ _ _ _ _ _ _ _ hq hF hR hd width low tan div supp eq hm norm) test

#print axioms scalar_coefficient_test

end LeanProofs.IPRA.Algebra.FiniteSeries
