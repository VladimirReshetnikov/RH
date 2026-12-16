import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.PolynomialWords.QuadraticLog
import IPRADerivations.DiophantineNumberTheory.GaussLemma
import IPRADerivations.DiophantineNumberTheory.FermatTwoSquares

/-! # Frobenius on a square root of `−c` at a prime where `−c` is not a square

Over coefficients modulo an odd prime `q` with no root of `x² + c`, let
`α·α = −c`. Euler's criterion (`euler_nr`) gives `(−c)^((q−1)/2) ≡ −1`,
so `α^q = α·(α²)^((q−1)/2) = −α`. This is the statement that Frobenius
acts as the nontrivial automorphism on the square root of `−7` at a prime
inert in `ℚ(√−7)`. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_log_negative)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb euler_nr)
open LeanProofs.IPRA.DiophantineNumberTheory.PairProduct (sqB sq_search_witness)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.Foundations.BoundedReflection (exB wit ex_cases)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Without a root of `x² + c` modulo the prime `q`, the residue bit of `(q−1)·c` is zero. -/
theorem residue_bit_opposite (q c : PTm n) (hq : Γ ⊢[PRAAx] prime q) (miss : Γ ⊢[PRAAx] noRoot q c) :
    Γ ⊢[PRAAx] rb q (pred q * c) ≐ zero := by
  have hM := prime_eq_succ_pred hq
  refine .orE (ex_cases sqB q (pairT q (pred q * c))) Prf.hyp0 ?_
  have w := sq_search_witness (Γ := (rb q (pred q * c) ≐ one) :: Γ) Prf.hyp0
  let x := wit sqB q (pairT q (pred q * c))
  unfold noRoot at miss
  have miss' : ((rb q (pred q * c) ≐ one) :: Γ) ⊢[PRAAx] _ := miss.wk
  ipra_specialize miss' at x as nx with [w.andE₁] using [neg,rem,pw]
  have qc : ((rb q (pred q * c) ≐ one) :: Γ) ⊢[PRAAx] pred q * c + c ≐ q * c :=
    (succ_mul _ _).eqSymm.eqTrans (congrMul hM.wk.eqSymm (.eqRefl c))
  have zero_qc : ((rb q (pred q * c) ≐ one) :: Γ) ⊢[PRAAx] rem (q * c) q ≐ zero :=
    (div_mod_unique_at (x := q * c) (q := c) (r := zero) hM.wk (add_zero _).eqSymm
      (Order.zero_lt_of_eq_succ hM.wk)).andE₂
  have sq : ((rb q (pred q * c) ≐ one) :: Γ) ⊢[PRAAx] pw x two ≐ x * x := Common.pw_two x
  have hit : ((rb q (pred q * c) ≐ one) :: Γ) ⊢[PRAAx] rem (pw x two + c) q ≐ zero :=
    (rem_add_congr hM.wk ((congrAp2 remF sq (.eqRefl _)).eqTrans w.andE₂) (.eqRefl _)).eqTrans
      ((congrAp2 remF qc (.eqRefl _)).eqTrans zero_qc)
  exact .botE _ (nx.impE hit)

/-- Euler's criterion for `−c`: `((q−1)·c)^((q−1)/2) ≡ −1` modulo `q`. -/
theorem euler_opposite (q c : PTm n) (hq : Γ ⊢[PRAAx] prime q) (hodd : Γ ⊢[PRAAx] par q ≐ one)
    (miss : Γ ⊢[PRAAx] noRoot q c) :
    Γ ⊢[PRAAx] rem (pw (pred q * c) (half q)) q ≐ pred q := by
  have unit := (noRoot_log_negative q one c hq (le_refl _) miss).andE₁
  have nd : Γ ⊢[PRAAx] neg (dvd q (pred q * c)) := by
    refine .impI (unit.wk.impE ?_)
    exact dvd_congr (congrMul (congrPred (pw_one q).eqSymm) (.eqRefl c)) Prf.hyp0
  have g1 := gcd_prime hq nd
  have g2 := Euler.cop_comm' hq.andE₁ g1
  exact euler_nr hq hodd g1 g2 (residue_bit_opposite q c hq miss)

variable [Coefficients] [ModularCoefficients]

/-- `α^q = −α` for a unit-fixed `α` with `α·α = −c` at an odd prime `q` without a root of
`x² + c`. -/
theorem frobenius_opposite_root (q F R S c α : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hodd : Γ ⊢[PRAAx] par q ≐ one)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (miss : Γ ⊢[PRAAx] noRoot q c)
    (αfix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) α ≐ α)
    (sq : Γ ⊢[PRAAx] coeffMul q F R S α α ≐ coeffScale q F (pred q) (coeffScalar q F R S c)) :
    Γ ⊢[PRAAx] coeffPower q F R S α q ≐ coeffScale q F (pred q) α := by
  have h2 := hq.andE₁
  have pos := le_trans Common.one_le_two h2
  let u := coeffUnit q F R S
  let h := half q
  have pow1 : Γ ⊢[PRAAx] coeffPower q F R S α one ≐ α :=
    (coeff_power_succ _ _ _ _ _ _).eqTrans
      ((mul_pair_congr _ _ _ _ (coeff_power_zero _ _ _ _ _) (.eqRefl _)).eqTrans αfix)
  have pow2 : Γ ⊢[PRAAx] coeffPower q F R S α two ≐ coeffScalar q F R S (pred q * c) :=
    (coeff_power_succ _ _ _ _ _ _).eqTrans ((mul_pair_congr _ _ _ _ pow1 (.eqRefl _)).eqTrans
      (sq.eqTrans (scale_mul _ _ _ _ _ pos)))
  have euler : Γ ⊢[PRAAx] coeffScale q F (rem (pw (pred q * c) h) q) u ≐ coeffScale q F (pred q) u := by
    ipra_rw [euler_opposite q c hq hodd miss] using [subst_coeffScale]
  have half_pow : Γ ⊢[PRAAx] coeffPower q F R S α (two * h) ≐ coeffScalar q F R S (pred q) :=
    (coeff_power_mul _ _ _ _ _ _ _ h2 hF hR).eqTrans
      ((coeff_power_congr _ _ _ _ pow2 (.eqRefl _)).eqTrans
        ((coeff_scalar_power _ _ _ _ _ _ h2 hF hR).eqTrans
          ((coeff_scale_rem _ _ _ _ pos).eqTrans euler)))
  refine (coeff_power_congr _ _ _ _ (.eqRefl _) (odd_of hodd)).eqTrans ?_
  refine (coeff_power_add _ _ _ _ _ _ _ h2 hF hR).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ half_pow pow1).eqTrans ?_
  exact (coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans (scalar_right_congr _ _ _ αfix)

#print axioms residue_bit_opposite
#print axioms euler_opposite
#print axioms frobenius_opposite_root

end LeanProofs.IPRA.Algebra.FiniteSeries
