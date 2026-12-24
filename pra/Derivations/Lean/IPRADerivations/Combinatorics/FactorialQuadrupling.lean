import IPRADerivations.Combinatorics.CentralBinomial

/-!
# Exact Factorial Doubling and Quadrupling Bounds

Standalone embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` and
`Riemann/` (zero `GRH/` and zero `Riemann/` imports).

Applying `Catalan.cb_fact` (`(2D)! = D!² · C(2D, D)`) and
`CentralBinomial.{central_upper, central_lower}` (`4^N / (2N + 1) ≤ C(2N, N) ≤ 4^N`)
once and twice yields sharp two-sided bounds on `(2D)!` and `(4D)!`:

1. `fact_two_mul_upper`: `(2D)! ≤ (D!)² · 2^{2D}`
2. `fact_two_mul_lower`: `(D!)² · 2^{2D} ≤ (2D + 1) · (2D)!`
3. `fact_four_mul_eq`: `(4D)! = (D!)⁴ · (C(2D, D)² · C(4D, 2D))`
4. `cb_four_factor_upper`: `C(2D, D)² · C(4D, 2D) ≤ 2^{8D}`
5. `cb_four_factor_lower`: `2^{8D} ≤ ((2D + 1)² · (4D + 1)) · (C(2D, D)² · C(4D, 2D))`
6. `fact_four_mul_upper`: `(4D)! ≤ (D!)⁴ · 2^{8D}`
7. `fact_four_mul_lower`: `(D!)⁴ · 2^{8D} ≤ ((2D + 1)² · (4D + 1)) · (4D)!`
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Combinatorics.FactorialQuadrupling

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Combinatorics.Catalan (cb cb_fact)
open LeanProofs.IPRA.Combinatorics.CentralBinomial (central_upper central_lower)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem pw_two_eq_mul (a : PTm n) : Γ ⊢[PRAAx] pw a two ≐ a * a :=
  (pw_succ a one).eqTrans (congrMul (pw_one a) (.eqRefl a))

private theorem pw_four_eq_mul (a : PTm n) :
    Γ ⊢[PRAAx] pw a (num 4) ≐ (a * a) * (a * a) :=
  (pw_succ a (num 3)).eqTrans
    ((congrMul
      ((pw_succ a two).eqTrans (congrMul (pw_two_eq_mul a) (.eqRefl a)))
      (.eqRefl a)).eqTrans (by ipra_ring))

/-- `(2D)! ≤ (D!)² · 2^{2D}` for all `D`. -/
theorem fact_two_mul_upper (D : PTm n) :
    Γ ⊢[PRAAx] le (fact (two * D)) (pw (fact D) two * pw two (two * D)) :=
  le_congr (cb_fact D).eqSymm (congrMul (pw_two_eq_mul (fact D)).eqSymm (.eqRefl _))
    (mul_le_mul_left (fact D * fact D) (central_upper D))

/-- `(D!)² · 2^{2D} ≤ (2D + 1) · (2D)!` for all `D`. -/
theorem fact_two_mul_lower (D : PTm n) :
    Γ ⊢[PRAAx] le (pw (fact D) two * pw two (two * D)) (succ (two * D) * fact (two * D)) :=
  le_congr (congrMul (pw_two_eq_mul (fact D)).eqSymm (.eqRefl _))
    ((congrMul (.eqRefl _) (cb_fact D)).eqTrans (by ipra_ring)).eqSymm
    (mul_le_mul_left (fact D * fact D) (central_lower D))

/-- Exact quadrupling factorization:
`(4D)! = (D!)⁴ · (C(2D, D) · C(2D, D) · C(4D, 2D))`. -/
theorem fact_four_mul_eq (D : PTm n) :
    Γ ⊢[PRAAx] fact (num 4 * D) ≐ pw (fact D) (num 4) * (cb D * cb D * cb (two * D)) := by
  have h4 : Γ ⊢[PRAAx] num 4 * D ≐ two * (two * D) := by ipra_ring
  have h1 : Γ ⊢[PRAAx] fact (num 4 * D) ≐ fact (two * (two * D)) :=
    congrAp2 factF h4 (.eqRefl zero)
  have h2 := cb_fact (Γ := Γ) (two * D)
  have h3 := cb_fact (Γ := Γ) D
  have hrearr : Γ ⊢[PRAAx]
      ((fact D * fact D) * cb D) * ((fact D * fact D) * cb D) * cb (two * D) ≐
      ((fact D * fact D) * (fact D * fact D)) * (cb D * cb D * cb (two * D)) := by
    ipra_ring
  exact h1.eqTrans (h2.eqTrans ((congrMul (congrMul h3 h3) (.eqRefl _)).eqTrans
    (hrearr.eqTrans (congrMul (pw_four_eq_mul (fact D)).eqSymm (.eqRefl _)))))

/-- `C(2D, D) · C(2D, D) · C(4D, 2D) ≤ 2^{8D}` for all `D`. -/
theorem cb_four_factor_upper (D : PTm n) :
    Γ ⊢[PRAAx] le (cb D * cb D * cb (two * D)) (pw two (num 8 * D)) := by
  have hu1 := central_upper (Γ := Γ) D
  have hu2 := central_upper (Γ := Γ) (two * D)
  have h12 : Γ ⊢[PRAAx] le (cb D * cb D) (pw two (two * D) * pw two (two * D)) :=
    Common.mul_le_mul hu1 hu1
  have h123 : Γ ⊢[PRAAx] le (cb D * cb D * cb (two * D))
      (pw two (two * D) * pw two (two * D) * pw two (two * (two * D))) :=
    Common.mul_le_mul h12 hu2
  have hpow : Γ ⊢[PRAAx]
      pw two (two * D) * pw two (two * D) * pw two (two * (two * D)) ≐ pw two (num 8 * D) :=
    ((congrMul (pw_add two (two * D) (two * D)).eqSymm (.eqRefl _)).eqTrans
      (pw_add two (two * D + two * D) (two * (two * D))).eqSymm).eqTrans
      (congrPw (.eqRefl two) (by ipra_ring))
  exact le_congr (.eqRefl _) hpow h123

/-- `2^{8D} ≤ ((2D + 1) · (2D + 1) · (4D + 1)) · (C(2D, D) · C(2D, D) · C(4D, 2D))` for all `D`. -/
theorem cb_four_factor_lower (D : PTm n) :
    Γ ⊢[PRAAx] le (pw two (num 8 * D))
      ((succ (two * D) * succ (two * D) * succ (num 4 * D)) * (cb D * cb D * cb (two * D))) := by
  have hl1 := central_lower (Γ := Γ) D
  have hl2 : Γ ⊢[PRAAx] le (pw two (two * (two * D))) (succ (num 4 * D) * cb (two * D)) :=
    le_congr (.eqRefl _) (congrMul (congrSucc (by ipra_ring)) (.eqRefl _))
      (central_lower (Γ := Γ) (two * D))
  have h12 := Common.mul_le_mul hl1 hl1
  have h123 := Common.mul_le_mul h12 hl2
  have hpow : Γ ⊢[PRAAx]
      pw two (two * D) * pw two (two * D) * pw two (two * (two * D)) ≐ pw two (num 8 * D) :=
    ((congrMul (pw_add two (two * D) (two * D)).eqSymm (.eqRefl _)).eqTrans
      (pw_add two (two * D + two * D) (two * (two * D))).eqSymm).eqTrans
      (congrPw (.eqRefl two) (by ipra_ring))
  exact le_congr hpow (by ipra_ring) h123

/-- `(4D)! ≤ (D!)⁴ · 2^{8D}` for all `D`. -/
theorem fact_four_mul_upper (D : PTm n) :
    Γ ⊢[PRAAx] le (fact (num 4 * D)) (pw (fact D) (num 4) * pw two (num 8 * D)) :=
  le_congr (fact_four_mul_eq D).eqSymm (.eqRefl _)
    (mul_le_mul_left (pw (fact D) (num 4)) (cb_four_factor_upper D))

/-- `(D!)⁴ · 2^{8D} ≤ ((2D + 1) · (2D + 1) · (4D + 1)) · (4D)!` for all `D`. -/
theorem fact_four_mul_lower (D : PTm n) :
    Γ ⊢[PRAAx] le (pw (fact D) (num 4) * pw two (num 8 * D))
      ((succ (two * D) * succ (two * D) * succ (num 4 * D)) * fact (num 4 * D)) :=
  le_congr (.eqRefl _)
    ((congrMul (.eqRefl _) (fact_four_mul_eq D)).eqTrans (by ipra_ring)).eqSymm
    (mul_le_mul_left (pw (fact D) (num 4)) (cb_four_factor_lower D))

end LeanProofs.IPRA.Combinatorics.FactorialQuadrupling
