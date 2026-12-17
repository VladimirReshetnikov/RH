import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphDivisor

/-! A prime power covering the graph index makes the inverse
determinant integral at that prime. The same bound works on either
side of a pairing, since transposition preserves the determinant. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open GaussianRationalRowIndependence (transpose)
open RationalArithmetic (multiply)
open RationalBlockTriangular (determinant_transpose)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (reciprocal)
open RationalPrimeValuation (congr_value nonzero ratio value value_ratio)
open RationalPrimeValuationOrder (integral_divide_of_le zle_congr)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem RationalPrimeValuationOrder.integral_ratio_reciprocal {p x : PTm n} {c : ZT n}
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] nonzero x)
    (price : Γ ⊢[PRAAx] zle (value p x) c) :
    Γ ⊢[PRAAx] integral p (multiply (ratio p c.pos c.neg) (reciprocal x)) :=
  integral_divide_of_le hp hx (.impI (zle_congr (.eqRefl _)
    (value_ratio p c.pos c.neg hp).andE₂.eqSymm price).wk)

namespace RationalGraphColumns

theorem graph_bound (W L k c : PTm n) {p : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (price : Γ ⊢[PRAAx] le (val p (divisor W L k)) c) :
    Γ ⊢[PRAAx] zle (value p (determinant (S W L k) k)) (ZT.ofNat c) := by
  have cost := le_congr (divisor_val W L k hp) (.eqRefl _) price
  ipra_zle sl cost with -ZT.toZ_eq (index W L k hp)

theorem graph_ratio (W L k c : PTm n) {p : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (price : Γ ⊢[PRAAx] le (val p (divisor W L k)) c) :
    Γ ⊢[PRAAx] integral p
      (multiply (ratio p c zero) (reciprocal (determinant (S W L k) k))) := by
  ipra_rcases spec (Γ := Γ) W L k as ⟨_,_,_,_,_,nz⟩
  exact RationalPrimeValuationOrder.integral_ratio_reciprocal (c := ZT.ofNat c) hp nz
    (graph_bound W L k c hp price)

theorem graph_ratio_transpose (W L k c : PTm n) {p : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (price : Γ ⊢[PRAAx] le (val p (divisor W L k)) c) :
    Γ ⊢[PRAAx] integral p
      (multiply (ratio p c zero) (reciprocal (determinant (transpose (S W L k) k k) k))) := by
  ipra_rcases spec (Γ := Γ) W L k as ⟨_,_,_,_,_,nz⟩
  have t := congr_value p _ _ hp nz (determinant_transpose (S W L k) k)
  exact RationalPrimeValuationOrder.integral_ratio_reciprocal (c := ZT.ofNat c) hp t.andE₁
    (zle_congr t.andE₂.eqSymm (.eqRefl _) (graph_bound W L k c hp price))

#print axioms RationalPrimeValuationOrder.integral_ratio_reciprocal
#print axioms graph_bound
#print axioms graph_ratio
#print axioms graph_ratio_transpose

end RationalGraphColumns
end LeanProofs.IPRA.Analysis
