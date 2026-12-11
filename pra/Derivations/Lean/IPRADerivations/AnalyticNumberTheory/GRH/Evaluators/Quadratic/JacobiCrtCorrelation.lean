import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.LegendreCorrelation
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CrtProductSum

/-!
# CRT composition of complete quadratic correlations

The positive and negative natural terms represent the signed correlation.
For two coprime moduli the signed CRT sum is the product of the two signed
local sums. At an odd prime the local factors are `p * [a ≡ b mod p] − 1`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiCrtCorrelation

open_ipra
open CrtProductSum (productBody sum_product)
open LegendreCorrelation (pairPosBody pairNegBody pair_correlation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The positive summand of a product of two signed bodies on CRT coordinates. -/
def positiveBody (fPos fNeg gPos gNeg : PTm 2) : PTm 2 :=
  addBody (productBody fPos gPos) (productBody fNeg gNeg)

/-- The negative summand of a product of two signed bodies on CRT coordinates. -/
def negativeBody (fPos fNeg gPos gNeg : PTm 2) : PTm 2 :=
  addBody (productBody fPos gNeg) (productBody fNeg gPos)

private theorem signed_mul {a b c d e f g h : PTm n}
    (left : Γ ⊢[PRAAx] a+e ≐ b+f) (right : Γ ⊢[PRAAx] c+g ≐ d+h) :
    Γ ⊢[PRAAx] (a*c+b*d)+(f*g+e*h) ≐ (a*d+b*c)+(f*h+e*g) := by
  have ac := congrMul left (.eqRefl c)
  have ad := congrMul left (.eqRefl d)
  have fc := congrMul (.eqRefl f) right
  have ec := congrMul (.eqRefl e) right
  ipra_lc natEq ac - natEq ad + natEq fc - natEq ec

/-- Two separate signed sum formulas give a signed sum formula for their CRT product. -/
theorem signed_sum_product (fPos fNeg gPos gNeg : PTm 2) (p q x y e f g h : PTm n)
    (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (coprime : Γ ⊢[PRAAx] gcd p q ≐ one)
    (left : Γ ⊢[PRAAx] ap2 (sumF fPos) p x+e ≐ ap2 (sumF fNeg) p x+f)
    (right : Γ ⊢[PRAAx] ap2 (sumF gPos) q y+g ≐ ap2 (sumF gNeg) q y+h) :
    let data := pairT (pairT p q) (pairT x y)
    Γ ⊢[PRAAx] ap2 (sumF (positiveBody fPos fNeg gPos gNeg)) (p*q) data+(f*g+e*h) ≐
      ap2 (sumF (negativeBody fPos fNeg gPos gNeg)) (p*q) data+(f*h+e*g) := by
  intro data
  have positive := (sum_add (productBody fPos gPos) (productBody fNeg gNeg) (p*q) data).eqTrans
    (congrAdd (sum_product fPos gPos p q x y hp hq coprime) (sum_product fNeg gNeg p q x y hp hq coprime))
  have negative := (sum_add (productBody fPos gNeg) (productBody fNeg gPos) (p*q) data).eqTrans
    (congrAdd (sum_product fPos gNeg p q x y hp hq coprime) (sum_product fNeg gPos p q x y hp hq coprime))
  exact (congrAdd positive (.eqRefl _)).eqTrans ((signed_mul left right).eqTrans
    (congrAdd negative.eqSymm (.eqRefl _)))

private def data (p q a b : PTm n) : PTm n :=
  pairT (pairT p q) (pairT (pairT p (pairT (rem a p) (rem b p))) (pairT q (pairT (rem a q) (rem b q))))

/-- The positive correlation sum over the product of two coprime odd primes. -/
def positive (p q a b : PTm n) : PTm n :=
  ap2 (sumF (positiveBody pairPosBody pairNegBody pairPosBody pairNegBody)) (p*q) (data p q a b)

/-- The negative correlation sum over the product of two coprime odd primes. -/
def negative (p q a b : PTm n) : PTm n :=
  ap2 (sumF (negativeBody pairPosBody pairNegBody pairPosBody pairNegBody)) (p*q) (data p q a b)

/-- The complete correlation for the product of two odd-prime symbols is the product of the local correlations. -/
theorem two_prime_correlation (p q a b : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hq : Γ ⊢[PRAAx] Primes.prime q) (op : Γ ⊢[PRAAx] par p ≐ one) (oq : Γ ⊢[PRAAx] par q ≐ one)
    (coprime : Γ ⊢[PRAAx] gcd p q ≐ one) :
    let d₁ := p*eqb (rem a p) (rem b p)
    let d₂ := q*eqb (rem a q) (rem b q)
    Γ ⊢[PRAAx] positive p q a b+(d₁+d₂) ≐ negative p q a b+(d₁*d₂+one) := by
  intro d₁ d₂
  have posP := Common.pos_of_two_le hp.andE₁
  have posQ := Common.pos_of_two_le hq.andE₁
  have localP := pair_correlation p (rem a p) (rem b p) hp op
    (AnalyticNumberTheory.Multiplicative.rem_lt' posP a) (AnalyticNumberTheory.Multiplicative.rem_lt' posP b)
  have localQ := pair_correlation q (rem a q) (rem b q) hq oq
    (AnalyticNumberTheory.Multiplicative.rem_lt' posQ a) (AnalyticNumberTheory.Multiplicative.rem_lt' posQ b)
  have factored := signed_sum_product pairPosBody pairNegBody pairPosBody pairNegBody p q
    (pairT p (pairT (rem a p) (rem b p))) (pairT q (pairT (rem a q) (rem b q)))
    one d₁ one d₂ posP posQ coprime localP localQ
  have normalizeL : Γ ⊢[PRAAx] positive p q a b+(d₁*one+one*d₂) ≐ positive p q a b+(d₁+d₂) := by ipra_ring
  have normalizeR : Γ ⊢[PRAAx] negative p q a b+(d₁*d₂+one*one) ≐ negative p q a b+(d₁*d₂+one) := by ipra_ring
  exact normalizeL.eqSymm.eqTrans (factored.eqTrans normalizeR)

#print axioms signed_sum_product
#print axioms two_prime_correlation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiCrtCorrelation
