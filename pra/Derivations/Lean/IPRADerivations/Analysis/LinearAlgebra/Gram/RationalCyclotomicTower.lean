import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitField
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.DescendingPrimeFactors

/-! # Split fields along a descending sequence of prime powers

After the odd factors, every prime below the current limit is good
for the trace order and coprime to its conductor. This supplies both
hypotheses for extending the field and its system of rows. The binary
factor may be added last. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.DescendingPrimeFactors (Away)
open LeanProofs.IPRA.AnalyticNumberTheory.CyclotomicDegrees (odd_degree binary_degree)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p M limit : PTm n}
variable {A : TraceOrder n} {G : RowGenerator n}

structure SplitTower (Γ : List (Fm PTm n)) (q M limit : PTm n) (A : TraceOrder n)
    (G : RowGenerator n) : Prop where
  tower : Tower Γ A limit
  split : SplitField Γ q M A G
  away : Away Γ M limit

namespace SplitTower

theorem start (limit : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    SplitTower Γ q one limit seed identityGenerator :=
  ⟨Tower.seed limit, SplitField.start hq, Away.start limit⟩

theorem adjoin (base : SplitTower Γ q M limit A G) (e : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hp : Γ ⊢[PRAAx] prime p)
    (small : Γ ⊢[PRAAx] lt p limit) (odd : Γ ⊢[PRAAx] lt two p) :
    let B := cyclotomic p (pred p) (pw p e)
    let H := (powerGenerator B).tensor G (pw p e * succ (pred p)) M B.dim A.dim
    SplitTower Γ q (pw p (succ e) * M) p (B.tensor A) H := by
  have tower := base.tower.adjoin_odd e hp small odd
  have size := prime_eq_succ_pred hp
  have hm := Common.le_of_lt_succ (lt_congr (.eqRefl _) size odd)
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) e
  have eq := (pw_succ p e).eqTrans (congrMul (.eqRefl _) size)
  have degree := odd_degree (e := e) hp size (.eqRefl (pw p e))
  have cop : Γ ⊢[PRAAx] gcd (pw p e * succ (pred p)) M ≐ one := by
    ipra_rw [← eq] using [↓Gcd.subst_gcd]
    exact base.away.coprime (succ e) hp small
  have gen := cyclotomic_generator hq hm pos size
  have step := base.split.extend hq gen
    (le_congr (.eqRefl _) eq (pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ e))) degree cop tower.field
    (standard_unit (A := cyclotomic p (pred p) (pw p e)) gen.valid.andE₁ rfl)
    (RationalCyclotomic.basis_entries (pred p) pos)
  exact ⟨tower, step.congr (congrMul eq.eqSymm (.eqRefl M)), base.away.extend (succ e) hp small⟩

theorem finish (base : SplitTower Γ q M limit A G) (a : PTm n)
    (hq : Γ ⊢[PRAAx] prime q) (hp : Γ ⊢[PRAAx] prime two)
    (small : Γ ⊢[PRAAx] lt two limit) :
    let B := binary a
    let H := (powerGenerator B).tensor G (pw two (succ a)*two) M B.dim A.dim
    SplitField Γ q (pw two (succ (succ a)) * M) (B.tensor A) H := by
  have eq := pw_succ (Γ := Γ) two (succ a)
  have cop : Γ ⊢[PRAAx] gcd (pw two (succ a)*two) M ≐ one := by
    ipra_rw [← eq] using [↓Gcd.subst_gcd]
    exact base.away.coprime (succ (succ a)) hp small
  have gen := binary_generator a hq
  have step := base.split.extend hq gen
    (le_congr (.eqRefl _) eq (pw_one_le Common.one_le_two _))
    (binary_degree a hp) cop (base.tower.binary_field a hp small)
    (standard_unit (A := binary a) gen.valid.andE₁ rfl)
    (RationalNegacyclic.basis_entries (pw two (succ a)))
  exact step.congr (congrMul eq.eqSymm (.eqRefl M))

#print axioms start
#print axioms adjoin
#print axioms finish

end SplitTower
end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder
