import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitRoots

/-! Both evaluations satisfy the quadratic relation. Their conjugate pairings in the basis 1, ω reduce to the original ordinary integral block, including the 4620 entry. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_mul_congr2)
open LeanProofs.IPRA.Foundations.ChineseRemainder (eq_add_quo_of_rem_eq rem_eq_of_eq)
variable {d t E : PTm n}

open SpreadNeighborOrdinaryBlock (block block_at blockValue subst_blockValue lt_two_cases)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open SourceCoefficientReductionSignedScalar (signed signed_congr)
open SpreadNeighborCoefficientCount (natural_signed)
variable {a b M : PTm n}

theorem quadratic (u : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (s : Γ ⊢[PRAAx] rem (a+b) M ≐ rem one M)
    (r : Γ ⊢[PRAAx] rem (a*b) M ≐ rem (num 2310) M) :
    Γ ⊢[PRAAx] rem (a*a+num 2310) M ≐ rem a M := by
  refine (rem_add_congr u (.eqRefl _) r.eqSymm).eqTrans ?_
  have e : Γ ⊢[PRAAx] a*a+a*b ≐ a*(a+b) := by ipra_ring
  exact (congrAp2 remF e (.eqRefl _)).eqTrans ((rem_mul_congr2 u (.eqRefl _) s).eqTrans
    (congrAp2 remF (Common.mul_one_right a) (.eqRefl _)))

theorem order_relation (hp : Γ ⊢[PRAAx] Primes.prime p) (hq : Γ ⊢[PRAAx] le one q)
    (ap : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    let a := alpha p q
    let b := beta p q
    Γ ⊢[PRAAx] (rem (a*a+num 2310) (p*p) ≐ rem a (p*p)) ⋏
      (rem (b*b+num 2310) (p*p) ≐ rem b (p*p)) := by
  have u := square_positive hp
  have h := roots hp hq ap
  exact .andI (quadratic u h.andE₁ h.andE₂) (quadratic u
    ((congrAp2 remF (add_comm _ _) (.eqRefl _)).eqTrans h.andE₁)
    ((congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans h.andE₂))

def binary (a b i j : PTm n) := pw a i * pw b j + pw b i * pw a j

ipra_subst binary

theorem binary_block (u : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (s : Γ ⊢[PRAAx] rem (a+b) M ≐ rem one M)
    (r : Γ ⊢[PRAAx] rem (a*b) M ≐ rem (num 2310) M)
    (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] rem (binary a b i j) M ≐ rem (blockValue i j) M := by
  unfold binary blockValue
  ipra_cases (lt_two_cases hi) as [i₀,i₁] with [hj,u,s,r]
  · ipra_cases (lt_two_cases hj) as [j₀,j₁] with [i₀,s]
    · ipra_rw [i₀,j₀,pw_zero,pw_zero,monus_zero]
      exact congrAp2 remF (by ipra_ring) (.eqRefl _)
    · ipra_rw [i₀,j₁,pw_zero,pw_zero,pw_one,pw_one,monus_zero,monus_self]
      exact (congrAp2 remF (by ipra_ring) (.eqRefl _)).eqTrans
        (s.eqTrans (congrAp2 remF (by ipra_ring) (.eqRefl _)))
  ipra_cases (lt_two_cases hj) as [j₀,j₁] with [i₁,s,r,u]
  · ipra_rw [i₁,j₀,pw_one,pw_one,pw_zero,pw_zero,monus_zero,monus_self]
    exact (congrAp2 remF (by ipra_ring) (.eqRefl _)).eqTrans
      (s.eqTrans (congrAp2 remF (by ipra_ring) (.eqRefl _)))
  ipra_rw [i₁,j₁,pw_one,pw_one,monus_self]
  exact (congrAp2 remF (by ipra_ring) (.eqRefl _)).eqTrans
    ((rem_add_congr u r r).eqTrans (congrAp2 remF (by ipra_ring) (.eqRefl _)))

#print axioms order_relation
#print axioms binary_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
