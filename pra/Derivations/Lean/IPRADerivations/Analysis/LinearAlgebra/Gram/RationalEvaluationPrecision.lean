import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationRow

/-! # Arbitrary precision at a single split prime

The prime is quantified before the requested precision. Each row
is a natural number coding a rational matrix and may depend on the
precision. All quantifiers in the three formulas belong to iPRA. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k E u h L F : PTm n}

def admitsRow (p k E u h : PTm n) :=
  Fm.ex (unitBasisEigenrow (Syn.shift p) (Syn.shift k) (Syn.shift E)
    (Syn.shift u) (Syn.shift h) (var 0))

def splitAtEveryPrecision (p E u h : PTm n) :=
  Fm.all (admitsRow (Syn.shift p) (var 0) (Syn.shift E) (Syn.shift u) (Syn.shift h))

def hasSplitPrime (E u h F : PTm n) :=
  Fm.ex (prime (var 0) ⋏ lt (Syn.shift F) (var 0) ⋏
    splitAtEveryPrecision (var 0) (Syn.shift E) (Syn.shift u) (Syn.shift h))

ipra_subst admitsRow [subst_unitBasisEigenrow]
ipra_subst splitAtEveryPrecision [subst_admitsRow]
ipra_subst hasSplitPrime [subst_prime,subst_splitAtEveryPrecision]

theorem admitsRow_of (row : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L) :
    Γ ⊢[PRAAx] admitsRow p k E u h := by
  unfold admitsRow
  ipra_witness L using [subst_unitBasisEigenrow]
  exact row

theorem admitsRow_at (k : PTm n) (allRows : Γ ⊢[PRAAx] splitAtEveryPrecision p E u h) :
    Γ ⊢[PRAAx] admitsRow p k E u h := by
  ipra_elim allRows at k using [splitAtEveryPrecision,subst_admitsRow]

theorem hasSplitPrime_of (hp : Γ ⊢[PRAAx] prime p) (large : Γ ⊢[PRAAx] lt F p)
    (rows : Γ ⊢[PRAAx] splitAtEveryPrecision p E u h) :
    Γ ⊢[PRAAx] hasSplitPrime E u h F := by
  unfold hasSplitPrime
  ipra_witness p using [subst_prime,subst_lt,subst_splitAtEveryPrecision]
  exact .andI hp (.andI large rows)

#print axioms admitsRow_of
#print axioms admitsRow_at
#print axioms hasSplitPrime_of

end LeanProofs.IPRA.Analysis.RationalSplitColumn
