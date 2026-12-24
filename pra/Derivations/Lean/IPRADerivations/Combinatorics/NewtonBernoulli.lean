import IPRADerivations.Combinatorics.Binomial
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.IntOrder
import IPRADerivations.Core.SubstCommand

/-! # Integer Newton coefficients of arithmetic-progression power sums

For f(i) = (a + iN)^k, the coefficient of m in the Newton expansion
of (k+1)! times the sum of f on [0,m) is

    ∑_{j≤k} ((k+1)! / (j+1)) ∑_{i≤j} (−1)^i binom(j,i) f(i).

Here we define this expression directly, separating the two parities.
Each row multiplier is an exact natural quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_quo)
open LeanProofs.IPRA.Combinatorics.Binomial (binom)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def multiplier (k j : PTm n) := quo (fact (succ k)) (succ j)
ipra_subst multiplier [fact]

theorem multiplier_exact {k j : PTm n} (hj : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] succ j * multiplier k j ≐ fact (succ k) :=
  (fact_quo (Order.succ_le_succ hj)).eqSymm

def parameters (p N k a : PTm n) := pairT (pairT p N) (pairT k a)
ipra_subst parameters

def cell (p N k a j i : PTm n) :=
  (eqb (par i) p * pw (a + i*N) k) * binom j i
ipra_subst cell [par,binom,Binomial.bden,fact]

def cellBody : PTm 2 :=
  let x : PTm 2 := fstT (var 1)
  cell (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (sndT (sndT x))
    (sndT (var 1)) (var 0)

theorem cell_at (p N k a j i : PTm n) :
    Γ ⊢[PRAAx] inst2 cellBody i (pairT (parameters p N k a) j) ≐ cell p N k a j i := by
  ipra_eval [cellBody,parameters,subst_cell]

def row (p N k a j : PTm n) :=
  ap2 (sumF cellBody) (succ j) (pairT (parameters p N k a) j)
ipra_subst row [subst_parameters]

def rowBody : PTm 2 :=
  let x : PTm 2 := var 1
  let k := fstT (sndT x)
  multiplier k (var 0) *
    row (fstT (fstT x)) (sndT (fstT x)) k (sndT (sndT x)) (var 0)

theorem row_at (p N k a j : PTm n) :
    Γ ⊢[PRAAx] inst2 rowBody j (parameters p N k a) ≐ multiplier k j * row p N k a j := by
  ipra_eval [rowBody,parameters,subst_multiplier,subst_row]

def part (p N k a : PTm n) := ap2 (sumF rowBody) (succ k) (parameters p N k a)
ipra_subst part [subst_parameters]

/-- The integer Newton expression for (k+1)! N^k B_k(a/N). -/
def beta (N k a : PTm n) : ZT n := ⟨part zero N k a, part one N k a⟩
ipra_subst beta [ZT.subst,subst_part]

theorem beta_congr {N N' k k' a a' : PTm n}
    (hN : Γ ⊢[PRAAx] N ≐ N') (hk : Γ ⊢[PRAAx] k ≐ k') (ha : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] ZT.eq (beta N k a) (beta N' k' a') := by
  have same (p : PTm n) : Γ ⊢[PRAAx] part p N k a ≐ part p N' k' a' :=
    congrAp2 (sumF rowBody) (congrSucc hk)
      (congrPairT (congrPairT (.eqRefl p) hN) (congrPairT hk ha))
  exact congrAdd (same zero) (same one).eqSymm

#print axioms multiplier_exact
#print axioms cell_at
#print axioms row_at
#print axioms subst_beta
#print axioms beta_congr

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
