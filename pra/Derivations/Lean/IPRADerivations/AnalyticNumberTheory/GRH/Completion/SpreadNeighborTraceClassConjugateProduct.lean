import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.StandardConjugateValue
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRootEvaluation

/-! # Multiplication at a conjugate pair of roots

The same trace reconstruction applies at the inverse point since its
powers remain separated. This evaluates the product at any reduced
label without choosing a different orbit representative. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients (coeffMul)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.Analysis.RationalMonicAction
open CyclotomicRowsIntegerCompanion (integerRows)
open OppositeOrder (order)
open TerminalVacuumQuadraticProductRows (constantRows basisRows)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p D δ j k i G H K L : PTm n}

theorem conjugate_reads_powers (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D)
    (hi : Γ ⊢[PRAAx] lt i (phi D)) :
    Γ ⊢[PRAAx] readsPowers (pw p k) (order p D) (oppositeRelation p D k) zero
      (conjugatePoint p D k i) D :=
  reads_reduced_powers hp hk nd (Common.one_le_succ _) (opposite_relation_lt D k hp.andE₁)
    hD (conjugate_point_spec hp hk hD nd small large hi).andE₂

theorem conjugate_value_mul (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D)
    (miss : Γ ⊢[PRAAx] noRoot p δ) (hi : Γ ⊢[PRAAx] lt i (phi D))
    (g : Γ ⊢[PRAAx] integerRows G (phi D) zero) (h : Γ ⊢[PRAAx] integerRows H (phi D) zero)
    (a : Γ ⊢[PRAAx] integerRows K (phi D) zero) (b : Γ ⊢[PRAAx] integerRows L (phi D) zero) :
    let E := conjugateValue p D δ k i
    Γ ⊢[PRAAx] E (constantRows D δ G H K L) (basisRows D G H K L) ≐
      coeffMul (pw p k) (order p D) (oppositeRelation p D k) zero (E G H) (E K L) :=
  conjugate_value_mul_of_powers hp hk hD nd small large miss
    (conjugate_reads_powers hp hk hD nd small large hi) g h a b

#print axioms conjugate_reads_powers
#print axioms conjugate_value_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
