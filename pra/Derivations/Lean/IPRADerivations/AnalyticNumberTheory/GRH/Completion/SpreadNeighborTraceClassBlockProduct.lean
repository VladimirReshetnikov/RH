import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.StandardOppositeMatrixValue
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRootEvaluation

/-! # Multiplication in the selected blocks of the lifted basis

The exact trace calculation supplies every required power reading at each
reduced-residue label. Thus the block extracted from the matrix applied
to the quadratic product equals the product of the extracted words at
the full precision of that matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries.StandardMonic
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.Analysis.RationalMonicAction
open CyclotomicRowsIntegerCompanion (integerRows)
open OppositeOrder (order)
open ReducedResidues.UnitOrbit (cycleCount leader_spec)
open TerminalVacuumQuadraticProductRows (constantRows basisRows)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {p D δ j k i x v G H K L : PTm n}

theorem opposite_reads_powers (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D)
    (hi : Γ ⊢[PRAAx] lt i (phi D)) :
    Γ ⊢[PRAAx] readsPowers (pw p k) (order p D) (oppositeRelation p D k) zero
      (oppositePoint p D k i) D :=
  reads_reduced_powers hp hk nd (Common.one_le_succ _) (opposite_relation_lt D k hp.andE₁)
    hD (opposite_point_separated hp hk hD nd small large hi)

theorem opposite_block_mul (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le one D)
    (nd : Γ ⊢[PRAAx] neg (dvd p D))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) D)
    (miss : Γ ⊢[PRAAx] noRoot p δ) (hv : Γ ⊢[PRAAx] lt v (cycleCount f D (p*p) x))
    (g : Γ ⊢[PRAAx] integerRows G (phi D) zero) (h : Γ ⊢[PRAAx] integerRows H (phi D) zero)
    (a : Γ ⊢[PRAAx] integerRows K (phi D) zero) (b : Γ ⊢[PRAAx] integerRows L (phi D) zero) :
    let E := oppositeBlock f p D δ k x v
    Γ ⊢[PRAAx] E (constantRows D δ G H K L) (basisRows D G H K L) ≐
      WordField.mul (pw p k) (order p D) (oppositeRelation p D k) (E G H) (E K L) :=
  opposite_block_mul_of_powers hp hk hD nd small large miss hv
    (opposite_reads_powers hp hk hD nd small large (leader_spec f x hv).andE₁) g h a b

#print axioms opposite_reads_powers
#print axioms opposite_block_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
