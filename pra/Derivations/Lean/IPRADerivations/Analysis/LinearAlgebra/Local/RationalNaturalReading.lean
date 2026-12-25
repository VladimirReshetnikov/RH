import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NaturalAgreement

/-! # Reading congruent natural entries in local rational matrices

An entrywise lower bound on valuations of a difference gives ordinary
prime-power congruence wherever both entries are natural codes. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.IntOrder (zabs)
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open RationalDeterminantPrimeIntegral (integral integral_add integral_negative)
open RationalDivision (rationalEq_of_eq subtract_congr)
open RationalMatrixTraceAndProjectors (matSub_at)
open RationalPrimeSumFloor (atLeast floor_of_equal)
open RationalSignedInteger (natCode)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k x : PTm n}

namespace RationalPrimeDivisibility

theorem sDivisible_of_atLeast (ix : Γ ⊢[PRAAx] integral p x)
    (h : Γ ⊢[PRAAx] atLeast p (ZT.ofNat k) x) :
    Γ ⊢[PRAAx] sDivisible p k x := by
  refine .andI ix ?_
  ipra_cases (zero_or_succ (zabs (numeratorOf x))) as [z,pos] with [h]
  · exact dvd_congr z.eqSymm (rem_zero _)
  have high := h.impE (Common.one_le_of_pos pos)
  exact Valuation.dvd_of_exponent_le
    (le_trans (le_add_right _ _) (le_congr (.eqRefl _) (add_zero _) high))

#print axioms sDivisible_of_atLeast

end RationalPrimeDivisibility

namespace RationalMatrixValuation

open RationalPrimeDivisibility (agreesAt nat_integral sDivisible_of_atLeast q_agree_embed residues)

theorem natural_reading {A B m r i j a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] modAt p k A B m r) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r)
    (ha : Γ ⊢[PRAAx] cell A i j ≐ natCode a) (hb : Γ ⊢[PRAAx] cell B i j ≐ natCode b) :
    Γ ⊢[PRAAx] rem a (pw p k) ≐ rem b (pw p k) := by
  have e := (matSub_at A B m r i j hi hj).eqTrans (subtract_congr ha hb)
  have d : Γ ⊢[PRAAx] agreesAt p k (natCode a) (natCode b) :=
    sDivisible_of_atLeast
      (integral_add _ _ _ hp (nat_integral p a hp) (integral_negative _ _ hp (nat_integral p b hp)))
      (floor_of_equal _ _ _ _ hp (rationalEq_of_eq e.eqSymm) (cell_bound h hi hj))
  exact residues hp (q_agree_embed hp d)

#print axioms natural_reading

end RationalMatrixValuation

end LeanProofs.IPRA.Analysis
