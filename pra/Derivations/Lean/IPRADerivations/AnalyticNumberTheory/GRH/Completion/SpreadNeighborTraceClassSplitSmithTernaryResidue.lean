import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryPairCount

/-! For primes different from three the chart denominator is one
modulo three, with an explicit quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open SpreadCodedKroneckerDeterminant (isIntCell isIntCell_congr integerCells integerRow integerCells_at
  subst_integerCells subst_integerRow subst_isIntCell isIntCell_signed eq_signed_of_isIntCell)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr subst_signed)
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)

variable {A B D N X Y U V i j a b : PTm n}
local notation "triple" => signed (num 3) zero
open SpreadNeighborSplitChart (halfRank)
open SpreadNeighborSplitWeak (width)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {p k q l t : PTm n}

def adjust (u v : PTm n) := num 3*u*u+two*u*v+pred v

def coeff (p : PTm n) := adjust (quo p (num 3)) (rem p (num 3))
def coeffPair (p q : PTm n) := coeff p*(q*q)+coeff q

theorem residue_square (lo : Γ ⊢[PRAAx] lt zero b) (hi : Γ ⊢[PRAAx] lt b (num 3)) :
    Γ ⊢[PRAAx] b*b ≐ pred b*num 3+one := by
  ipra_rcases lt_or_le one b as g | g with [lo,hi]
  · have e : _ ⊢[PRAAx] b ≐ two := le_antisymm (by ipra_le! with [hi]) g
    ipra_rw [e,show _ ⊢[PRAAx] pred two ≐ one from pred_succ one]
    ipra_ring
  · have e := le_antisymm g lo
    ipra_rw [e,show _ ⊢[PRAAx] pred one ≐ zero from pred_succ zero]
    ipra_ring

theorem adjusted (r : Γ ⊢[PRAAx] p ≐ num 3*a+b) (lo : Γ ⊢[PRAAx] lt zero b)
    (hi : Γ ⊢[PRAAx] lt b (num 3)) : Γ ⊢[PRAAx] p*p ≐ adjust a b*num 3+one := by
  refine (congrMul r r).eqTrans ?_
  ipra_lc [adjust] natEq (residue_square lo hi)

theorem prime_square (hp : Γ ⊢[PRAAx] prime p) (ne : Γ ⊢[PRAAx] neg (p ≐ num 3)) :
    Γ ⊢[PRAAx] p*p ≐ coeff p*num 3+one := by
  have r := div_mod_at (Γ := Γ) (x := p) (.eqRefl (num 3))
  refine adjusted r.andE₁ ?_ r.andE₂
  ipra_rcases lt_or_eq_of_le (zero_le (rem p (num 3))) as g | g with [hp,ne]
  · exact g
  · exact .botE _ (ne.impE (prime_eq_of_dvd hp (le_succ_self two) g.eqSymm).eqSymm)

theorem prime_pair (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (u : Γ ⊢[PRAAx] neg (p ≐ num 3)) (v : Γ ⊢[PRAAx] neg (q ≐ num 3)) :
    Γ ⊢[PRAAx] p*(p*q*q) ≐ coeffPair p q*num 3+one := by
  have d := congrMul (prime_square hp u) (Prf.eqRefl (q*q))
  ipra_lc [coeffPair] natEq d + natEq (prime_square hq v)

#print axioms residue_square
#print axioms adjusted
#print axioms prime_square
#print axioms prime_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
