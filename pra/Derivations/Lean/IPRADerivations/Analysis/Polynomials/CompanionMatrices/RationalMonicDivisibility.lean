import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicActionNorm
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicQuotientAction
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalIntegralMultiplicationMatrix
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFullRank
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralTail

/-! # Local divisibility in a monic quotient

An integral quotient A = B Q gives an inequality of norm valuations.
One can either supply Q with its coefficient identity or read it from
the division program. The numerator and divisor may have poles.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalMonicDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalFullRank (full_of_nonzero)
open RationalGaussianEmbedding (embed_eq_iff embed_multiply)
open RationalIntegralCompanion (rows)
open RationalIntegralMultiplicationMatrix (integral_norm)
open RationalMonicAction (action actions quotientList)
open RationalMonicRepresentation (norm_action)
open RationalMonicScalarNorm (norm multiplicationMatrix)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open RationalMonicSplitProduct (productRemainder)
open RationalPrimeValuation (nonzero value value_nonnegative_of_integral)
open RationalSquareComposition (same mul det_same det_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p F A B Q m : PTm n}

theorem norm_of_equation (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hb : Γ ⊢[PRAAx] rowShape B m zero) (hq : Γ ⊢[PRAAx] rowShape Q m zero)
    (id : Γ ⊢[PRAAx] same (action F A m) (mul (action F B m) (action F Q m) m) m) :
    Γ ⊢[PRAAx] rationalEq (norm F A m) (multiply (norm F B m) (norm F Q m)) := by
  apply (embed_eq_iff _ _).iffMp
  refine (norm_action F A m hm hf ha).eqTrans ((det_same id).eqTrans ?_)
  refine (det_mul (action F B m) (action F Q m) m).eqTrans ?_
  exact (qmul_congr (norm_action F B m hm hf hb).eqSymm (norm_action F Q m hm hf hq).eqSymm).eqTrans
    (embed_multiply _ _).eqSymm

theorem value_le (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hb : Γ ⊢[PRAAx] rowShape B m zero) (hq : Γ ⊢[PRAAx] rowShape Q m zero)
    (f : Γ ⊢[PRAAx] rows p F m) (q : Γ ⊢[PRAAx] rows p Q m)
    (nz : Γ ⊢[PRAAx] nonzero (norm F A m))
    (id : Γ ⊢[PRAAx] same (action F A m) (mul (action F B m) (action F Q m) m) m) :
    Γ ⊢[PRAAx] zle (value p (norm F B m)) (value p (norm F A m)) := by
  have eq := norm_of_equation hm hf ha hb hq id
  have h := RationalPrimeFactors.values p _ _ _ hp nz eq
  have pos := value_nonnegative_of_integral hp (integral_norm _ _ _ _ hp hm hf hq f q)
  ipra_zle zsl pos with ZT.toZ_eq h.andE₂.andE₂

theorem of_remainder (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hb : Γ ⊢[PRAAx] rowShape B m zero) (hq : Γ ⊢[PRAAx] rowShape Q m zero)
    (f : Γ ⊢[PRAAx] rows p F m) (q : Γ ⊢[PRAAx] rows p Q m)
    (nz : Γ ⊢[PRAAx] nonzero (norm F A m))
    (id : Γ ⊢[PRAAx] scalarRows A m ≐ scalarRows (productRemainder F B Q m) m) :
    Γ ⊢[PRAAx] zle (value p (norm F B m)) (value p (norm F A m)) := by
  have a := actions F m A (productRemainder F B Q m) hm id
  have b := RationalMonicAction.product F B Q m hm len hf
  exact value_le hp hm hf ha hb hq f q nz (RationalSquareComposition.trans a b)

def quotient (F A B m : PTm n) := RationalScalarRows.rows (quotientList F A B m) m

theorem of_quotient (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hb : Γ ⊢[PRAAx] rowShape B m zero)
    (f : Γ ⊢[PRAAx] rows p F m) (q : Γ ⊢[PRAAx] rows p (quotient F A B m) m)
    (a : Γ ⊢[PRAAx] nonzero (norm F A m)) (b : Γ ⊢[PRAAx] nonzero (norm F B m)) :
    Γ ⊢[PRAAx] zle (value p (norm F B m)) (value p (norm F A m)) := by
  have reg := full_of_nonzero (multiplicationMatrix F B m) m b
  have h := RationalMonicAction.quotient_list F A B m hm len hf ha hb reg
  exact value_le (Q := quotient F A B m) hp hm hf ha hb
    (RationalScalarRows.shaped (quotientList F A B m) m) f q a h

#print axioms of_remainder
#print axioms of_quotient

end LeanProofs.IPRA.Analysis.RationalMonicDivisibility
