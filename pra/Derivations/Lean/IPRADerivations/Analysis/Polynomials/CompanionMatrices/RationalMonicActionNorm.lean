import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianSquareComposition
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicRepresentation
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeFactors

/-! # Norm valuation under two changes of multiplication action

The matrices agree entry by entry in the power basis. Their polynomial
representatives may be coded differently. Only the final norm needs
to be nonzero to read all three valuations. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalMonicRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminant (scalarDet)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed embed_eq_iff embed_multiply)
open RationalMonicAction (action)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (value nonzero value_multiply)
open RationalScalarDeterminantGaussianEmbedding (determinant_embedding)
open RationalSquareComposition (same mul det_same det_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem norm_action (F X m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hx : Γ ⊢[PRAAx] rowShape X m zero) :
    Γ ⊢[PRAAx] embed (norm F X m) ≐ scalarDet (action F X m) m :=
  (determinant_embedding _ _).eqTrans (det_same (represented F X m hm hf hx))

theorem norm_change (F D E X Y m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hd : Γ ⊢[PRAAx] rowShape D m zero) (he : Γ ⊢[PRAAx] rowShape E m zero)
    (hx : Γ ⊢[PRAAx] rowShape X m zero) (hy : Γ ⊢[PRAAx] rowShape Y m zero)
    (h : Γ ⊢[PRAAx] same (action F Y m) (mul (action F E m) (mul (action F D m) (action F X m) m) m) m) :
    Γ ⊢[PRAAx] rationalEq (norm F Y m) (multiply (norm F E m) (multiply (norm F D m) (norm F X m))) := by
  apply (embed_eq_iff _ _).iffMp
  have inner := (embed_multiply (norm F D m) (norm F X m) (Γ := Γ)).eqTrans
    ((qmul_congr (norm_action F D m hm hf hd) (norm_action F X m hm hf hx)).eqTrans
      (det_mul _ _ _).eqSymm)
  have outer := (embed_multiply (norm F E m) _ (Γ := Γ)).eqTrans
    ((qmul_congr (norm_action F E m hm hf he) inner).eqTrans (det_mul _ _ _).eqSymm)
  exact (norm_action F Y m hm hf hy).eqTrans ((det_same h).eqTrans outer.eqSymm)

theorem value_change (p F D E X Y m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hd : Γ ⊢[PRAAx] rowShape D m zero) (he : Γ ⊢[PRAAx] rowShape E m zero)
    (hx : Γ ⊢[PRAAx] rowShape X m zero) (hy : Γ ⊢[PRAAx] rowShape Y m zero)
    (h : Γ ⊢[PRAAx] same (action F Y m) (mul (action F E m) (mul (action F D m) (action F X m) m) m) m)
    (hn : Γ ⊢[PRAAx] nonzero (norm F Y m)) :
    Γ ⊢[PRAAx] ZT.eq (value p (norm F Y m))
      (value p (norm F E m)+(value p (norm F D m)+value p (norm F X m))) := by
  have e := norm_change F D E X Y m hm hf hd he hx hy h
  have outer := RationalPrimeFactors.values p _ _ _ hp hn e
  have nz := RationalPrimeFactors.factors _ _ outer.andE₂.andE₁
  have inner := value_multiply p _ _ hp nz.andE₁ nz.andE₂
  apply ZT.derive
  rw [ZT.toZ_eq outer.andE₂.andE₂,ZT.toZ_add,ZT.toZ_eq inner.andE₂,ZT.toZ_add,ZT.toZ_add,ZT.toZ_add]

#print axioms norm_action
#print axioms norm_change
#print axioms value_change

end LeanProofs.IPRA.Analysis.RationalMonicRepresentation
