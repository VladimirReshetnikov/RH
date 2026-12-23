import IPRADerivations.Analysis.Polynomials.Representation.RationalAffineRows
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicActionResidue
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! # Signed residues of affine combinations of integral rows

The source rows store the highest coefficient first. The ascending
coefficient program reverses them after the scalar calculation. The
representative of the multiplier need only agree modulo q. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open CyclotomicRowsIntegerCompanion (integerRows)
open GaussianEuclideanDistanceName (fraction)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMultiplicationMatrix (slot_range)
open GaussianSignedScalar (signed signed_neg)
open GaussianTranslatedNonconstant (recode_eq)
open RationalGaussianEmbedding (embed embed_canonical embed_congr embed_negative scalarOne)
open RationalSignedInteger (normalize_one)
open SpreadNeighborIntegralResidue (holds subst_holds)
open TerminalVacuumCyclotomicAffineRows (affineRows affine_embed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q m i G H A a b : PTm n}

theorem signed_scalar_holds (hq : Γ ⊢[PRAAx] le one q)
    (e : Γ ⊢[PRAAx] embed A ≐ signed a b) :
    Γ ⊢[PRAAx] holds (embed A) q (a + pred q*b) :=
  SpreadNeighborIntegralResidue.read hq ((recode_eq _ (embed_canonical _)).eqTrans e)

theorem natural_scalar_holds (d : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] holds (embed (fraction d one)) q d := by
  have h := signed_scalar_holds (A := fraction d one) (a := d) (b := zero) hq
    (embed_congr (normalize_one (ZT.ofNat d)))
  ipra_rw [mul_zero,add_zero] at h using [subst_holds]
  exact h

theorem negative_scalar_holds (d : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] holds (embed (RationalArithmetic.negative (fraction d one))) q (pred q*d) := by
  have e : Γ ⊢[PRAAx] embed (fraction d one) ≐ signed d zero :=
    embed_congr (normalize_one (ZT.ofNat d))
  have h := signed_scalar_holds hq ((embed_negative _).eqTrans
    ((MetricTactics.qnegative_congr e).eqTrans (signed_neg _ _)))
  ipra_rw [zero_add] at h using [subst_holds]
  exact h

theorem affine_holds (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i m)
    (g : Γ ⊢[PRAAx] integerRows G m zero) (h : Γ ⊢[PRAAx] integerRows H m zero)
    (scale : Γ ⊢[PRAAx] holds (embed A) q a) :
    Γ ⊢[PRAAx] holds (embed (cell (affineRows G H A m) i zero)) q
      (inst2 rowResidue i (pairT q G) + a * inst2 rowResidue i (pairT q H)) := by
  ipra_rw [affine_embed G H A m i hi] using [subst_holds]
  exact SpreadNeighborIntegralResidue.add hq (row_holds _ _ _ _ g hi)
    (SpreadNeighborIntegralResidue.multiply hq scale (row_holds _ _ _ _ h hi))

theorem affine_coefficient (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i m)
    (g : Γ ⊢[PRAAx] integerRows G m zero) (h : Γ ⊢[PRAAx] integerRows H m zero)
    (scale : Γ ⊢[PRAAx] holds (embed A) q a) :
    Γ ⊢[PRAAx] rem (inst2 rowCoefficient i (pairT q (pairT m (affineRows G H A m)))) q ≐
      rem (inst2 rowCoefficient i (pairT q (pairT m G)) +
        a * inst2 rowCoefficient i (pairT q (pairT m H))) q := by
  ipra_rw [row_coefficient_at q m (affineRows G H A m) i,row_residue_at,
    row_coefficient_at q m G i,row_coefficient_at q m H i]
  exact (affine_holds hq (slot_range _ _ hi) g h scale).andE₂

theorem add_coefficient (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i m)
    (g : Γ ⊢[PRAAx] integerRows G m zero) (h : Γ ⊢[PRAAx] integerRows H m zero) :
    Γ ⊢[PRAAx] rem (inst2 rowCoefficient i (pairT q (pairT m (affineRows G H scalarOne m)))) q ≐
      rem (inst2 rowCoefficient i (pairT q (pairT m G)) +
        inst2 rowCoefficient i (pairT q (pairT m H))) q :=
  (affine_coefficient hq hi g h (natural_scalar_holds one hq)).eqTrans
    (congrAp2 remF (congrAdd (.eqRefl _) (one_mul _)) (.eqRefl _))

theorem subtract_multiple_coefficient (d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i m)
    (g : Γ ⊢[PRAAx] integerRows G m zero) (h : Γ ⊢[PRAAx] integerRows H m zero) :
    Γ ⊢[PRAAx] rem (inst2 rowCoefficient i (pairT q (pairT m
      (affineRows G H (RationalArithmetic.negative (fraction d one)) m)))) q ≐
      rem (inst2 rowCoefficient i (pairT q (pairT m G)) +
        pred q*d * inst2 rowCoefficient i (pairT q (pairT m H))) q :=
  affine_coefficient hq hi g h (negative_scalar_holds d hq)

#print axioms signed_scalar_holds
#print axioms affine_holds
#print axioms affine_coefficient
#print axioms add_coefficient
#print axioms subtract_multiple_coefficient

end LeanProofs.IPRA.Analysis.RationalMonicAction
