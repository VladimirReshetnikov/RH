import IPRADerivations.Foundations.SignedRounding
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicBasisTest

/-! A power-basis test with a bounded loss of p-adic digits.
If the integral closure needs v extra digits in this basis, testing
the (mv+1)-st power absorbs that loss exactly by discreteness of the
valuation. An index theorem is unnecessary for this implication. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.RationalMonicIndexBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open GaussianPolynomialMonicCompanion (rowShape)
open Primes (prime)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero value ratio)
open RationalScalarRows (shaped)
open RationalMonicBasisTest (field)
open RationalIntegralBuffers (coefficients)
open RationalIntegralCompanion (rows)
open RationalMonicIteration (iterate sound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Foundations.SignedRounding (repetitions allowance discrete remove_loss)

def test (p F G m S v : PTm n) (e : ZT n) :=
  let t := allowance m v e
  coefficients p F m ⋏
    rows p (iterate (RationalScalarRows.rows F m) G m (ratio p t.pos t.neg) (repetitions m v*S)) m

theorem bound (p F G m S v : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm (RationalScalarRows.rows F m) G m))
    (h : Γ ⊢[PRAAx] test p F G m S v e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (norm (RationalScalarRows.rows F m) G m))) (ZT.ofNat m*e) :=
  remove_loss m S v _ e (sound _ _ _ _ _ _ hp hm (Foundations.MasterCertificate.sequence_length _ _ _)
    (shaped _ _) hG hn (field p F m h.andE₁) h.andE₂)

#print axioms bound

end LeanProofs.IPRA.Analysis.RationalMonicIndexBound
