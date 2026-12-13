import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullOuterFold

/-! Compute the natural scalar and the lifted monomial separately.
The scalar contains the multinomial in the heights and the product
of the multinomials in the active heights. -/

set_option autoImplicit false
set_option maxHeartbeats 1730000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open TerminalFillingKronecker (totalDegree)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def localWeightBody : PTm 2 :=
  multinomial (entry (var 1) (succ (var 0))) (succ (var 0))

def outerScale (C N : PTm n) :=
  let D := heightDegrees C N
  multinomial D N * heightFold localWeightBody (var 0 * var 1) D one C N
ipra_subst outerScale

theorem outer_scale_mixed (p C N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] dvd p (multinomial (heightDegrees C N) N)) :
    Γ ⊢[PRAAx] dvd p (outerScale C N) :=
  LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_mul' (ValuationMul.p_pos hp.andE₁) _ h

theorem outer_scale_pure (p e C N i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (degree : Γ ⊢[PRAAx] outerDegree C N ≐ pw p e)
    (pure : Γ ⊢[PRAAx] pureAt (heightDegrees C N) N (pw p e) i)
    (oneCoeff : Γ ⊢[PRAAx] multinomial (heightDegrees C N) N ≐ one) :
    Γ ⊢[PRAAx] outerScale C N ≐ multinomial (entry C (succ i)) (succ i) := by
  refine (congrMul oneCoeff (height_fold_pure localWeightBody _ _ _ _ _ _ _ _ hp degree pure)).eqTrans
    ((one_mul _).eqTrans ?_)
  ipra_eval [localWeightBody,subst_multinomial,subst_entry]

private def hData (p F S H C X k : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H)) (pairT C (pairT X k))

private def hFactor : PTm 2 :=
  let a := fstT (var 1)
  let z := sndT (var 1)
  let h := succ (var 0)
  liftMonomial (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (entry (fstT (sndT z)) h) (sndT (sndT z)) (entry (fstT z) h) h

private def hMultiply : PTm 3 :=
  let a := fstT (var 2)
  liftMul (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a)) (var 0) (var 1)

def outerMonomial (p F S H C X N k : PTm n) :=
  heightFold hFactor hMultiply (heightDegrees C N) (unit (liftPacket p F S H))
    (hData p F S H C X k) N
ipra_subst outerMonomial [hData]

theorem outer_monomial_pure (p F S H e C X N k i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (degree : Γ ⊢[PRAAx] outerDegree C N ≐ pw p e)
    (pure : Γ ⊢[PRAAx] pureAt (heightDegrees C N) N (pw p e) i) :
    Γ ⊢[PRAAx] outerMonomial p F S H C X N k ≐
      liftMonomial p F S H (entry X (succ i)) k (entry C (succ i)) (succ i) := by
  refine (height_fold_pure hFactor hMultiply _ _ _ _ _ _ _ hp degree pure).eqTrans ?_
  ipra_eval [hFactor,hData,subst_liftMonomial,subst_entry]

#print axioms outer_scale_mixed
#print axioms outer_scale_pure
#print axioms outer_monomial_pure

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
