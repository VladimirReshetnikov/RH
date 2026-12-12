import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalPair

/-! A power-basis test with a bounded loss of p-adic digits.
If the integral closure needs v extra digits in this basis, testing
the (mv+1)-st power absorbs that loss exactly by discreteness of the
valuation. An index theorem is unnecessary for this implication. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalIndex

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialMonicCompanion (rowShape)
open Primes (prime)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero value ratio)
open TerminalCrossScalar (shaped)
open TerminalLocalBasis (field)
open TerminalLocalCoefficient (coefficients)
open TerminalLocalCompanion (rows)
open TerminalLocalRemainder (iterate sound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def repetitions (m v : PTm n) := succ (m*v)

def allowance (m v : PTm n) (e : ZT n) : ZT n :=
  ZT.ofNat (repetitions m v)*e + ZT.ofNat v

def test (p F G m S v : PTm n) (e : ZT n) :=
  let t := allowance m v e
  coefficients p F m ⋏
    rows p (iterate (TerminalCrossScalar.rows F m) G m (ratio p t.pos t.neg) (repetitions m v*S)) m

theorem discrete (A B : ZT n) (t : PTm n)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat (succ t)*A) (ZT.ofNat (succ t)*B+ZT.ofNat t)) :
    Γ ⊢[PRAAx] zle A B := by
  ipra_cases (lt_or_le (B.pos+A.neg) (A.pos+B.neg)) as [bad,good] with [h]
  · have gap : lt (B.pos+A.neg) (A.pos+B.neg) :: Γ ⊢[PRAAx] zle (B+ZT.ofNat one) A := by
      change _ ⊢[PRAAx] le (B.pos+one+A.neg) (A.pos+(B.neg+zero))
      change _ ⊢[PRAAx] le (succ (B.pos+A.neg)) (A.pos+B.neg) at bad
      ipra_le sl bad
    have contra : lt (B.pos+A.neg) (A.pos+B.neg) :: Γ ⊢[PRAAx] zle (ZT.ofNat one) (ZT.ofNat zero) := by
      ipra_zle zsl h + 𝔞 (succ t)*zsl gap
    exact lt_zero_absurd _ (le_congr (add_zero _) (zero_add _) contra)
  · exact good

theorem remove_loss (m S v : PTm n) (x e : ZT n)
    (h : Γ ⊢[PRAAx] zle (-(ZT.ofNat (repetitions m v*S)*x)) (ZT.ofNat m*allowance m v e)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*x)) (ZT.ofNat m*e) := by
  apply discrete _ _ (m*v)
  unfold allowance repetitions at h
  ipra_zle zsl h

theorem bound (p F G m S v : PTm n) (e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hn : Γ ⊢[PRAAx] nonzero (norm (TerminalCrossScalar.rows F m) G m))
    (h : Γ ⊢[PRAAx] test p F G m S v e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (norm (TerminalCrossScalar.rows F m) G m))) (ZT.ofNat m*e) :=
  remove_loss m S v _ e (sound _ _ _ _ _ _ hp hm (Foundations.MasterCertificate.sequence_length _ _ _)
    (shaped _ _) hG hn (field p F m h.andE₁) h.andE₂)

#print axioms discrete
#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalIndex
