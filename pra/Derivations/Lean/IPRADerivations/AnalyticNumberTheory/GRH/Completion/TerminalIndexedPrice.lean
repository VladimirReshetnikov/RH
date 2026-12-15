import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedClearing

/-! In the monic quotient, test the changed determinant and the
clearing quotient at independent powers. Each test allows its own
loss of power-basis digits. The signed budgets of the two factors
may be of either sign. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedFactors

export LeanProofs.IPRA.Analysis.RationalPrimeFactors (factors values)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedFactors

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedPrice

open_ipra
open LeanProofs.IPRA.Analysis
open PolynomialBisection (zle_congr)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed_equal embed_eq_iff)
open RationalMonicScalarNorm (norm)
open RationalMonicSplitProduct (productRemainder)
open RationalPrimeValuation (value nonzero ratio)
open TerminalCrossScalar (rows shaped)
open TerminalLocalCoefficient (coefficients)
open TerminalLocalIndex (repetitions allowance)
open TerminalLocalRemainder (iterate)
open TerminalWeightedClearing (amount read)
open TerminalWeightedIndex (commute)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def relations (F m X Y U Z C D : PTm n) :=
  let f := rows F m
  let z := rows Z m
  let d := rows D m
  let c := rows C m
  X ≐ productRemainder f (rows Y m) (rows U m) m ⋎
    (X ≐ productRemainder f c z m ⋏
     rows Y m ≐ productRemainder f d z m ⋏
     c ≐ productRemainder f d (rows U m) m)

def digits (p F m G S v : PTm n) (a : ZT n) :=
  let t := allowance m v a
  TerminalLocalCompanion.rows p
    (iterate (rows F m) (rows G m) m (ratio p t.pos t.neg) (repetitions m v*S)) m

def test (p F m X Y U Z C D S v w : PTm n) (a b e : ZT n) :=
  coefficients p F m ⋏ relations F m X Y U Z C D ⋏
  digits p F m Y S v a ⋏ digits p F m U S w b ⋏ zle (a+b) e

theorem identity (F m X Y U Z C D : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] relations F m X Y U Z C D) :
    Γ ⊢[PRAAx] rationalEq (norm (rows F m) X m) (multiply (amount F m Y) (amount F m U)) := by
  ipra_cases h as [direct,via] with [hm]
  · exact read _ _ _ _ _ hm direct
  · ipra_rcases via as ⟨hx,hy,hc⟩
    have x := read _ _ _ _ _ hm hx
    have y := read _ _ _ _ _ hm hy
    have c := read _ _ _ _ _ hm hc
    have prod := commute _ _ _ _ _ y c
    exact (embed_eq_iff _ _).iffMp ((embed_equal _ _ x).eqTrans (embed_equal _ _ prod))

theorem factor (p F m Y S v : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonzero (amount F m Y))
    (f : Γ ⊢[PRAAx] coefficients p F m) (h : Γ ⊢[PRAAx] digits p F m Y S v a) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (amount F m Y))) (ZT.ofNat m*a) :=
  TerminalLocalIndex.bound p F _ m S v a hp hm (shaped _ _) hn (.andI f h)

theorem bound (p F m X Y U Z C D S v w : PTm n) (a b e : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hn : Γ ⊢[PRAAx] nonzero (norm (rows F m) X m))
    (t : Γ ⊢[PRAAx] test p F m X Y U Z C D S v w a b e) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (norm (rows F m) X m))) (ZT.ofNat m*e) := by
  unfold test at t
  ipra_rcases t as ⟨f,rel,ty,tu,budget⟩
  have split := TerminalIndexedFactors.values _ _ _ _ hp hn (identity _ _ _ _ _ _ _ _ hm rel)
  have left := factor _ _ _ _ _ _ _ hp hm split.andE₁ f ty
  have right := factor _ _ _ _ _ _ _ hp hm split.andE₂.andE₁ f tu
  have result : Γ ⊢[PRAAx] zle (-(ZT.ofNat S*(value p (amount F m Y)+value p (amount F m U))))
      (ZT.ofNat m*e) := by
    ipra_zle zsl left + zsl right + 𝔞 m*zsl budget
  exact zle_congr (by rw [ZT.toZ_neg,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_mul,ZT.toZ_eq split.andE₂.andE₂])
    rfl result

#print axioms identity
#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedPrice
