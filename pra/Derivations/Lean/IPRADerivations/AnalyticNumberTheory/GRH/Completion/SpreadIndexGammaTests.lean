import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstantWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexGammaScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPoolPrices

/-! # Computing the auxiliary ratio before the local determinant tests

The numerator is the constant polynomial with the global auxiliary
multiplier. Its denominator is the constant one. Nonvanishing and the
local coefficient test follow from the degree, the modulus coefficients
and the range of the original auxiliary addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.BasisExponents

open_ipra
open LeanProofs.IPRA.Analysis
open PhiLower (prime_two)
open Primes (prime)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalMonicConstant (constant subst_constant shape live fits_quotient)
open RationalPrimeValuation (nonzero value)
open RationalPrimeValuationOrder (value_one)
open RationalWeightedLocal (fits)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCrossScalar (shaped)
open TerminalLatticeCyclic (normalized)
open TerminalLatticeSample (liveRatio)
open TerminalTraceGram (Data)
open ThetaCosts (factor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p x : PTm n}
variable (a : Data 1) (L r X Y C : PTm 1)

def gammaTop := constant (gammaScale a L r) a.degree
def unitBottom := constant scalarOne a.degree

theorem scalar_live {m b : PTm n} (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] nonzero b) :
    Γ ⊢[PRAAx] liveRatio (constant b m) (constant scalarOne m) m :=
  .andI (shape _ _) (.andI (shape _ _) (.andI (live hm hb) (live hm (value_one two prime_two).andE₁)))

theorem gamma_live {Δ : List (Fm PTm 1)} (hm : Δ ⊢[PRAAx] le one a.degree) :
    Δ ⊢[PRAAx] liveRatio (gammaTop a L r) (unitBottom a) a.degree :=
  scalar_live hm (gamma_nonzero a L r)

theorem constant_fits {z : ZT n} (b : PTm 1) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p
      (scalarAt (normalized a.generator a.degree) x) (scalarAt a.degree x))
    (price : Γ ⊢[PRAAx] zle (-value p (scalarAt b x)) z) :
    Γ ⊢[PRAAx] fits p (factor a (constant b a.degree) (unitBottom a) x)
      (scalarAt a.degree x) z := by
  simpa only [factor,unitBottom,scalarAt,subst_constant,subst_scalarOne] using
    fits_quotient hp hm (shaped _ _) (RationalMonicBasisTest.field _ _ _ hf) price

theorem gamma_fits (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p
      (scalarAt (normalized a.generator a.degree) x) (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] (gammaRange a L r).subst (fun _ => x)) :
    let A := gammaTop a L r
    let B := unitBottom a
    Γ ⊢[PRAAx] fits p (factor a A B x) (scalarAt a.degree x)
      ((computed a L A B X Y r C p x).gammaExponent a p x) :=
  constant_fits a _ hp hm hf (gamma_bound a L r _ _ X Y C x hp hr)

def gammaRemaining (p x : PTm n) (z j : ZT n) (d : PTm n) :=
  let u := computed a L (gammaTop a L r) (unitBottom a) X Y r C p x
  let f := value p (filling a p x)
  let right := u.right.projected f (j + ZT.ofNat d)
  zle (u.left.projected f j) z ⋏ zle right z ⋏
    fits p (factor a X Y x) (scalarAt a.degree x) (z - right)

theorem pool_of_gamma {z j : ZT n} {d : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p
      (scalarAt (normalized a.generator a.degree) x) (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] (gammaRange a L r).subst (fun _ => x))
    (src : Γ ⊢[PRAAx] gammaRemaining a L r X Y C p x z j d) :
    Γ ⊢[PRAAx] poolTests a L (gammaTop a L r) (unitBottom a) X Y r C p x z j d :=
  .andI src.andE₁ (.andI src.andE₂.andE₁ (.andI (gamma_fits a L r X Y C hp hm hf hr) src.andE₂.andE₂))

#print axioms scalar_live
#print axioms gamma_live
#print axioms constant_fits
#print axioms gamma_fits
#print axioms pool_of_gamma

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.BasisExponents
