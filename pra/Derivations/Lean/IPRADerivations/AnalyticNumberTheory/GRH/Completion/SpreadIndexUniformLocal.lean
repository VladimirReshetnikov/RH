import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformCosts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformReadback

/-! # Local clearing with two uniform column multipliers

Append the two scalar ratios and one common support basis. Read the
auxiliary multiplier from the initial coefficients and pay both graph
prices from the signed deficits of the initial packets. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 15400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.BasisExponents

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length stores stores_right subst_length subst_append)
open Primes (prime)
open RationalConstantMatrix (segment subst_segment)
open RationalLocalClearing (Readout)
open RationalMatrixAlgebra (matMul)
open RationalMatrixValuation (integral_optimalScale)
open RationalMonicConstant (constant)
open RationalPolynomialDiagonal (amount)
open RationalPrimeValuation (nonzero value)
open RationalWeightedLocal (coefficients coefficients_iff_exponent)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalIndexSplit (scalar)
open TerminalLatticeCyclic (normalized)
open TerminalLatticeSample (fixed ratioData ratioList polynomial)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p x : PTm n} {j z : ZT n}
variable (a : Data 1) (L r C X Y : PTm 1)

def uniformCut :=
  ratioList a L (gammaTop a L r) (unitBottom a) (constant (amount X Y r) a.degree) (unitBottom a)

def uniformTrace := (ratioData a L).withBasis r (length (uniformCut a L r X Y))

def uniformChange (p x : PTm n) (z : ZT n) :=
  let T := a.basisCut (uniformCut a L r X Y) r C
  let A := uniformTrace a L r X Y
  let u := (packets a T r p x).costs a p x (scalarAt C x) z
  let D := atInput (fixed A T r) x
  uniformData D (scalarAt X x) (scalarAt Y x) (scalarAt r x) (inst2 (Changes.degree A) p x) u.left.extra

theorem uniform_gamma (z : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p
      (scalarAt (normalized a.generator a.degree) x) (scalarAt a.degree x))
    (hg : Γ ⊢[PRAAx] (gammaRange a L r).subst (fun _ => x)) :
    let T := a.basisCut (uniformCut a L r X Y) r C
    let u := (packets a T r p x).costs a p x (scalarAt C x) z
    Γ ⊢[PRAAx] coefficients p u.gamma
      (polynomial (scalarAt T x) (scalarAt (ratioData a L).gamma x)) (scalarAt a.degree x) := by
  intro T u
  let V := constant (amount X Y r) a.degree
  have h := (ThetaCosts.factor_addresses (Γ := Γ) a L (gammaTop a L r) (unitBottom a)
    V (unitBottom a) (segment C a.support r (pred a.degree)) x).andE₁
  unfold T Data.basisCut uniformCut
  ipra_rw [h] using [RationalWeightedLocal.subst_coefficients]
  exact (coefficients_iff_exponent _ _ hp
    ((packets a T r p x).gamma_value a x (scalarAt C x) z hp)).iffMpr
      (gamma_fits a L r V (unitBottom a) C hp hm hf hg)

theorem uniform_at {t : Readout n} {U : PTm 2} {R H N y : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p
      (scalarAt (normalized a.generator a.degree) x) (scalarAt a.degree x))
    (hh : Γ ⊢[PRAAx] le one (scalarAt a.rows x)) (hk : Γ ⊢[PRAAx] le one (scalarAt r x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (target : Γ ⊢[PRAAx] t.checks U p R H (scalarAt a.support x) N y)
    (hg : Γ ⊢[PRAAx] (gammaRange a L r).subst (fun _ => x))
    (ranges : Γ ⊢[PRAAx] (primaryRanges a L).subst (fun _ => x))
    (price : Γ ⊢[PRAAx] zle (value p (inverse a t p x)) j)
    (left : Γ ⊢[PRAAx] nonzero (scalarAt X x) ⋏
      zle (leftCost a L r p x j - z) (value p (scalarAt X x)))
    (right : Γ ⊢[PRAAx] nonzero (scalarAt Y x) ⋏
      zle (rightCost a L r p x j zero - z) (value p (scalarAt Y x))) :
    let T := a.basisCut (uniformCut a L r X Y) r C
    let A := uniformTrace a L r X Y
    let W := matMul R (scalarAt C x) H (scalarAt a.support x) (scalarAt r x)
    Γ ⊢[PRAAx] (uniformChange a L r C X Y p x z).clears
      (atInput (fixed A T r) x) p (scalar p z) W H (scalarAt r x) := by
  intro T A W
  let V := constant (amount X Y r) a.degree
  let B := unitBottom a
  let o := length (uniformCut a L r X Y)
  let f := first a p x (scalarAt C x)
  let u := (packets a T r p x).costs a p x (scalarAt C x) z
  have stored : Γ ⊢[PRAAx] stores (scalarAt T x) (scalarAt o x)
      (segment (scalarAt C x) (scalarAt a.support x) (scalarAt r x) (pred (scalarAt a.degree x))) := by
    simp only [T,o,Data.basisCut,scalarAt,subst_append,subst_segment,subst_length,PTm.subst_pred]
    exact stores_right _ _
  have h := packet_bounds a T r x hp
  have l := extra_of_auxiliary a T r _ a.conjugate f hp h.andE₂.andE₁
  have e := extra_of_auxiliary a T r _ a.original f hp h.andE₂.andE₂
  have g := uniform_gamma a L r C X Y z hp hm hf hg
  have v := uniform_readback a L (gammaTop a L r) B X Y r (segment C a.support r (pred a.degree)) o x hm
  have cost := uniform_costs a L (gammaTop a L r) B V B r C t hp ranges price left right
  exact u.uniform_basis (ratioData a L) T r o (b := inverse a t p x) (q := scalar p z) hp hm hf
    hh hk hr target (integral_optimalScale _ _ _ hp) stored h.andE₁.andE₁ h.andE₁.andE₂ l e
    g v left.andE₁ right.andE₁ cost.andE₁ cost.andE₂

#print axioms uniform_gamma
#print axioms uniform_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.BasisExponents
