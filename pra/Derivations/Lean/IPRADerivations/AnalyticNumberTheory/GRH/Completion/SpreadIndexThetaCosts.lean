import IPRADerivations.Analysis.Polynomials.Products.RationalWeightComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexCanonicalCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaFixed

/-! # Local tests on the stored theta data

Each side has a weight for the filling, three for the selected packets
and two for the auxiliary packets. The auxiliary weights determine
the scalar split. With graph estimates for both selected blocks,
only the first right packet needs a separate address bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDivision (reciprocal divide)
open RationalGaussianEmbedding (scalarOne)
open RationalGraphColumns (S changeTable)
open RationalIntegralColumns (weaken_tail weightedTail)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (integralRect)
open RationalPrimeValuation (nonzero)
open RationalWeightedLocal (weighted coefficients weightLe split_reciprocal)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalLatticeSample (fixed polynomial primaryBand auxiliaryBand selected_fixed
  prefix_fixed auxiliary_fixed fixed_gamma fixed_volume)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

structure ThetaWeights (n : ℕ) where
  filling : PTm n
  response : PTm n
  support : PTm n
  group : PTm n
  extraResponse : PTm n
  extraGroup : PTm n

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ThetaWeights

variable (v : ThetaWeights n)

def selected := multiply v.filling (multiply (multiply v.response v.support) v.group)
def extra := multiply v.filling (multiply (multiply v.extraResponse scalarOne) v.extraGroup)

def extraBounds (a : Data 1) (cut r P : PTm 1) (p x : PTm n) :=
  let m := scalarAt a.degree x
  let h := scalarAt a.rows x
  let N := scalarAt a.coordinates x
  let G := scalarAt a.group x
  integralRect p (scaleMat v.filling (scalarAt a.filling x) h N) h N ⋏
  auxiliaryBand p v.extraResponse v.extraGroup (scalarAt cut x) m (scalarAt P x)
    (scalarAt a.classes x) N (scalarAt a.columns x) G (scalarAt r x)

def prefixBounds (a : Data 1) (cut P : PTm 1) (p x l : PTm n) :=
  primaryBand p v.response v.support v.group (scalarAt cut x) (scalarAt a.degree x) (scalarAt P x)
    (scalarAt a.classes x) (scalarAt a.coordinates x) (scalarAt a.group x) (scalarAt a.support x) l

end ThetaWeights

structure ThetaCosts (n : ℕ) where
  left : ThetaWeights n
  right : ThetaWeights n
  volume : PTm n

namespace ThetaCosts

variable (u : ThetaCosts n) (a : Data 1) (cut r : PTm 1)

def gamma := divide (reciprocal u.left.extra) u.right.extra

def common (p x : PTm n) :=
  let L := scalarAt cut x
  let m := scalarAt a.degree x
  u.left.extraBounds a cut r a.conjugate p x ⋏ u.right.extraBounds a cut r a.original p x ⋏
  nonzero u.left.extra ⋏ nonzero u.right.extra ⋏
  coefficients p u.gamma (polynomial L (scalarAt a.gamma x)) m ⋏
  nonzero u.volume ⋏ weighted p u.volume scalarOne ⋏
  coefficients p u.volume (polynomial L (scalarAt a.volume x)) m

def direct (p q x : PTm n) :=
  u.left.prefixBounds a cut a.conjugate p x (scalarAt r x) ⋏
  u.right.prefixBounds a cut a.original p x (scalarAt r x) ⋏
  weightLe p u.left.selected q ⋏ weightLe p u.right.selected (divide q u.volume)

def tests (p q x : PTm n) := u.common a cut r p x ⋏ u.direct a cut r p q x

def measured (p q W L x : PTm n) :=
  let b := atInput (fixed a cut r) x
  let k := scalarAt r x
  let moved := fun A => weightedTail p q
    (changeTable A (S W L k) b.rowCount k k b.entryDegree) b.rowCount zero k b.entryDegree
  u.right.prefixBounds a cut a.original p x one ⋏
  weightLe p u.right.selected (divide q u.volume) ⋏ moved b.left ⋏ moved b.right

theorem clears_either (p q W L x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p
      (scalarAt (fixed a cut r).modulus x) (scalarAt a.degree x))
    (hh : Γ ⊢[PRAAx] le one (scalarAt a.rows x))
    (hk : Γ ⊢[PRAAx] le one (scalarAt r x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (base : Γ ⊢[PRAAx] u.common a cut r p x)
    (src : Γ ⊢[PRAAx] u.direct a cut r p q x ⋎ u.measured a cut r p q W L x) :
    Γ ⊢[PRAAx] (fixedCanonical a cut r p x u.left.extra zero zero).clears
      (atInput (fixed a cut r) x) p q W L (scalarAt r x) := by
  dsimp only [common] at base
  ipra_rcases base as ⟨left,right,hc,hb,hg,hn,unit,vol⟩
  have tl := auxiliary_fixed a cut r a.conjugate x hp hm hh left.andE₁ left.andE₂
  have tr := auxiliary_fixed a cut r a.original x hp hm hh right.andE₁ right.andE₂
  have gamma := fixed_gamma a cut r x hg
  have volume := fixed_volume a cut r x vol
  have split := split_reciprocal u.left.extra hb
  have fit := Frames.fits a p x hm
  have width := Frames.fixed_width (Γ := Γ) a cut r p x
  ipra_cases src as [raw,graph] with [hp,hm,hh,hr,hf,hk,fit,width,hc,split,tl,tr,
    gamma,hn,unit,volume,left,right]
  · unfold direct at raw
    ipra_rcases raw as ⟨l,t,ql,qr⟩
    have sl := selected_fixed a cut r a.conjugate x hp hm hh left.andE₁ hr l
    have sr := selected_fixed a cut r a.original x hp hm hh right.andE₁ hr t
    exact canonical_direct (atInput (fixed a cut r) x) _ W L hp hm hf fit width hk hr hc split
      tl tr gamma hn unit volume (weaken_tail hp ql sl) (weaken_tail hp qr sr)
  · dsimp only [measured] at graph
    ipra_rcases graph as ⟨first,ratio,sl,sr⟩
    have col := prefix_fixed a cut r a.original x hp hm hh right.andE₁ hk hr first
    exact canonical_first (atInput (fixed a cut r) x) _ hp hm hf fit width hk hr hc split
      tl tr gamma hn unit volume sl sr (weaken_tail hp ratio col)

theorem clears (p q W L x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p
      (scalarAt (fixed a cut r).modulus x) (scalarAt a.degree x))
    (hh : Γ ⊢[PRAAx] le one (scalarAt a.rows x))
    (hk : Γ ⊢[PRAAx] le one (scalarAt r x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (src : Γ ⊢[PRAAx] u.tests a cut r p q x) :
    Γ ⊢[PRAAx] (fixedCanonical a cut r p x u.left.extra zero zero).clears
      (atInput (fixed a cut r) x) p q W L (scalarAt r x) :=
  u.clears_either a cut r p q W L x hp hm hf hh hk hr src.andE₁ (.orI₁ src.andE₂)

#print axioms clears_either
#print axioms clears

end ThetaCosts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
