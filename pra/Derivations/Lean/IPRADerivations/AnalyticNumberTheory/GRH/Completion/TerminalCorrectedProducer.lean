import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalConjugation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossCeiling

/-! Produce the height data from two polynomial tables, two global
multipliers and the local bases. The same computed rational matrix is
used for all primes, the Archimedean samples and the support cutoff.
There is no input norm, multiplication matrix or local action table. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4900

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedProducer

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (embed)
open RationalMonicScalarNorm (norm)
open TerminalCompletionCeilingHeight (ceilingClock ceiling_clock_paid)
open TerminalCompletionCeilingLogarithm (paid_ceiling_logarithm_order)
open TerminalCrossCeiling (numerator denominator)
open TerminalLocalConjugation (program tests checked)
open TerminalLocalHeight (Budget Chart)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (copiesAt)

structure Input where
  field : TerminalCorrectedGram.Data 1
  power : PTm 1
  basis : PTm 2
  index : ZB
  gamma : ZB
  volume : ZB

namespace Input

variable {Γ : List (Fm PTm 1)} (a : Input) (r : PTm 1) (s : SourceData) (b : Budget) (D : PTm 1)

def chart : Chart :=
  let X := a.field.A r
  let m := a.field.degree
  ⟨X,m,a.power,a.field.auxiliary r,a.basis,program X m a.power a.basis,a.index,a.gamma,a.volume⟩

def data := (a.chart r).height s b D

def finite :=
  let z := a.chart r
  tests (copiesAt s r) z.charges z.A z.degree z.power z.basis (z.extent s) (var 0)

def cap := b.arch (a.field.auxiliary r)
def top := numerator D (ceilingClock D (a.cap r b)) (a.cap r b)
def bottom := denominator D (ceilingClock D (a.cap r b)) (a.cap r b)

theorem positive (hD : Γ ⊢[PRAAx] le one D) : Γ ⊢[PRAAx] le one (a.bottom r b D) :=
  (paid_ceiling_logarithm_order D one (ceilingClock D (a.cap r b)) (a.cap r b)
    hD (ceiling_clock_paid _ _)).andE₁.andE₂

theorem guards (hm : Γ ⊢[PRAAx] le one a.field.degree)
    (hp : Γ ⊢[PRAAx] le one a.power) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] (a.data r s b D).guards :=
  .andI hm (.andI (Common.one_le_mul _ _ hm hp) hD)

theorem sizes (H : PTm 1) (unit : Γ ⊢[PRAAx] a.field.unitTest (a.field.H r) H)
    (arch : Γ ⊢[PRAAx] bounded (embed (a.field.q r))
      (pw (a.top r b D) a.field.degree) (pw (a.bottom r b D) a.field.degree))
    (places : Γ ⊢[PRAAx] a.finite r s) :
    Γ ⊢[PRAAx] (a.data r s b D).sizes r :=
  (a.chart r).sizes s b D r (a.field.unit _ _ unit) arch
    (checked (copiesAt s r) (a.chart r).charges (a.field.A r) a.field.degree a.power a.basis
      ((a.chart r).extent s) (var 0) places)

theorem sampled (H W K : PTm 1) (hm : Γ ⊢[PRAAx] le one a.field.degree)
    (hD : Γ ⊢[PRAAx] le one D) (unit : Γ ⊢[PRAAx] a.field.unitTest (a.field.H r) H)
    (sep : Γ ⊢[PRAAx] a.field.separable W)
    (roots : Γ ⊢[PRAAx] a.field.samples (a.field.H r) W (a.top r b D) (a.bottom r b D) K)
    (places : Γ ⊢[PRAAx] a.finite r s) :
    Γ ⊢[PRAAx] (a.data r s b D).sizes r :=
  a.sizes r s b D H unit (a.field.direct r W _ _ K hm (a.positive r b D hD) sep roots) places

theorem separate (H A B C E L M : PTm 1) (hm : Γ ⊢[PRAAx] le one a.field.degree)
    (hD : Γ ⊢[PRAAx] le one D) (unit : Γ ⊢[PRAAx] a.field.unitTest (a.field.H r) H)
    (hb : Γ ⊢[PRAAx] le one B) (he : Γ ⊢[PRAAx] le one E) (hp : Γ ⊢[PRAAx] le one M)
    (gram : Γ ⊢[PRAAx] bounded (embed (norm a.field.F a.field.D a.field.degree))
      (pw A a.field.degree) (pw B a.field.degree))
    (gamma : Γ ⊢[PRAAx] bounded (embed (norm a.field.F a.field.G a.field.degree))
      (pw C a.field.degree) (pw E a.field.degree))
    (volume : Γ ⊢[PRAAx] bounded (embed (norm a.field.F a.field.Z a.field.degree))
      (pw L a.field.degree) (pw M a.field.degree))
    (price : Γ ⊢[PRAAx] le (A*pw C (a.field.auxiliary r)*L*a.bottom r b D)
      (a.top r b D*(B*pw E (a.field.auxiliary r)*M)))
    (places : Γ ⊢[PRAAx] a.finite r s) :
    Γ ⊢[PRAAx] (a.data r s b D).sizes r :=
  a.sizes r s b D H unit
    (a.field.separate r _ _ A B C E L M hm (a.positive r b D hD) hb he hp gram gamma volume price) places

#print axioms guards
#print axioms sampled
#print axioms separate

end Input
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedProducer
