import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalCells
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedHeight

/-! Nonsplit finite tests for the corrected height. In a realization
of the twisted comparison, the common operator A represents the
Gram determinant times Hγ^u times HZ, with u the auxiliary count.
The global multipliers Hγ,HZ pay at infinity and their products
with the local inverse denominators and volume ratios pay at
finite places. The two payments for each family may trade off. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4900

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open PolynomialBisection (zle_refl)
open Products (fact)
open RationalGaussianEmbedding (embed)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalCorrectedHeight (Data Price)
open TerminalCorrectedPrice (demandAt cost)
open TerminalEmbeddingCost (amount blend lift paid)
open TerminalEmbeddingSource (fees)
open TerminalGainPrice (target)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceCredit (factor count lossBound)
open TerminalSourceGain (copiesAt scale)
open TerminalSourceMeshPrice (value check)

variable {Γ : List (Fm PTm 1)}

structure Budget where
  covolume : ZT 1
  short : ZT 1
  gammaArch : ZT 1
  volumeArch : ZT 1
  index : ZT 1
  gammaFinite : ZT 1
  volumeFinite : ZT 1
  gamma : ZT 1
  volume : ZT 1

namespace Budget

variable (b : Budget)

def arch (u : PTm 1) := b.covolume+ZT.ofNat u*(b.short+b.gammaArch)+b.volumeArch
def finite (u : PTm 1) := amount u b.index b.gammaFinite b.volumeFinite
def total (u : PTm 1) := b.covolume+ZT.ofNat two*b.index+ZT.ofNat u*(b.short+b.gamma)+b.volume

def fits :=
  zle (b.gammaArch+b.gammaFinite) b.gamma ⋏ zle (b.volumeArch+b.volumeFinite) b.volume

theorem split (u : PTm 1) (h : Γ ⊢[PRAAx] b.fits) :
    Γ ⊢[PRAAx] zle (b.arch u+b.finite u) (b.total u) := by
  unfold arch finite amount total
  ipra_zle 𝔞 u*zsl h.andE₁ + zsl h.andE₂

theorem balance (s : SourceData) (u r D J M L : PTm 1) (t g : ZT 1)
    (fits : Γ ⊢[PRAAx] b.fits)
    (h : Γ ⊢[PRAAx] check s r D one J M L (b.total u) t g) :
    Γ ⊢[PRAAx] check s r D one J M L (b.arch u+b.finite u) t g := by
  have a := b.split u fits
  dsimp only [check,target] at h ⊢
  ipra_zle zsl h + 𝔞 (J*factor s*scale s*fact L)*zsl a

end Budget

structure Chart where
  A : PTm 1
  degree : PTm 1
  power : PTm 1
  auxiliary : PTm 1
  basis : PTm 2
  action : PTm 2
  index : ZB
  gamma : ZB
  volume : ZB

namespace Chart

variable (z : Chart) (s : SourceData) (b : Budget) (D : PTm 1)

def q := determinant z.A z.degree
def charges := blend z.index z.gamma z.volume (lift z.auxiliary)
def combined := fees z.charges one z.degree
def clearing := z.degree*z.power
def extent := count s+TerminalNewtonSource.extra z.q

def height : Data := {
  weights := s
  correction := z.combined
  rational := z.q
  degree := z.degree
  scale := z.clearing
  denominator := D
  exponent := b.arch z.auxiliary
  debit := b.finite z.auxiliary
  extra := TerminalNewtonSource.extra z.q }

def places (r : PTm 1) :=
  TerminalLocalCells.checks (copiesAt s r) z.charges z.A z.degree z.power
    z.basis z.action (z.extent s) (var 0)

theorem sizes (r : PTm 1) (hn : Γ ⊢[PRAAx] nonzero z.q)
    (arch : Γ ⊢[PRAAx] bounded (embed z.q) (z.height s b D).upper (z.height s b D).lower)
    (localTests : Γ ⊢[PRAAx] z.places s r) :
    Γ ⊢[PRAAx] (z.height s b D).sizes r := by
  have h := TerminalLocalCells.checked _ _ _ _ _ _ _ _ _ localTests
  exact .andI hn (.andI arch (TerminalLocalFees.tests (copiesAt s r) z.charges z.A z.degree z.power
    z.basis z.action (count s) (z.height s b D).cutoff hn h))

def feesAt (R : ZB) (M L : PTm 1) (v : ZT 1) :=
  cost (fees R one z.degree) (z.extent s) z.clearing D M L v

theorem payments (r : PTm 1) (t : ZT 1) (p : Price)
    (hM : Γ ⊢[PRAAx] le one p.mesh)
    (hL : Γ ⊢[PRAAx] le (p.mesh*z.extent s) p.horizon)
    (funded : Γ ⊢[PRAAx] le (demandAt s z.combined r z.clearing D (z.extent s)) p.mesh)
    (hJ : Γ ⊢[PRAAx] le one p.divisor)
    (loss : Γ ⊢[PRAAx] le (factor s*ap2 (sumF (s.lossCost p.mesh (fact p.horizon))) (count s) (var 0))
      (lossBound s (fact p.horizon)))
    (gain : Γ ⊢[PRAAx] zle p.gain (ZT.ofNat p.divisor*ZT.ofNat (value s p.mesh p.horizon)))
    (fit : Γ ⊢[PRAAx] b.fits)
    (ask : Γ ⊢[PRAAx] check s r D one p.divisor p.mesh p.horizon (b.total z.auxiliary) t p.gain)
    (index : Γ ⊢[PRAAx] z.feesAt s D z.index p.mesh p.horizon b.index)
    (gamma : Γ ⊢[PRAAx] z.feesAt s D z.gamma p.mesh p.horizon b.gammaFinite)
    (volume : Γ ⊢[PRAAx] z.feesAt s D z.volume p.mesh p.horizon b.volumeFinite) :
    Γ ⊢[PRAAx] (z.height s b D).payments r t p := by
  have wherePaid := paid z.index z.gamma z.volume z.auxiliary z.degree one
    (z.extent s) z.clearing D p.mesh p.horizon b.index b.gammaFinite b.volumeFinite
    (b.finite z.auxiliary) index gamma volume (zle_refl _)
  exact .andI hM (.andI hL (.andI funded (.andI hJ (.andI loss (.andI gain
    (.andI (b.balance _ _ _ _ _ _ _ _ _ fit ask) wherePaid))))))

end Chart

#print axioms Chart.sizes
#print axioms Chart.payments

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalHeight
