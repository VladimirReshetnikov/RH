import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateArchSchedule

/-! Compute the three finite fees by signed ceiling at the mesh and
horizon already chosen. They do not enter the four observation rates
or the mesh demand. Each rounding costs at most one numerator unit. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateExactFees

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.PolynomialBisection (zle_refl)
open LeanProofs.IPRA.Analysis.Products (fact)
open TerminalEmbeddingSource (fees)
open TerminalGainFold (weighted)
open TerminalGainRounding (floor floor_bounds)
open TerminalGainWeight (column)
open TerminalLocalHeight (Chart Budget)
open TerminalOriginalPrimeExponent (SourceData)

variable {Γ : List (Fm PTm 1)}

structure Arch where
  covolume : ZT 1
  short : ZT 1
  gamma : ZT 1
  volume : ZT 1

def ceil (a : ZT 1) (d : PTm 1) := -floor (-a) d

theorem bounds (a : ZT 1) (d : PTm 1) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] zle a (ZT.ofNat d*ceil a d) ⋏
      zle (ZT.ofNat d*ceil a d) (a+ZT.ofNat d) := by
  have h := floor_bounds (-a) d hd
  unfold ceil
  exact .andI (by ipra_zle zsl h.andE₁) (by ipra_zle zsl h.andE₂)

def fee (z : Chart) (s : SourceData) (D M L : PTm 1) (R : ZB) :=
  ceil (ZT.ofNat D*(weighted (fees R one z.degree) (column M L)).sum (z.extent s) (var 0))
    (z.clearing*fact L)

def budget (a : Arch) (z : Chart) (s : SourceData) (D M L : PTm 1) : Budget :=
  let index := fee z s D M L z.index
  let gamma := fee z s D M L z.gamma
  let volume := fee z s D M L z.volume
  ⟨a.covolume,a.short,a.gamma,a.volume,index,gamma,volume,a.gamma+gamma,a.volume+volume⟩

theorem paid (a : Arch) (z : Chart) (s : SourceData) (D M L : PTm 1)
    (hm : Γ ⊢[PRAAx] le one z.degree) (hp : Γ ⊢[PRAAx] le one z.power) :
    let b := budget a z s D M L
    Γ ⊢[PRAAx] b.fits ⋏ z.feesAt s D z.index M L b.index ⋏
      z.feesAt s D z.gamma M L b.gammaFinite ⋏ z.feesAt s D z.volume M L b.volumeFinite := by
  intro b
  have h : Γ ⊢[PRAAx] le one (z.clearing*fact L) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hm hp) (factorial_positive L)
  have each (R : ZB) : Γ ⊢[PRAAx] z.feesAt s D R M L (fee z s D M L R) :=
    (bounds (ZT.ofNat D*(weighted (fees R one z.degree) (column M L)).sum (z.extent s) (var 0))
      _ h).andE₁
  exact .andI (.andI (zle_refl _) (zle_refl _))
    (.andI (each z.index) (.andI (each z.gamma) (each z.volume)))

#print axioms bounds
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateExactFees
