import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateRadiiProduct

/-! # Test the geometric allowance on the product of the four factors

Keep the signed covolume and the full debit. The natural comparison
uses the actual auxiliary multiplicity and the common scale of the
same chart as the determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalLogarithmRate (Enclosure)
open RationalPrimeValuation (nonzero)
open TerminalLocalHeight (Chart)
open TerminalRateClearing (denominator)
open TerminalRateExactFees (Arch)
open TerminalRateVolumeCancellation (combined)
open FinalLevelPlaceCount (fullCount)

variable {Γ : List (Fm PTm 1)}

namespace Geometry

variable (g : Geometry)

def weight := g.farFactor*g.levelFactor*g.logFactor

def available :=
  ZT.ofNat g.farFactor*g.covolume + ZT.ofNat g.volume +
    ZT.ofNat (g.weight*g.completion) - ZT.ofNat g.debit

def productTest (p : Enclosure 1) (D : PTm 1) := p.budget D g.weight g.available

theorem sufficient {D : PTm 1} {p : Enclosure 1}
    (b : TerminalLocalHeight.Budget) (u : PTm 1)
    (hd : Γ ⊢[PRAAx] le one D) (hw : Γ ⊢[PRAAx] le one g.weight)
    (h : Γ ⊢[PRAAx] p.valid D) (price : combined b u = p.price)
    (test : Γ ⊢[PRAAx] g.productTest p D) :
    Γ ⊢[PRAAx] g.joint b u := by
  have fit := Enclosure.sufficient hd hw h test
  rw [← price] at fit
  dsimp only [joint,TerminalRateVolumeCancellation.joint]
  dsimp only [available,weight] at fit
  ipra_zle zsl fit

end Geometry

theorem geometry_allowance_positive (s : Inputs) (t B D r v : PTm 1) (z : Chart)
    (hf : Γ ⊢[PRAAx] le one (fullCount s.leftModulus cutoffCoordinate)) :
    Γ ⊢[PRAAx] le one (geometryAllowance s t B D r v z).weight :=
  Common.one_le_mul _ _
    (Common.one_le_mul _ _ (factorial_positive _) (Common.one_le_mul _ _ Common.one_le_two hf))
    (factorial_positive _)

theorem geometry_of_product (s : Inputs) (t B D r v : PTm 1) (z : Chart)
    (b : Radii) (a : Arch) (g V : PTm 1)
    (hf : Γ ⊢[PRAAx] le one (fullCount s.leftModulus cutoffCoordinate))
    (hd : Γ ⊢[PRAAx] le one (denominator s cutoffCoordinate t B))
    (hb : Γ ⊢[PRAAx] b.positive) (hg : Γ ⊢[PRAAx] nonzero g) (hv : Γ ⊢[PRAAx] nonzero V) :
    let d := denominator s cutoffCoordinate t B
    let p := b.enclosure g V d z.auxiliary
    (Γ ⊢[PRAAx] (geometryAllowance s t B D r v z).productTest p d) →
    (Γ ⊢[PRAAx] geometryUsing s t B D r v z (initial (b.account g V a d))) := by
  intro d p test
  exact (geometryAllowance s t B D r v z).sufficient _ _ hd (geometry_allowance_positive s t B D r v z hf)
    (b.product_valid g V _ hd hb hg hv) (b.combined_price g V a d _) test

#print axioms Geometry.sufficient
#print axioms geometry_allowance_positive
#print axioms geometry_of_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
