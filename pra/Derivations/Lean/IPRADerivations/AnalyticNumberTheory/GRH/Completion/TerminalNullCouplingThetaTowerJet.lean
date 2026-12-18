import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectedJet

/-! # The original jet test from projection data over the tower packet

`original_jet_of_projected` derives `originalJet` from `projectedJet`, the
projection data in the monic presentation of degree `D` whose generator is the
parameter. That presentation has a residue field of degree one.

`towerProjectedJet` is the same data over the tower packet
`(ℤ/q)[Y]/(f(Y)^D − pU)`, `q = p^(2d)`, with parameter `X = f(Y)`: the
integrality of the coefficients, and for `1 ≤ d` a packet with
`towerProjection` and the read of the extended source equal to the target at
every word and coordinate. `original_jet_of_tower` derives `originalJet` from
it: the existential clause is witnessed by the tower packet, its parameter and
the word residual, through `tower_network_lift`.
`comparison_of_tower_jet` is the resulting comparison.

The two hypotheses that carry the curve, `towerProjection` and the read of the
source, are assumed; no network is constructed. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra
open TerminalJetExponential (scales)
open MinorSubst (degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open TerminalModelNumerals (Generated)

variable {M : PRAModel} {x : M.V}

/-- Sufficient data over the tower packet, with `X = f(Y)`. The source coefficient is computed
from the exponent jet `P` directly. -/
def towerProjectedJet (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1)) (b D I d : PTm 1) (G : PTm 2) :
    Prop :=
  let q := pw a.p (d+d)
  let L := volume a.Q b a.m
  let word := fun j => degreeWord d L j d ∈ Ω
  (∀ j : PTm 1, word j → integral a.p (multiply (natCode q) (inst2 G j (var 0))) ∈ Ω) ∧
  (le one d ∈ Ω → ∃ F G₀ N₀ f E c S T U V W Λ P : PTm 1,
    let R := towerRelation a d F N₀ f D U
    let X := towerParameter a d F N₀ f D c S U
    towerProjection a b F G₀ N₀ f D I E c S T U V d Λ P ∈ Ω ∧
    ∀ j l : PTm 1, word j → lt l F ∈ Ω →
      (normalizedRead a.p D d L F R S X V
          (extendedSource a.p d L F R S X (wordTable d L q F W) P) j l ≐
        entry (target a.p d F R S (inst2 G j (var 0))) l) ∈ Ω)

theorem original_jet_of_tower (a : FamilyNetwork 1) (b D I d : PTm 1)
    (G : PTm 2) (hp : prime a.p ∈ theory M x) (perm : a.permutation ∈ theory M x)
    (jet : towerProjectedJet a (theory M x) b D I d G) :
    originalJet a (theory M x) b D I d G := by
  refine ⟨jet.1, fun hd => ?_⟩
  obtain ⟨F,G₀,N₀,f,E,c,S,T,U,V,W,Λ,P,proj,read⟩ := jet.2 hd
  let R := towerRelation a d F N₀ f D U
  let X := towerParameter a d F N₀ f D c S U
  let Ew := towerResidual a b F G₀ N₀ f D I E c S zero U V d Λ P
  have ctx := prepend hp (prepend perm (prepend hd (prepend proj
    (by simp [Uses] : Uses (theory M x) []))))
  have lift := tower_network_lift a b F G₀ N₀ f D I E c S T U V zero d W Λ P
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3)
  dsimp only at lift
  have pos := lift.andE₁
  have hR := lift.andE₂.andE₁
  have root := lift.andE₂.andE₂.andE₁
  have inv := lift.andE₂.andE₂.andE₂.andE₁
  have low := lift.andE₂.andE₂.andE₂.andE₂.andE₁
  have eq := lift.andE₂.andE₂.andE₂.andE₂.andE₂
  refine ⟨F,R,S,X,U,V,W,Λ,Ew,close (maximal M x) ctx pos,close (maximal M x) ctx hR,
    close (maximal M x) ctx root,close (maximal M x) ctx inv,close (maximal M x) ctx low,?_⟩
  intro j l w hl
  have pair := close (maximal M x) ctx (normalized_read_congr a.p D d (volume a.Q b a.m)
    F R S X V _ _ j l eq)
  have both := prepend pair (prepend (read j l w hl) (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) both ((item both 0).eqTrans (item both 1))

theorem comparison_of_tower_jet (a : FamilyNetwork 1) (gen : Generated M x)
    (b D I C d : PTm 1) (G : PTm 2) (hp : prime a.p ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (jet : towerProjectedJet a (theory M x) b D I d G) :
    comparison a (theory M x) b D d G :=
  comparison_of_original_jet a gen b D I C d G hp perm hs
    (original_jet_of_tower a b D I d G hp perm jet)

#print axioms original_jet_of_tower
#print axioms comparison_of_tower_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
