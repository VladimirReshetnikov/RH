import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBasisTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryCyclotomicActions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingClassCover
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingLookup

/-! # From an ordinary point to its cyclotomic coefficient table

The five-factor basis change depends only on the cutoff. The clearing
depends on the point but is fixed before choosing any local prime. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 67000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicFrame (target pointReader basis_target targetTileArgs)
open CyclotomicPowerColumn (baseTransport subst_baseTransport)
open FinalLevelPlaceCount (fullCount)
open OrdinaryTraceExtension (cyclicData cyclic_transport cyclic_split)
open OrdinaryTraceOrder (binaryIndex ternaryIndex level_conductor)
open OrdinaryTwistParameter (coefficient)
open PrimeNumerals (p2)
open PrimeRemainderAdmissibleConductor (conductor)
open Primes (prime)
open RationalKrylovMatrix (krylov)
open RationalQuadratic (actionGrid basisBlock pointBasisInput basisScale basis_scale_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def levelBasis (X : PTm n) :=
  let G := (cyclicData (binaryIndex X) (ternaryIndex X)).generator
  krylov G.T G.X (fullCount (num 18480) X)

theorem level_transport (X : PTm n) :
    let G := (cyclicData (binaryIndex X) (ternaryIndex X)).generator
    let P := conductor (num 18480) X
    Γ ⊢[PRAAx] le one P ⋏ baseTransport P G.T G.X := by
  have tr := cyclic_transport (Γ := Γ) (binaryIndex X) (ternaryIndex X)
  ipra_rw [level_conductor X] at tr using [subst_baseTransport]
  exact .andI (le_congr (.eqRefl one) (level_conductor X)
    (cyclic_split (binaryIndex X) (ternaryIndex X) p2).positive) tr

def readerInput (X U D t : PTm n) :=
  pointBasisInput (levelBasis X) U (fullCount (num 18480) X) D t

def readerScale (F : PTm 2) (X U D t : PTm n) :=
  basisScale F (levelBasis X) U (fullCount (num 18480) X) D t

theorem reader_scale_positive (F : PTm 2) (X U D t : PTm n) :
    Γ ⊢[PRAAx] le one (readerScale F X U D t) :=
  basis_scale_positive _ _ _ _ _ _

theorem moving_target {Δ : List (Fm PTm 1)} {F : PTm 2} {d X U D t x w p i j : PTm 1}
    (V : PTm 1) (res : Δ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (f : Δ ⊢[PRAAx] movingPoint F d X U D t)
    (sel : Δ ⊢[PRAAx] inst1 w x ≐ readerInput X U D t)
    (hp : Δ ⊢[PRAAx] prime p) (hi : Δ ⊢[PRAAx] lt i U) (hj : Δ ⊢[PRAAx] lt j U) :
    let P := conductor (num 18480) X
    let m := fullCount (num 18480) X
    let B := basisBlock F (levelBasis X) U m D t p i j
    Δ ⊢[PRAAx] actionGrid (QBody.tile (target (pointReader F w))) (-ZT.ofNat (coefficient d))
      (ZT.ofNat one) B (targetTileArgs P U V x p i j) m m := by
  have tr := level_transport (Γ := Δ) X
  have act := moving_actions X res
  have alg := (trace_basis_at_level d X res).andE₂.andE₁.andE₁
  exact basis_target V tr.andE₁ alg act.andE₁ act.andE₂.andE₁ tr.andE₂ f sel hp hi hj

#print axioms level_transport
#print axioms reader_scale_positive
#print axioms moving_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
