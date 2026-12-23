import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledPowerLattice
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeNormColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexNormPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantTwistGains

/-! # Charge two fixed multipliers in the determinant comparison

The scalar correction on the multiplication matrix is g^u v, with
u the auxiliary rank. Use the full index allowance from the chart.
The lattice and the threshold may vary with the prime. The two
rational multipliers are common to the local and global estimates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalCyclicAction renaming power → matrixPower
open RationalLocalLattice (scaledLattice scaled_product_floor)
open RationalMatrixScaling (scaleMat)
open RationalPrimeValuation (nonzero value)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open SignedPrimeHeight (normColumn normColumn_at)
open TerminalCorrectedGram (Data)
open TerminalDeterminantProduct (combinedRow atThresholds levelThreshold localStacks
  local_stacks_of_combined stackLevelCredit)
open TerminalEmbeddingCost (amount)
open TerminalGainPrice (at_variable)
open TerminalIndexTable (row)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardTail (valid)

variable {Γ : List (Fm PTm 1)} (s : SourceData) (P τ d r : PTm 1) (a : Data 1)
  (G V : ZB) (g v : PTm 1)

def multiplierInput (B : PTm 2) :=
  let h := a.degree*P
  input s P τ d (normColumn G g h) (normColumn V v h) a B

def multiplierTarget (p : PTm 1) (w : ZT 1) :=
  let e := a.degree
  let h := e*P
  let u := a.auxiliary r
  let i := row s P (τ*d) p (var 0)
  ZT.ofNat two*(ZT.ofNat (h*r)*w) -
    amount u (ZT.ofNat (e*i)) (G.val p (var 0)) (V.val p (var 0))

def multiplierGain (U p : PTm 1) (w : ZT 1) :=
  zle (multiplierTarget s P τ d r a G V p w) (value p (scalarPower U P) +
    ZT.ofNat (a.degree*P)*(ZT.ofNat (a.auxiliary r)*value p g + value p v))

/-- The correction acts on the original multiplication matrix.
There is no separately chosen algebraic twist in this test. -/
def multiplierLattice (p : PTm 1) (w : ZT 1) :=
  let e := a.degree
  let h := e*P
  let u := a.auxiliary r
  let X := scaleMat (multiply (scalarPower g u) v) (a.A r) e e
  let t := multiplierTarget s P τ d r a G V p w
  scaledLattice p (matrixPower X e h) e t

theorem multiplier_gain_of_lattice (p : PTm 1) (w : ZT 1)
    (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le one a.degree)
    (hn : Γ ⊢[PRAAx] nonzero (a.q r)) (hg : Γ ⊢[PRAAx] nonzero g) (hv : Γ ⊢[PRAAx] nonzero v)
    (stable : Γ ⊢[PRAAx] multiplierLattice s P τ d r a G V g v p w) :
    Γ ⊢[PRAAx] multiplierGain s P τ d r a G V g v (a.q r) p w :=
  scaled_product_floor p (a.A r) a.degree P g (a.auxiliary r) v
    (multiplierTarget s P τ d r a G V p w) hp he hn hg hv stable

theorem multiplier_floor (U : PTm 1) (B : PTm 2) (p : PTm 1) (w : ZT 1)
    (he : Γ ⊢[PRAAx] le one a.degree)
    (low : Γ ⊢[PRAAx] multiplierGain s P τ d r a G V g v U p w) :
    let b := (multiplierInput s P τ d a G V g v B).chart r
    Γ ⊢[PRAAx] zle (ZT.ofNat two*(ZT.ofNat (b.clearing*r)*w) - b.combined.val p (var 0))
      (value p (scalarPower U P)) := by
  intro b
  let h := a.degree*P
  let u := a.auxiliary r
  dsimp only [multiplierGain,multiplierTarget] at low
  have price := sum_at (Γ := Γ) s P (τ*d) a.degree u
    (normColumn G g h) (normColumn V v h) p (var 0)
  have left := normColumn_at (Γ := Γ) G g h a.degree p (var 0) (by rw [at_variable]; exact he)
  have right := normColumn_at (Γ := Γ) V v h a.degree p (var 0) (by rw [at_variable]; exact he)
  simp only [at_variable] at price left right
  change Γ ⊢[PRAAx] ZT.eq (b.combined.val p (var 0)) _ at price
  change Γ ⊢[PRAAx] zle (ZT.ofNat two*(ZT.ofNat (h*r)*w) - b.combined.val p (var 0))
    (value p (scalarPower U P))
  ipra_zle [h,u,amount] zsl low with ZT.toZ_eq price +
    𝔞 u*ZT.toZ_eq left + ZT.toZ_eq right

private theorem level_credit {Δ : List (Fm PTm 1)} (p h : PTm 1) (X Y : ZT 1)
    (floor : Δ ⊢[PRAAx] zle (ZT.ofNat two*(ZT.ofNat (h*r)*levelThreshold s p) - X) Y) :
    Δ ⊢[PRAAx] zle (-Y) (X+ZT.ofNat (stackLevelCredit s h r p)) := by
  ipra_zle [levelThreshold,stackLevelCredit] zsl floor

variable {M : PRAModel} {x : M.V}

theorem stacks_of_multiplier_gains (U : PTm 1) (B : PTm 2) (N : PTm 1)
    (ok : valid s (var 0) ∈ theory M x) (hl : le one s.lifts ∈ theory M x)
    (he : le one a.degree ∈ theory M x) :
    let b := (multiplierInput s P τ d a G V g v B).chart r
    let Q := scalarPower U P
    let Ω := theory M x
    (∀ p : PTm 1, lt p N ∈ Ω → prime p ∈ Ω →
      atThresholds s Q b.clearing r p b.combined Ω
        (fun w => multiplierGain s P τ d r a G V g v U p w ∈ Ω)) →
    localStacks s Q b.clearing r N (combinedRow s b.clearing r b.combined) Ω := by
  intro b Q Ω tests
  refine local_stacks_of_combined s Q b.clearing r N b.combined ok hl ?_ ?_
  · intro p hi hp on
    ipra_derive [he,low := (tests p hi hp).1 on]
    exact multiplier_floor s P τ d r a G V g v U B p _ he low
  · intro p hi hp off _ bad
    ipra_derive [he,low := (tests p hi hp).2 off bad]
    exact level_credit s r p b.clearing (b.combined.val p (var 0)) (value p Q)
      (multiplier_floor s P τ d r a G V g v U B p (levelThreshold s p) he low)

#print axioms multiplier_gain_of_lattice
#print axioms multiplier_floor
#print axioms stacks_of_multiplier_gains

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm
