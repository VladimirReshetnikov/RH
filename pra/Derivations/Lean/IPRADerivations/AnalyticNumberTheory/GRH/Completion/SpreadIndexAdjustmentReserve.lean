import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PairedReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexAdjustmentCost

/-! # The exact volume divisor after correcting the two primary deficits

The right reserve can be computed on the initial filling. At each
prime it is the largest of zero, the original right reserve and
the excess of the left cost over the right cost. The last difference
is independent of both the filling and the reader. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open NearRowsCofinal (cutoffCoordinate)
open PrimePowerProduct (product)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Primes (prime)
open RationalLocalInversion (subst_scaleMat)
open RationalMatrixValuation (optimalScale_scaled)
open RationalPrimeValuation (nonzero subst_nonzero value pairedScale_nonzero pairedExponent
  pairedScale_shift_exact paired_reserve_of_shift reserve_product)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalStandardTail (valid subst_valid)
open TerminalTraceGram (Data)

namespace TerminalIndexStack.BasisExponents

variable {Γ : List (Fm PTm 2)} (a : Data 1) (L r : PTm 1) (z j : ZT 2) (d : PTm 2) (N : PTm 1)

def excess (a : Data 1) (L r : PTm 1) (d : PTm 2) :=
  let u := packets a L r (var 0 : PTm 2) (var 1)
  (u.left.group + u.left.response) - (u.right.group + u.right.response + ZT.ofNat d)

theorem excess_eq :
    Γ ⊢[PRAAx] ZT.eq (excess a L r d)
      (leftCost a L r (var 0) (var 1) j - rightCost a L r (var 0) (var 1) j d) := by
  unfold excess leftCost rightCost PacketExponents.projected
  apply ZT.derive
  simp only [ZT.toZ_sub,ZT.toZ_add]
  ring

theorem adjusted_reserve {i k : PTm 2}
    (hp : Γ ⊢[PRAAx] prime (var 0))
    (hi : Γ ⊢[PRAAx] lt i (Syn.shift a.rows))
    (hk : Γ ⊢[PRAAx] lt k (Syn.shift a.coordinates))
    (hn : Γ ⊢[PRAAx] nonzero (cell (Syn.shift a.filling) i k))
    (out : Γ ⊢[PRAAx] le (Syn.shift N) (var 0) ⟶ primaryTests a L r (var 0) (var 1) z j d) :
    let base := z - rightCost a L r (var 0) (var 1) j d
    let b := adjusted a L r z j d N
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (pairedExponent base (excess a L r d)))
      (z - rightCost b L r (var 0) (var 1) j d) := by
  intro base b
  let p : PTm 2 := var 0
  let x : PTm 2 := var 1
  let left := leftCost a L r p x j
  let right := rightCost a L r p x j d
  let c := adjustment a L r z j d N
  have hc : Γ ⊢[PRAAx] nonzero (Syn.shift c) := by
    simp only [c,adjustment,Syn.shift,RationalPrimeValuation.subst_pairedScale]
    exact pairedScale_nonzero _ _ _ _
  have val : Γ ⊢[PRAAx] ZT.eq (value p (Syn.shift c))
      (ZT.ofNat (pairedExponent (left-z) (right-z))) := by
    refine pairedScale_shift_exact _ _ N hp (.impI ?_)
    have h := out.wk.impE Prf.hyp0
    exact .andI (by ipra_zle zsl h.andE₁) (by ipra_zle zsl h.andE₂)
  have cost : Γ ⊢[PRAAx] ZT.eq (rightCost b L r p x j d) (right - value p (Syn.shift c)) := by
    have read (v : PTm 1) : SignedGammaWindowSelection.Grid.scalarAt v (var 1 : PTm 2) = Syn.shift v :=
      TerminalWeightedWitness.read v
    have e := optimalScale_scaled hp hc hi hk hn
    simp only [c,Syn.shift] at e
    simp only [b,right,p,x,rightCost,PacketExponents.projected,filling,adjusted,packets,read,
      Syn.shift,subst_scaleMat,c]
    apply ZT.derive
    simp only [ZT.toZ_add,ZT.toZ_sub,ZT.toZ_eq e]
    ring
  exact paired_reserve_of_shift val (excess_eq a L r j d) cost

#print axioms excess_eq
#print axioms adjusted_reserve

end TerminalIndexStack.BasisExponents

namespace SpreadRamifiedIndex.RegularWitness

open TerminalIndexStack.BasisExponents (excess adjusted_reserve adjusted)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

def excessCost :=
  let o := w.orbit
  excess o.profile o.frame.cut (o.selectedRank S t D) (o.blockPrice S t D)

theorem volume_adjusted (N : PTm 1) {i k : PTm 1}
    (ok : Γ ⊢[PRAAx] valid (data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)) (var 0))
    (live : Γ ⊢[PRAAx] w.liveFilling i k) :
    Γ ⊢[PRAAx] (w.adjustedFrame S t D).volumeDivisor S t D N ≐
      product (pairedExponent (w.reserve S t D) (w.excessCost S t D)) (var 0) N := by
  let o := w.orbit
  let J := w.projection.span.reader
  unfold liveFilling at live
  ipra_rcases live as ⟨hi,hk,hn⟩
  apply reserve_product
  ipra_enter [hp] with [hi,hk,hn,ok] using [subst_valid,subst_nonzero,subst_cell]
  have h := adjusted_reserve o.profile o.frame.cut (o.selectedRank S t D)
    (o.basisAllowance S t D) (o.readerPrice J) (o.blockPrice S t D) (o.horizon S t D J)
    hp hi hk hn (.impI (o.primary_after_horizon S t D J ok.wk hp.wk .hyp0))
  simp only [o,J,reserve,excessCost,adjustedFrame,adjustedData,adjusted,orbit,OrbitWitness.profile,
    OrbitWitness.selectedRank,OrbitWitness.scheduledSteps,OrbitWitness.basisAllowance,
    OrbitWitness.readerPrice,OrbitWitness.blockPrice] at h ⊢
  exact h

#print axioms volume_adjusted

end SpreadRamifiedIndex.RegularWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
