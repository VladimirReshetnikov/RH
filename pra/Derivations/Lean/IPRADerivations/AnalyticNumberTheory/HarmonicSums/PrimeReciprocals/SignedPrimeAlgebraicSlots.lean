import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDyadicSlots
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLiftComparison
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeAuxiliaryNorm

/-! # Chain and square comparisons from cleared algebraic valuations

Only the comparison of the total scalar with the sum of the cleared
valuations is needed. Each slot contributes one dyadic fee in a
chain and two for the auxiliary square. In particular the individual
ratios need not be coded as rational numbers.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.TerminalDeterminantProduct (localBounds)
open Primes (prime)
open RationalDivision (divide)
open RationalLogarithmRate (scalarFactors)
open RationalPrimeValuation (value value_power value_multiply)
open RationalPrimeValuationOrder (value_divide)
open RationalProductValues (pairedOrder)
open RationalScalarPowerGaussianEmbedding (power subst_power)

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)}
  {q p c m n v N K J : PTm 1} {a R b : ZB} {X Y : Fiber}

def LiftComparison.withOrders (W : LiftComparison) (q p : PTm 1) : LiftComparison :=
  { W with ratios := W.ratios.fixed (pairedOrder q p (num 4)) }

namespace Evaluation

variable (e : Evaluation) (U k : PTm 2)

def chainSlots (b : ZB) (X Y : Fiber) (q p m n c : PTm 1) :=
  le two (Syn.shift q) ⋏ le two (Syn.shift p) ⋏ e.slots U k b q p n c ⋏
    zle (-(ZT.ofNat (Syn.shift c)*value (var 0) (divide (X.chain m).c (Y.chain m).c)))
      (b.sum (Syn.shift n) (pairT (var 0) (var 1)))

theorem price_of_slots (d : ChainRatios) (K J : PTm 1) (hl : Δ ⊢[PRAAx] prime (var 0))
    (left : Δ ⊢[PRAAx] X.tests v m) (right : Δ ⊢[PRAAx] Y.tests v m)
    (h : Δ ⊢[PRAAx] e.chainSlots U k b X Y q p m n c) :
    Δ ⊢[PRAAx] (d.fixed (pairedOrder q p (num 4))).price X Y (dyadicFamily K J c) m n c := by
  unfold chainSlots at h
  ipra_rcases h as ⟨hq,hp,data,cmp⟩
  have paid := e.slot_cost U k d K J hl hq hp data
  have nz := (value_divide _ (X.chain m).c (Y.chain m).c hl
    (X.diagram.factorization left).andE₂.andE₁ (Y.diagram.factorization right).andE₂.andE₁).andE₁
  have mul := (value_multiply _ _ _ hl nz paid.andE₁).andE₂
  dsimp only [ChainRatios.price]
  ipra_zle zsl cmp + zsl paid.andE₂ with 𝔞 (Syn.shift c)*ZT.toZ_eq mul

def squareSlots (a b : ZB) (q p n c N : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    e.slots U k b q p n c ⋏
    zle (a.val (var 0) (var 1)) (ZT.ofNat two*b.sum (Syn.shift n) (pairT (var 0) (var 1))))

theorem local_of_slots (d : ChainRatios) (K J : PTm 1)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] e.squareSlots U k a b q p n c N) :
    let W := d.fixed (pairedOrder q p (num 4))
    let A := dyadicFamily K J c
    Γ ⊢[PRAAx] localBounds a (squareRow A n) ((W.auxiliary n).multiplier n) c N (var 0) := by
  intro W A
  unfold localBounds
  ipra_enter [hi,hl] with [hq,hp]
  have t := (h.allOpen.wk.wk.impE hi).impE hl
  have paid := e.slot_cost U k d K J hl hq hp t.andE₁
  have sq := (value_power _ _ two hl paid.andE₁).andE₂
  ipra_scope i sh Ξ
  have row := combine_at (Δ := Ξ) (A.feeSum n) (A.feeSum n) one (var 0) (var 1)
  have one' : GRH.SignedGammaWindowSelection.Grid.scalarAt one (var 1 : PTm 2) = one := by
    simp [GRH.SignedGammaWindowSelection.Grid.scalarAt]
  rw [one'] at row
  change Ξ ⊢[PRAAx] zle (a.val (var 0) (var 1))
    ((squareRow A n).val (var 0) (var 1) + ZT.ofNat (Syn.shift c)*value (var 0)
      (Syn.shift (power (W.base n) two)))
  rw [show Syn.shift (power (W.base n) two) = power (Syn.shift (W.base n)) two by
    simp only [Syn.shift,subst_power,two,one,PTm.subst_succ,PTm.subst_zero]]
  unfold squareRow
  ipra_zle zsl t.andE₂ + 2*zsl paid.andE₂ with ZT.toZ_eq row + 𝔞 (Syn.shift c)*ZT.toZ_eq sq

end Evaluation

theorem LiftComparison.chain_of_slots (W : LiftComparison) (e : Evaluation) (U k : PTm 2)
    (cost : Γ ⊢[PRAAx] scalarFactors (W.withOrders q p).ratios.h (dyadicFamily K J c).arch n
      (W.withOrders q p).ratios.u K (var 0))
    (h : Γ ⊢[PRAAx] W.matrices a R v m c N (e.chainSlots U k b W.X W.Y q p m n c)) :
    Γ ⊢[PRAAx] chainTests (W.X.chain m) (W.Y.chain m) ((W.withOrders q p).correction n)
      a R ((dyadicFamily K J c).feeSum n) v m c N :=
  (W.withOrders q p).chain (A := dyadicFamily K J c) cost h
    (fun hl left right _ check => e.price_of_slots U k W.ratios K J hl left right check)

#print axioms Evaluation.price_of_slots
#print axioms Evaluation.local_of_slots
#print axioms LiftComparison.chain_of_slots

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
