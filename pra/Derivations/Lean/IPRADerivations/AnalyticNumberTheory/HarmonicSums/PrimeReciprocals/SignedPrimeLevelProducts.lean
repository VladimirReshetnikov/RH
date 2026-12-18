import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ClearedIntegralProducts
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ValuationColumn
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLevelSlots

/-! # Read the two exact valuation columns against level products

For the volume, compare a field norm with the degree-th power of
the quotient of two explicit determinant products. For each family
of cleared valuations use a single integral product in the common
extension. The auxiliary family occurs with multiplicity two. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.TerminalEmbeddingSource (fees)
open GRH.TerminalGainPrice (at_shift)
open Primes (prime)
open RationalDivision (divide)
open RationalPrimeValuation (value)
open RationalValuationColumn (chargesAt)
open RationalProductValues (integralComparison of_integral_comparison)

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)}
  {D P Q m n N q p v : PTm 1} {b R : ZB} {U k : PTm 2}
  {e : Evaluation} {X Y : LevelModel}

structure NormList where
  factors : PTm 2
  key : PTm 2
  degree : PTm 2

namespace NormList

def compare (f : NormList) (b : ZB) (P n : PTm 1) (G h t : PTm 2) :=
  integralComparison f.factors b (var 0) f.degree (Syn.shift P) (Syn.shift n)
    f.key (pairT (var 0) (var 1)) G h t

def columnAt (Q : PTm 2) (D P : PTm 1) := fees (chargesAt Q P) one D

theorem columnAt_eq (Q : PTm 2) (D P : PTm 1) (hd : Δ ⊢[PRAAx] le one (Syn.shift D)) :
    Δ ⊢[PRAAx] ZT.eq ((columnAt Q D P).val (var 0) (var 1))
      (-(ZT.ofNat (Syn.shift P)*value (var 0) Q)) := by
  have h := RationalValuationColumn.totalAt (Γ := Δ) Q P D (var 0) (var 1) (by rw [at_shift]; exact hd)
  rw [at_shift,inst2_vars] at h
  exact h

def squaresAt (f : NormList) (e : Evaluation) (U k : PTm 2) (b : ZB) (q p n D P : PTm 1) (Q : PTm 2) (N : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    e.slots U k b q p n (D*P) ⋏ f.compare b P n Q one two)

theorem square_slots_at {Q : PTm 2} {f : NormList} (hd : Γ ⊢[PRAAx] le one D)
    (t : Γ ⊢[PRAAx] f.squaresAt e U k b q p n D P Q N) :
    Γ ⊢[PRAAx] e.squareSlots U k (columnAt Q D P) b q p n (D*P) N := by
  unfold Evaluation.squareSlots
  ipra_enter [hi,hp] with [hd]
  have a := (t.allOpen.wk.wk.impE hi).impE hp
  have cmp := of_integral_comparison hp a.andE₂
  have eq := columnAt_eq Q D P hd
  refine .andI a.andE₁ ?_
  simp only [Syn.shift] at cmp eq ⊢
  ipra_zle zsl cmp with -ZT.toZ_eq eq

def steps (f : NormList) (e : Evaluation) (U k : PTm 2) (b : ZB) (X Y : LevelModel)
    (q p m n D P : PTm 1) :=
  e.slots U k b q p n (D*P) ⋏
  f.compare b P n (divide (X.scalar m) (Y.scalar m)) (Syn.shift D) one

theorem level_slots {f : NormList} (hp : Δ ⊢[PRAAx] prime (var 0))
    (hq₁ : Δ ⊢[PRAAx] le two (Syn.shift q)) (hq₂ : Δ ⊢[PRAAx] le two (Syn.shift p))
    (t : Δ ⊢[PRAAx] f.steps e U k b X Y q p m n D P) :
    Δ ⊢[PRAAx] e.levelSlots U k b X Y q p m n (D*P) := by
  have cmp := of_integral_comparison hp t.andE₂
  refine .andI hq₁ (.andI hq₂ (.andI t.andE₁ ?_))
  simp only [Syn.shift,PTm.subst_mul] at cmp ⊢
  ipra_zle zsl cmp

def amountBoundAt (X Y : LevelModel) (m D : PTm 1) (Q : PTm 2) :=
  zle (ZT.ofNat (Syn.shift D)*value (var 0) (divide (X.amount m) (Y.amount m)))
    (value (var 0) Q)

theorem matrices_at {Q : PTm 2} (W : LiftComparison) {f : NormList}
    (hd : Γ ⊢[PRAAx] le one D) (hq₁ : Γ ⊢[PRAAx] le two q) (hq₂ : Γ ⊢[PRAAx] le two p)
    (t : Γ ⊢[PRAAx] W.levelTests X Y R v m (D*P) N (amountBoundAt X Y m D Q)
      (f.steps e U k b X Y q p m n D P)) :
    Γ ⊢[PRAAx] (W.forLevels X Y).matrices (columnAt Q D P) R v m (D*P) N
      (e.chainSlots U k b X.fiber Y.fiber q p m n (D*P)) := by
  apply W.matrices_of_norm_slots X Y (D := Syn.shift D) (P := Syn.shift P) (Z := Q)
  unfold LiftComparison.levelTests
  ipra_enter [hi,hp] with [hd,hq₁,hq₂]
  have a := (t.allOpen.wk.wk.impE hi).impE hp
  dsimp only [LiftComparison.levelPoint] at a ⊢
  ipra_rcases a as ⟨hm,hx,hy,same,cmp,data,images⟩
  have eq := columnAt_eq Q D P hd
  have size : Syn.shift (D*P) = Syn.shift D*Syn.shift P := by simp only [Syn.shift,PTm.subst_mul]
  refine .andI hm (.andI hx (.andI hy (.andI same (.andI ?_ (.andI
    (level_slots hp hq₁ hq₂ data) images)))))
  exact .andI (by rw [size]; exact .eqRefl _) (.andI eq cmp)

def column (Q D P : PTm 1) := columnAt (Syn.shift Q) D P

theorem column_eq (Q D P : PTm 1) (hd : Δ ⊢[PRAAx] le one (Syn.shift D)) :
    Δ ⊢[PRAAx] ZT.eq ((column Q D P).val (var 0) (var 1))
      (-(ZT.ofNat (Syn.shift P)*value (var 0) (Syn.shift Q))) := by
  exact columnAt_eq _ _ _ hd

def squares (f : NormList) (e : Evaluation) (U k : PTm 2) (b : ZB) (q p n D P Q N : PTm 1) :=
  f.squaresAt e U k b q p n D P (Syn.shift Q) N

theorem square_slots {f : NormList} (hd : Γ ⊢[PRAAx] le one D)
    (t : Γ ⊢[PRAAx] f.squares e U k b q p n D P Q N) :
    Γ ⊢[PRAAx] e.squareSlots U k (column Q D P) b q p n (D*P) N := by
  exact square_slots_at hd t

def amountBound (X Y : LevelModel) (m D Q : PTm 1) :=
  amountBoundAt X Y m D (Syn.shift Q)

theorem matrices (W : LiftComparison) {f : NormList}
    (hd : Γ ⊢[PRAAx] le one D) (hq₁ : Γ ⊢[PRAAx] le two q) (hq₂ : Γ ⊢[PRAAx] le two p)
    (t : Γ ⊢[PRAAx] W.levelTests X Y R v m (D*P) N (amountBound X Y m D Q)
      (f.steps e U k b X Y q p m n D P)) :
    Γ ⊢[PRAAx] (W.forLevels X Y).matrices (column Q D P) R v m (D*P) N
      (e.chainSlots U k b X.fiber Y.fiber q p m n (D*P)) := by
  exact matrices_at W hd hq₁ hq₂ t

#print axioms square_slots_at
#print axioms matrices_at

#print axioms square_slots
#print axioms level_slots
#print axioms matrices

end NormList
end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
