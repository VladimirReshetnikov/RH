import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLevelComparison
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeAlgebraicSlots

/-! # Algebraic slots for the residual scalars of two level models

The scalar test now reads the product of the level factor and the
individual square factors directly. The proof uses no valuation of
a common step factor at this stage. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalDivision (divide)
open RationalPrimeValuation (value subst_value)

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)}
  {q p v m n S N : PTm 1} {a b R : ZB} {D P Z U k : PTm 2}
  {e : Evaluation} {X Y : LevelModel}

namespace Evaluation

def levelSlots (e : Evaluation) (U k : PTm 2) (b : ZB) (X Y : LevelModel) (q p m n c : PTm 1) :=
  le two (Syn.shift q) ⋏ le two (Syn.shift p) ⋏ e.slots U k b q p n c ⋏
    zle (-(ZT.ofNat (Syn.shift c)*value (var 0) (divide (X.scalar m) (Y.scalar m))))
      (b.sum (Syn.shift n) (pairT (var 0) (var 1)))

private theorem upper_at {u : ZT 2} {p s X Y : PTm 2} (e : Δ ⊢[PRAAx] X ≐ Y)
    (h : Δ ⊢[PRAAx] zle (-(ZT.ofNat s*value p Y)) u) :
    Δ ⊢[PRAAx] zle (-(ZT.ofNat s*value p X)) u := by
  ipra_rw [e] using [ZT.subst_neg,ZT.subst_mul,subst_value]
  exact h

theorem chain_slots_of_levels (hm : Δ ⊢[PRAAx] le two (Syn.shift m))
    (hy : Δ ⊢[PRAAx] Y.conditions v m) (h : Δ ⊢[PRAAx] e.levelSlots U k b X Y q p m n S) :
    Δ ⊢[PRAAx] e.chainSlots U k b X.fiber Y.fiber q p m n S := by
  unfold levelSlots at h
  ipra_rcases h as ⟨hq,hp,slots,read⟩
  exact .andI hq (.andI hp (.andI slots (upper_at (LevelModel.scalar_ratio (X := X) hm hy) read)))

end Evaluation

namespace LiftComparison

variable (W : LiftComparison) (X Y : LevelModel)

theorem tests_of_level_slots {read : Fm PTm 2}
    (h : Γ ⊢[PRAAx] W.levelTests X Y R v m S N read (e.levelSlots U k b X Y q p m n S)) :
    Γ ⊢[PRAAx] W.levelTests X Y R v m S N read
      (e.chainSlots U k b X.fiber Y.fiber q p m n S) := by
  unfold levelTests
  ipra_enter [hi,hp]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  dsimp only [levelPoint] at t ⊢
  ipra_rcases t as ⟨hm,hx,hy,same,readout,check,images⟩
  exact .andI hm (.andI hx (.andI hy (.andI same (.andI readout
    (.andI (Evaluation.chain_slots_of_levels hm hy check) images)))))

theorem matrices_of_norm_slots
    (h : Γ ⊢[PRAAx] W.levelTests X Y R v m S N (X.normRead Y a m S D P Z)
      (e.levelSlots U k b X Y q p m n S)) :
    Γ ⊢[PRAAx] (W.forLevels X Y).matrices a R v m S N
      (e.chainSlots U k b X.fiber Y.fiber q p m n S) :=
  W.matrices_of_degree X Y (W.tests_of_level_slots X Y h)

#print axioms Evaluation.chain_slots_of_levels
#print axioms tests_of_level_slots
#print axioms matrices_of_norm_slots

end LiftComparison
end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
