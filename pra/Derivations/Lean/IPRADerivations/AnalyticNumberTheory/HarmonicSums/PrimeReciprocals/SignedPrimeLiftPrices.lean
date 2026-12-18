import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftPrices
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeRawLevels
import IPRADerivations.Foundations.SignedColumnPacking

/-! # Exact signed rows from the two metric models

Keep the two Gram comparisons and the integral lattice transport.
The prime charges then follow from the projector restriction cost
and the signed valuations of the initial determinants and scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.LiftComparison

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedWeightedColumns (pack packed_at)
open GRH.TerminalGainFold (weighted)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalLiftChainExchange (detBody)
open RationalLiftCompression (Lift)
open RationalPulledMetric (rawGram)
open RationalScalarDeterminantGaussianEmbedding renaming product → scalarProduct

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)}
    (W : LiftComparison) (X Y : LevelModel)

def pairingAmount (S : PTm 1) : ZT 3 :=
  let i : PTm 3 := var 0
  let L := W.L.atEntry i (Syn.shift (Syn.shift W.u))
  let P := W.P.atEntry i (Syn.shift W.r)
  L.pairingPrice P (var 1) (Syn.shift (Syn.shift S))
    (inst2 (detBody X.B X.d) i (Syn.shift X.key))
    (inst2 (detBody Y.B Y.d) i (Syn.shift Y.key))

def pairingRows (S : PTm 1) : ZB := pack (W.pairingAmount X Y S)

def imageData (T T' : PTm 2) (m : PTm 1) :=
  let i : PTm 3 := var 0
  let L := W.L.atEntry i (Syn.shift (Syn.shift W.u))
  let P := W.P.atEntry i (Syn.shift W.r)
  let x := Syn.shift X.key
  let y := Syn.shift Y.key
  Fm.all (lt i (Syn.shift (Syn.shift m)) ⟶
    rawGram X.A X.S X.B X.d X.q (inst2 T i x) L.H L.V L.m L.k i x ⋏
    rawGram Y.A Y.S Y.B Y.d Y.q (inst2 T' i y) P.H P.V P.m L.k i y ⋏
    L.pairingInputs P (var 1))

def levelData (T T' : PTm 2) (v m N : PTm 1) (read test : Fm PTm 2) :=
  let n := Syn.shift m
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    X.conditions v m ⋏ Y.conditions v m ⋏
    rationalEq (scalarProduct X.A n X.key) (scalarProduct Y.A n Y.key) ⋏ read ⋏ test ⋏
    W.imageData X Y T T' m)

variable {T T' : PTm 2} {v m N : PTm 1} {read test : Fm PTm 2}

theorem rawImages_exact (S : PTm 1)
    (h : Δ ⊢[PRAAx] W.imageData X Y T T' m) :
    Δ ⊢[PRAAx] W.rawImages X Y T T' (W.pairingRows X Y S) m S := by
  dsimp only [rawImages]
  ipra_enter [hi]
  have a := h.allOpen.wk.impE hi
  refine .andI a.andE₁ (.andI a.andE₂.andE₁ (Lift.pairing_iff.mpr (.andI a.andE₂.andE₂ ?_)))
  change _ ⊢[PRAAx] zle (W.pairingAmount X Y S)
    ((weighted (W.pairingRows X Y S) one).val (var 0) (pairT (var 1) (var 2)))
  exact PolynomialBisection.zle_congr (ZT.toZ_eq (packed_at (W.pairingAmount X Y S))) rfl
    (PolynomialBisection.zle_refl _)

theorem rawLevels_exact (S : PTm 1)
    (h : Γ ⊢[PRAAx] W.levelData X Y T T' v m N read test) :
    Γ ⊢[PRAAx] W.rawLevels X Y T T' (W.pairingRows X Y S) v m S N read test := by
  dsimp only [rawLevels]
  ipra_enter [hi,hp]
  have a := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases a as ⟨hx,hy,same,cmp,data,images⟩
  exact .andI hx (.andI hy (.andI same (.andI cmp (.andI data
    (W.rawImages_exact X Y S images)))))

#print axioms rawImages_exact
#print axioms rawLevels_exact

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.LiftComparison
