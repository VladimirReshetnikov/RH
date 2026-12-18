import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeRawLevels
import IPRADerivations.Foundations.SignedColumnPacking

/-! # Charge the determinant quotient at its actual valuation

Keep the same rational multiplier at all primes. Once both determinant
families are regular, their exact signed charges suffice for the two
level tests. Any other valid table dominates this one entry by entry. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedWeightedColumns (pack packed_at)
open GRH.TerminalGainFold (weighted)
open Primes (prime)
open PolynomialBisection (zle_congr zle_refl)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (divide)
open RationalPrimeValuation (value)
open RationalProductValues (regular)
open RationalScalarDeterminantGaussianEmbedding renaming product → scalarProduct

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)}
  {v m S N : PTm 1} {R : ZB} {read test : Fm PTm 2}

def rowBound (A B : ZB) (m N : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
      zle ((weighted A one).val (var 0) (pairT (var 1) (var 2)))
        ((weighted B one).val (var 0) (pairT (var 1) (var 2)))))

namespace LevelModel

def livePair (X Y : LevelModel) (m : PTm 1) :=
  regular X.fiber.diagram.D (Syn.shift m) X.key ⋏
  regular Y.fiber.diagram.D (Syn.shift m) Y.key

def directLevels (X Y : LevelModel) (v m N : PTm 1) (read test : Fm PTm 2) :=
  let n := Syn.shift m
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    X.conditions v m ⋏ Y.conditions v m ⋏
    rationalEq (scalarProduct X.A n X.key) (scalarProduct Y.A n Y.key) ⋏ read ⋏ test ⋏
    X.livePair Y m)

end LevelModel

namespace LiftComparison

variable (W : LiftComparison) (X Y : LevelModel)

def determinantAmount (S : PTm 1) : ZT 3 :=
  let i : PTm 3 := var 0
  let x := inst2 X.fiber.diagram.D i (Syn.shift X.key)
  let y := inst2 Y.fiber.diagram.D i (Syn.shift Y.key)
  let h := inst2 W.L.factor i (Syn.shift (Syn.shift W.u))
  Neg.neg (ZT.ofNat (Syn.shift (Syn.shift S))*value (var 1) (multiply (divide x y) h))

def determinantRows (S : PTm 1) : ZB := pack (W.determinantAmount X Y S)

private theorem shifted_pair :
    Syn.shift (pairT (var 0 : PTm 2) (var 1)) = pairT (var 1) (var 2) := by
  simp only [Syn.shift,subst_pairT,Syn.subst_var]
  rfl

theorem charged_of_direct (S : PTm 1)
    (h : Γ ⊢[PRAAx] X.directLevels Y v m N read test) :
    Γ ⊢[PRAAx] W.chargedLevels X Y (W.determinantRows X Y S) v m S N read test := by
  dsimp only [chargedLevels]
  ipra_enter [hi,hp]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨hx,hy,same,cmp,data,live⟩
  refine .andI hx (.andI hy (.andI same (.andI cmp (.andI data
    (.andI live.andE₁ (.andI live.andE₂ (.allI (.impI ?_))))))))
  rw [shifted_pair]
  exact zle_congr (ZT.toZ_eq (packed_at (W.determinantAmount X Y S))) rfl (zle_refl _)

theorem direct_of_charged (h : Γ ⊢[PRAAx] W.chargedLevels X Y R v m S N read test) :
    Γ ⊢[PRAAx] X.directLevels Y v m N read test := by
  dsimp only [LevelModel.directLevels]
  ipra_enter [hi,hp]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨hx,hy,same,cmp,data,charge⟩
  exact .andI hx (.andI hy (.andI same (.andI cmp (.andI data
    (.andI charge.andE₁ charge.andE₂.andE₁)))))

theorem determinant_rows_le (h : Γ ⊢[PRAAx] W.chargedLevels X Y R v m S N read test) :
    Γ ⊢[PRAAx] rowBound (W.determinantRows X Y S) R m N := by
  unfold rowBound
  ipra_enter [hi,hp]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨_,_,_,_,_,charge⟩
  refine .allI (.impI ?_)
  have e := charge.andE₂.andE₂.allOpen.wk.impE Prf.hyp0
  rw [shifted_pair] at e
  exact zle_congr (ZT.toZ_eq (packed_at (W.determinantAmount X Y S))).symm rfl e

#print axioms charged_of_direct
#print axioms direct_of_charged
#print axioms determinant_rows_le

end LiftComparison
end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
