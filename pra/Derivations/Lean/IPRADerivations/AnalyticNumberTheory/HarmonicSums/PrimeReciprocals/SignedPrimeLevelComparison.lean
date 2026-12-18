import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLevelModel
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLiftComparison

/-! # Testing two explicit level models at each prime

The image comparisons give regularity of the individual determinants.
This lets us substitute the explicit terminal quotient into the height
test. If the original valuation comes from a field norm, the degree
converts the rational valuation to the same scale. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.TerminalGainFold (weighted)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalDivision (divide)
open RationalLiftCompression (Lift)
open RationalPrimeValuation (value subst_value)
open RationalScalarDeterminantGaussianEmbedding renaming product → scalarProduct

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)} {v m S N : PTm 1}
  {a R : ZB} {test : Fm PTm 2} {D P Z : PTm 2}

namespace LevelModel

variable (X Y : LevelModel)

def read (a : ZB) (m S : PTm 1) :=
  zle (a.val (var 0) (var 1))
    (-(ZT.ofNat (Syn.shift S)*value (var 0) (divide (X.amount m) (Y.amount m))))

def normRead (a : ZB) (m S : PTm 1) (D P Z : PTm 2) :=
  Syn.shift S ≐ D*P ⋏
    ZT.eq (a.val (var 0) (var 1)) (-(ZT.ofNat P*value (var 0) Z)) ⋏
    zle (ZT.ofNat D*value (var 0) (divide (X.amount m) (Y.amount m))) (value (var 0) Z)

theorem read_of_norm (h : Δ ⊢[PRAAx] X.normRead Y a m S D P Z) :
    Δ ⊢[PRAAx] X.read Y a m S := by
  unfold normRead at h
  ipra_rcases h as ⟨size,row,cmp⟩
  unfold read
  ipra_rw [size] using [ZT.subst_neg,ZT.subst_mul,ZT.subst_ofNat]
  ipra_zle 𝔞 P*zsl cmp with -ZT.toZ_eq row

private theorem read_at {u : ZT 2} {p s X Y : PTm 2} (e : Δ ⊢[PRAAx] X ≐ Y)
    (h : Δ ⊢[PRAAx] zle u (-(ZT.ofNat s*value p Y))) :
    Δ ⊢[PRAAx] zle u (-(ZT.ofNat s*value p X)) := by
  ipra_rw [e] using [ZT.subst_neg,ZT.subst_mul,subst_value]
  exact h

end LevelModel

namespace LiftComparison

variable (W : LiftComparison) (X Y : LevelModel)

def forLevels : LiftComparison := { W with X := X.fiber, Y := Y.fiber }

def levelPoint (R : ZB) (v m S : PTm 1) (read test : Fm PTm 2) :=
  let n := Syn.shift m
  let p : PTm 2 := var 0
  le two n ⋏ X.conditions v m ⋏ Y.conditions v m ⋏
    rationalEq (scalarProduct X.A n X.key) (scalarProduct Y.A n Y.key) ⋏ read ⋏ test ⋏
    W.L.images W.P X.fiber.diagram.D Y.fiber.diagram.D X.fiber.diagram.initial
      Y.fiber.diagram.initial (weighted R one) p n (Syn.shift S) X.key Y.key
      (Syn.shift W.u) W.r (pairT p (var 1))

def levelTests (R : ZB) (v m S N : PTm 1) (read test : Fm PTm 2) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶ W.levelPoint X Y R v m S read test)

theorem matrices_of_level_tests
    (h : Γ ⊢[PRAAx] W.levelTests X Y R v m S N (X.read Y a m S) test) :
    Γ ⊢[PRAAx] (W.forLevels X Y).matrices a R v m S N test := by
  dsimp only [matrices,forLevels]
  ipra_enter [hi,hp]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  dsimp only [levelPoint] at t
  ipra_rcases t as ⟨hm,hx,hy,same,read,check,images⟩
  have reg := (Lift.charges_of_image hp images).andE₂.andE₁
  have eq := LevelModel.amount_ratio hp hm hx hy reg
  exact .andI (X.tests hx) (.andI (Y.tests hy) (.andI same
    (.andI (LevelModel.read_at eq read) (.andI check images))))

theorem matrices_of_degree
    (h : Γ ⊢[PRAAx] W.levelTests X Y R v m S N (X.normRead Y a m S D P Z) test) :
    Γ ⊢[PRAAx] (W.forLevels X Y).matrices a R v m S N test := by
  apply W.matrices_of_level_tests X Y
  unfold levelTests
  ipra_enter [hi,hp]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  dsimp only [levelPoint] at t ⊢
  ipra_rcases t as ⟨hm,hx,hy,same,read,check,images⟩
  exact .andI hm (.andI hx (.andI hy (.andI same
    (.andI (X.read_of_norm Y read) (.andI check images)))))

#print axioms LevelModel.read_of_norm
#print axioms matrices_of_level_tests
#print axioms matrices_of_degree

end LiftComparison
end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
