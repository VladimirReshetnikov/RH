import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeCyclicSlots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeMonic

/-! # The local level tests from unscaled cyclic data

The individual factors and torsion matrices are specified before
choosing the common clearing power. The scaled readings, enlarged
operators and paired signed evaluations are computed from them.
-/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalDivision (divide)
open RationalMonicLattice (lattice)
open RationalMonicConstant (constant)
open RationalMonicFamilyProduct (arg norms comparison shapes liveFactors regular_of_live)
open SignedPrimeHeight (LevelModel LiftComparison)
open SignedPrimeHeight.CyclicProgram (action evaluation)
open TerminalCorrectedGram (Data)

structure CyclicSlots where
  count : PTm 1
  factors : PTm 2
  key : PTm 2
  operator : PTm 2
  exponents : PTm 2
  indices : PTm 2

namespace CyclicSlots

variable {Δ : List (Fm PTm 2)} (s : CyclicSlots) (b : LocalField) (D : PTm 1)
  {q p : PTm 1} {G V A t : PTm 2}

def keyAt := arg (b.F D) (b.size D) s.key

def program (P : PTm 1) : MonicSlots :=
  ⟨s.count,evaluation (norms s.factors) (s.keyAt b D) b.degree (Syn.shift P),
    action s.operator b.degree (Syn.shift D) (Syn.shift P),s.exponents,s.factors,s.key⟩

def tests (A t : PTm 2) (q p : PTm 1) :=
  let n := b.size D
  let k := Syn.shift s.count
  let B := comparison s.factors (b.F D) A n k s.key t
  SignedPrimeHeight.CyclicProgram.tests (norms s.factors) (s.keyAt b D) b.degree
    s.operator s.exponents s.indices q p D s.count ⋏
  shapes s.factors n k s.key ⋏ liveFactors s.factors n k s.key ⋏ lattice (var 0) (b.F D) B n

theorem slots (P : PTm 1) (hp : Δ ⊢[PRAAx] prime (var 0))
    (hd : Δ ⊢[PRAAx] le one (Syn.shift D)) (field : Δ ⊢[PRAAx] b.reads D G V)
    (h : Δ ⊢[PRAAx] s.tests b D A t q p) :
    Δ ⊢[PRAAx] (s.program b D P).tests (b.F D) (b.size D) b.degree A t q p D P := by
  have hm := Common.one_le_mul _ _ field.andE₁ hd
  have reg := regular_of_live hm (sequence_length _ _ _) (RationalScalarRows.shaped _ _)
    field.andE₂.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁
  exact .andI (SignedPrimeHeight.CyclicProgram.slots P hp field.andE₁ reg h.andE₁) h.andE₂

#print axioms slots

end CyclicSlots

def LocalField.power (b : LocalField) (N : PTm 1) :=
  Foundations.PositiveCommonMultiple.paired b.degree b.degree N (var 0)

structure CyclicInputs where
  X : LevelModel
  Y : LevelModel
  U : LiftComparison
  T : PTm 2
  T' : PTm 2
  F : CyclicSlots
  H : CyclicSlots

namespace CyclicInputs

variable {Γ : List (Fm PTm 1)} (d : CyclicInputs) (b : LocalField) (a : Data 1)
  (G V : PTm 2) (q p m N : PTm 1) (R : ZB)

def monic : MonicInputs :=
  let P := b.power N
  ⟨d.X,d.Y,d.U,d.T,d.T',d.F.program b a.degree P,d.H.program b a.degree P⟩

def inputs := (d.monic b a N).inputs b a

def tests :=
  let D := a.degree
  let ref := constant (divide (d.X.scalar m) (d.Y.scalar m)) (b.size D)
  d.U.rawLevels d.X d.Y d.T d.T' R a.columnCount m (D*b.power N) N
    (b.reads D G V ⋏ (d.monic b a N).volumeTest b a m)
    (d.F.tests b D ref one q p ⋏ d.H.tests b D (b.A D) two q p)

theorem to_tests (hm : Γ ⊢[PRAAx] le two m) (hd : Γ ⊢[PRAAx] le one a.degree)
    (h : Γ ⊢[PRAAx] d.tests b a G V q p m N R) :
    Γ ⊢[PRAAx] (d.inputs b a N).testsAt a G V q p m N R := by
  apply (d.monic b a N).to_tests b a G V q p m N R hm hd
  dsimp only [MonicInputs.tests,LiftComparison.rawLevels]
  ipra_enter [hi,hp] with [hd]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨hx,hy,same,read,slots,images⟩
  have left := d.F.slots b a.degree (b.power N) hp hd read.andE₁ slots.andE₁
  have right := d.H.slots b a.degree (b.power N) hp hd read.andE₁ slots.andE₂
  exact .andI hx (.andI hy (.andI same (.andI read (.andI (.andI left right) images))))

#print axioms to_tests

end CyclicInputs
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
