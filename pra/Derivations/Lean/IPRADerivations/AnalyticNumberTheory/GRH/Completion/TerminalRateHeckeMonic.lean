import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicRelativeNorm
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLevelNonzero
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeMonicSlots

/-! # Reading both local comparisons in a prime-dependent monic quotient

The chosen field, its relative degree and the two representatives
may all depend on the prime. The amount comparison uses coefficient
divisibility. The other two comparisons use the reduced products.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalArgmin (subst_rationalEq)
open RationalDivision (divide reciprocal)
open RationalMonicBasisTest (relative relative_lower)
open RationalMonicConstant (constant)
open RationalMonicDomain (domain)
open RationalMonicFamilyProduct (nonzero_constant)
open RationalMonicScalarNorm (norm)
open RationalScalarPowerGaussianEmbedding (subst_power)
open RationalScalarRows (rows shaped)
open SignedPrimeHeight (LevelModel LiftComparison NormList)
open TerminalCorrectedGram (Data)

/-- Flat coefficient lists for the common local field and its elements. -/
structure LocalField where
  degree : PTm 2
  modulus : PTm 2
  gamma : PTm 2
  volume : PTm 2

namespace LocalField

variable (b : LocalField) (D : PTm 1)

def size := b.degree * Syn.shift D
def F := rows b.modulus (b.size D)
def A := rows b.gamma (b.size D)
def Z := rows b.volume (b.size D)

def reads (G V : PTm 2) :=
  let n := b.size D
  le one b.degree ⋏ domain (b.F D) n ⋏ RationalIntegralBuffers.coefficients (var 0) b.modulus n ⋏
    relative (norm (b.F D) (b.A D) n) G b.degree ⋏ relative (norm (b.F D) (b.Z D) n) V b.degree

end LocalField

structure MonicInputs where
  X : LevelModel
  Y : LevelModel
  U : LiftComparison
  T : PTm 2
  T' : PTm 2
  F : MonicSlots
  H : MonicSlots

namespace MonicInputs

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)}
  (d : MonicInputs) (b : LocalField) (a : Data 1) (G V : PTm 2) (q p m N : PTm 1) (R : ZB)

def inputs : NormInputs :=
  let D := a.degree
  ⟨d.X,d.Y,d.U,d.T,d.T',d.F.over (b.F D) (b.size D) b.degree,
    d.H.over (b.F D) (b.size D) b.degree⟩

def volumeTest :=
  RationalWeightedLocal.coefficients (var 0) (reciprocal (divide (d.X.amount m) (d.Y.amount m)))
    b.volume (b.size a.degree)

def pairs :=
  let D := a.degree
  let n := b.size D
  let c := constant (divide (d.X.scalar m) (d.Y.scalar m)) n
  let P := (d.inputs b a).power N
  d.F.tests (b.F D) n b.degree c one q p D P ⋏ d.H.tests (b.F D) n b.degree (b.A D) two q p D P

def tests :=
  let P := (d.inputs b a).power N
  d.U.rawLevels d.X d.Y d.T d.T' R a.columnCount m (a.degree*P) N
    (b.reads a.degree G V ⋏ d.volumeTest b a m) (d.pairs b a q p m N)

theorem at_prime (hp : Δ ⊢[PRAAx] prime (var 0))
    (hm : Δ ⊢[PRAAx] le two (Syn.shift m)) (hD : Δ ⊢[PRAAx] le one (Syn.shift a.degree))
    (hx : Δ ⊢[PRAAx] d.X.conditions a.columnCount m)
    (hy : Δ ⊢[PRAAx] d.Y.conditions a.columnCount m)
    (read : Δ ⊢[PRAAx] b.reads a.degree G V ⋏ d.volumeTest b a m)
    (slots : Δ ⊢[PRAAx] d.pairs b a q p m N)
    (images : Δ ⊢[PRAAx] d.U.rawImages d.X d.Y d.T d.T' R m (a.degree*(d.inputs b a).power N)) :
    let x := d.inputs b a
    let P := x.power N
    let D := a.degree
    Δ ⊢[PRAAx] NormList.amountBoundAt d.X d.Y m D V ⋏
      x.F.check q p D P (divide (d.X.scalar m) (d.Y.scalar m)) (Syn.shift D) one ⋏
      x.H.check q p D P G one two := by
  have nz := d.U.nonzero_ratios d.X d.Y hp hm hx hy images
  have data := read.andE₁
  dsimp only [LocalField.reads] at data
  ipra_rcases data as ⟨hd,field,modulus,aux,vol⟩
  have size := Common.one_le_mul _ _ hd hD
  have hf := shaped (Γ := Δ) b.modulus (b.size a.degree)
  have f := RationalMonicBasisTest.field _ _ _ modulus
  refine .andI (relative_lower hp hD hd nz.andE₂ vol modulus read.andE₂) (.andI ?_ ?_)
  · exact d.F.check hp size (sequence_length _ _ _) hf field f hd (le_refl _)
      (RationalMonicConstant.shape _ _) (nonzero_constant hp size hf nz.andE₁)
      (RationalMonicConstant.scalar _ _ _ size hf) slots.andE₁
  · refine d.H.check hp size (sequence_length _ _ _) hf field f hd Common.one_le_two
      (shaped _ _) aux.andE₁ ?_ slots.andE₂
    ipra_rw [mul_comm b.degree one,one_mul b.degree] using [subst_rationalEq,subst_power]
    exact aux.andE₂

theorem to_tests (hm : Γ ⊢[PRAAx] le two m) (hD : Γ ⊢[PRAAx] le one a.degree)
    (h : Γ ⊢[PRAAx] d.tests b a G V q p m N R) :
    Γ ⊢[PRAAx] (d.inputs b a).testsAt a G V q p m N R := by
  dsimp only [NormInputs.testsAt,LiftComparison.rawLevels]
  refine .andI ?_ ?_
  all_goals
    ipra_enter [hi,hp] with [hm,hD]
    have t := (h.allOpen.wk.wk.impE hi).impE hp
    ipra_rcases t as ⟨hx,hy,same,read,slots,images⟩
    have r := d.at_prime b a G V q p m N R hp hm hD hx hy read slots images
  · exact .andI hx (.andI hy (.andI same (.andI r.andE₁ (.andI r.andE₂.andE₁ images))))
  · exact r.andE₂.andE₂

#print axioms at_prime
#print axioms to_tests

end MonicInputs
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
