import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSignatureOwner

/-! # Assign a single polynomial to each trace signature

The data program gives a degree, a coefficient parameter and a
rank. Only the selected representative must pass the projector
test. Every row of the family then splits using the polynomial
assigned to its representative. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 22800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalMatrixHorner (scalarHorner coefficientsIntegral subst_coefficientsIntegral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L x i : PTm n}

def splitRow (F G B : PTm 2) (p a m L x i : PTm n) :=
  let b := inst2 B i x
  integralRect p (inst2 G i x) m m ⋏
    (splitOwner G p a m L x i ≐ i ⟶ splitTest F p a m (inst2 G i x)
      (fstT b) (fstT (sndT b)) (sndT (sndT b)))

def splitTable (F G B : PTm 2) (p a m L x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ splitRow F G B (Syn.shift p) (Syn.shift a) (Syn.shift m)
    (Syn.shift L) (Syn.shift x) (var 0))

def splitData (G B : PTm 2) (p a m L x i : PTm n) :=
  inst2 B (splitOwner G p a m L x i) x

ipra_subst splitRow [subst_integralRect,subst_splitOwner,subst_splitTest,subst_inst2,subst_fstT,subst_sndT]
ipra_subst splitTable [Syn.shift_subst,Syn.subst_shift,subst_splitRow]
ipra_subst splitData [subst_inst2,subst_splitOwner]

theorem splitTable.row (h : Γ ⊢[PRAAx] splitTable F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] splitRow F G B p a m L x i := by
  ipra_elim h at i with [hi] using [splitTable,subst_splitRow]

theorem splitTable.test (h : Γ ⊢[PRAAx] splitTable F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L) :
    let j := splitOwner G p a m L x i
    let b := splitData G B p a m L x i
    Γ ⊢[PRAAx] splitTest F p a m (inst2 G j x) (fstT b) (fstT (sndT b)) (sndT (sndT b)) := by
  ipra_obtain ⟨hj,_,fix⟩ := splitOwner_spec G p a m x hi
  exact (splitTable.row h hj).andE₂.impE fix

theorem splitTable.split (hp : Γ ⊢[PRAAx] prime p)
    (depth : Γ ⊢[PRAAx] le (splitDepth G m L x) a)
    (h : Γ ⊢[PRAAx] splitTable F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L) :
    let b := splitData G B p a m L x i
    Γ ⊢[PRAAx] traceSplit p a m (scalarHorner F (inst2 G i x) m (fstT b) (fstT (sndT b))
      (succ (fstT b))) := by
  ipra_obtain ⟨hj,e,_⟩ := splitOwner_spec G p a m x hi
  exact splitTest.split hp depth hj hi (splitTable.row h hj).andE₁ (splitTable.row h hi).andE₁
    (splitTable.test h hi) e

/-- Only the coefficients read from the selected rows are needed
for record validity and disjointness. -/
def splitIntegrals (F G B : PTm 2) (p a m L x : PTm n) :=
  let b := splitData G B (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift L) (Syn.shift x) (var 0)
  Fm.all (lt (var 0) (Syn.shift L) ⟶ coefficientsIntegral F (Syn.shift p) (fstT b) (fstT (sndT b)))

ipra_subst splitIntegrals [Syn.shift_subst,Syn.subst_shift,subst_coefficientsIntegral,
  subst_fstT,subst_sndT,subst_splitData]

theorem splitIntegrals.atIndex (h : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x)
    (hi : Γ ⊢[PRAAx] lt i L) :
    let b := splitData G B p a m L x i
    Γ ⊢[PRAAx] coefficientsIntegral F p (fstT b) (fstT (sndT b)) := by
  ipra_elim h at i with [hi] using [splitIntegrals,subst_coefficientsIntegral,
    subst_fstT,subst_sndT,subst_splitData]

theorem splitTable.integrals (h : Γ ⊢[PRAAx] splitTable F G B p a m L x) :
    Γ ⊢[PRAAx] splitIntegrals F G B p a m L x := by
  dsimp only [splitIntegrals]
  ipra_enter [hi] with [h] using [subst_splitTable,subst_coefficientsIntegral,subst_fstT,
    subst_sndT,subst_splitData]
  exact (splitTable.test h hi).andE₂.andE₂.andE₁

#print axioms splitIntegrals.atIndex
#print axioms splitTable.integrals
#print axioms splitTable.row
#print axioms splitTable.test
#print axioms splitTable.split

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
