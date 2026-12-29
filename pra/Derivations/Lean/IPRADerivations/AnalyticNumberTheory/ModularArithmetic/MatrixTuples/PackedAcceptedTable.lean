import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitCover

/-! # Sufficient tests on the selected polynomial at each row

Check only the row of coefficients selected by the signature
lookup. These checks give the integral coefficients for the record
construction and coverage for the trace approximation. -/

set_option autoImplicit false
set_option maxHeartbeats 1010000
set_option maxRecDepth 22500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalMatrixHorner (coefficientsIntegral subst_coefficientsIntegral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L x i : PTm n}

def acceptedRow (F G B : PTm 2) (p a m L x i : PTm n) :=
  let b := splitData G B p a m L x i
  let V := inst2 G i x
  integralRect p V m m ⋏ coefficientsIntegral F p (fstT b) (fstT (sndT b)) ⋏
    lt (polynomialChoice F p a m (fstT b) (fstT (sndT b)) V) (shearCandidateSize p a (a+one) m)

def acceptedTable (F G B : PTm 2) (p a m L x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ acceptedRow F G B (Syn.shift p) (Syn.shift a)
    (Syn.shift m) (Syn.shift L) (Syn.shift x) (var 0))

ipra_subst acceptedRow [subst_integralRect,subst_inst2,subst_coefficientsIntegral,
  subst_fstT,subst_sndT,subst_splitData,subst_polynomialChoice,subst_shearCandidateSize]
ipra_subst acceptedTable [Syn.shift_subst,Syn.subst_shift,subst_acceptedRow]

theorem acceptedTable.row (h : Γ ⊢[PRAAx] acceptedTable F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] acceptedRow F G B p a m L x i := by
  ipra_elim h at i with [hi] using [acceptedTable,subst_acceptedRow]

theorem acceptedTable.integrals (h : Γ ⊢[PRAAx] acceptedTable F G B p a m L x) :
    Γ ⊢[PRAAx] splitIntegrals F G B p a m L x := by
  dsimp only [splitIntegrals]
  ipra_enter [hi] with [h] using [subst_acceptedTable,subst_coefficientsIntegral,subst_fstT,
    subst_sndT,subst_splitData]
  exact (acceptedTable.row h hi).andE₂.andE₁

theorem acceptedTable.coverage (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] acceptedTable F G B p a m L x) :
    Γ ⊢[PRAAx] splitCoverage F G B p a m L x := by
  unfold splitCoverage
  ipra_enter [hi] with [hp,h] using [Fermat.subst_prime,subst_acceptedTable,
    subst_splitCovered,subst_inst2]
  ipra_obtain ⟨ik,_,ok⟩ := acceptedTable.row h hi
  exact splitCovered.of_choice hp hi ik ok

#print axioms acceptedTable.row
#print axioms acceptedTable.integrals
#print axioms acceptedTable.coverage

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
