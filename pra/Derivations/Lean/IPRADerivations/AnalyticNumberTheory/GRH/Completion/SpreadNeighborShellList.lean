import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborShellCheck
import IPRADerivations.Foundations.FilteredEnumeration

/-! Rank and select on the canonical square-shell codes.
The list is intrinsic to the trace forms and the target traces.
The coverage theorem accepts an arbitrary input vector code. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborShellList

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel eqK equalizer_incl equalizer_unique equalizer_factor)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianPositiveRealArithmetic (positive)
open SpreadNeighborGramFrame (frame)
open SpreadNeighborColumn (canonical subst_canonical bound subst_bound idempotent determines)
open SpreadNeighborSquareShell (shell trace retains bounded)
open SpreadNeighborShellCheck (data subst_data test sound complete)
open SpreadNeighborCancellation (equal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def size (T V : PTm 2) (M N C x : PTm n) :=
  rank (eqK (test T V) zero) (succ (bound N C)) (data M N x)
def vector (T V : PTm 2) (M N C x r : PTm n) :=
  sel (eqK (test T V) zero) r (succ (bound N C)) (data M N x)
def position (T V : PTm 2) (M N X x : PTm n) :=
  rank (eqK (test T V) zero) (canonical X N) (data M N x)

ipra_subst size [rank,subst_bound,subst_data]
ipra_subst vector [sel,Foundations.BoundedReflection.wit,subst_bound,subst_data]
ipra_subst position [rank,subst_canonical,subst_data]

variable {T V : PTm 2} {M N C x r s H U L X : PTm n}

theorem selected (hr : Γ ⊢[PRAAx] lt r (size T V M N C x)) :
    let Y := vector T V M N C x r
    Γ ⊢[PRAAx] (canonical Y N ≐ Y) ⋏ shell T V M N Y x := by
  have e := (equalizer_incl (test T V) zero hr).andE₂
  simp only [inst2,PTm.subst_zero] at e
  exact sound e

theorem coverage (hm : Γ ⊢[PRAAx] lt zero M) (hn : Γ ⊢[PRAAx] lt zero N)
    (f : Γ ⊢[PRAAx] frame (trace T zero x) H U L N C)
    (price : Γ ⊢[PRAAx] positive (qsub (naturalPoint C) (inst2 V zero x)))
    (h : Γ ⊢[PRAAx] shell T V M N X x) :
    let r := position T V M N X x
    Γ ⊢[PRAAx] lt r (size T V M N C x) ⋏ vector T V M N C x r ≐ canonical X N := by
  intro r
  refine equalizer_factor (test T V) zero (Common.succ_le_succ (bounded hm hn f price h)) ?_
  have e := complete (idempotent X N) (retains hn h)
  simpa only [inst2,PTm.subst_zero] using e

theorem unique (hr : Γ ⊢[PRAAx] lt r (size T V M N C x))
    (hs : Γ ⊢[PRAAx] lt s (size T V M N C x))
    (e : Γ ⊢[PRAAx] equal (vector T V M N C x r) (vector T V M N C x s) N one) :
    Γ ⊢[PRAAx] r ≐ s := by
  have g := (selected hr).andE₁.eqSymm.eqTrans ((determines e).eqTrans (selected hs).andE₁)
  exact (equalizer_unique (test T V) zero hr g).eqTrans
    (equalizer_unique (test T V) zero hs (.eqRefl _)).eqSymm

#print axioms selected
#print axioms coverage
#print axioms unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborShellList
