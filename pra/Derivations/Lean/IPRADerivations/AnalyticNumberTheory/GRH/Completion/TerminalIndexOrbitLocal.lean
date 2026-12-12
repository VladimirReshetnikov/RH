import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexOrbitFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexOrbitPower

/-! A prime-local generator determines the exceptional lattice, the
monic relation and the three coordinate programs. No local matrix
map or companion table is an independent input. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalIndexOrbit (lattice subst_lattice root polynomial generator minors)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalTraceGram (Data)

structure Local where
  element : PTm 2
  volume : PTm 2
  volumeDegree : PTm 2
  gamma : PTm 2
  gammaDegree : PTm 2
  left : PTm 2
  right : PTm 2
  leftDegree : PTm 2
  rightDegree : PTm 2
  leftQuotient : PTm 2
  rightQuotient : PTm 2
  leftWidth : PTm 2
  rightWidth : PTm 2
  leftLoss : PTm 2
  rightLoss : PTm 2

variable {n : ℕ} {Γ : List (Fm PTm n)} (f : Frames) (a : Data 1)
  (s : SourceData) (P τ h r : PTm 1) (D : Local)

def Local.basis : PTm 2 :=
  lattice (var 0) (scalarAt (a.field r).modulus (var 1)) D.element (scalarAt a.degree (var 1))

theorem Local.basis_at (p x : PTm n) :
    inst2 (D.basis a r) p x =
      lattice p (scalarAt (a.field r).modulus x) (inst2 D.element p x) (scalarAt a.degree x) := by
  simp only [Local.basis,inst2,subst_lattice,subst_scalarAt,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

def powerTests (p x : PTm n) :=
  let F := scalarAt (a.field r).modulus x
  let m := scalarAt a.degree x
  let G := inst2 D.element p x
  let B := lattice p F G m
  length (inst2 D.volume p x) ≐ succ (inst2 D.volumeDegree p x) ⋏
  f.equation a r p x (inst2 D.volume p x) ⋏
  nonzero (determinant B m) ⋏ minors p B (TerminalIndexOrbit.last p F G m) m ⋏
  f.orbitTests a s τ h r p x (inst2 D.gamma p x) (inst2 D.gammaDegree p x) B
    (inst2 D.left p x) (inst2 D.right p x) (inst2 D.leftQuotient p x) (inst2 D.rightQuotient p x)
    (inst2 D.leftDegree p x) (inst2 D.rightDegree p x) (inst2 D.leftWidth p x) (inst2 D.rightWidth p x)
    (inst2 D.leftLoss p x) (inst2 D.rightLoss p x)

theorem local_of_power (g v : PTm 2) (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] f.original a r x)
    (ht : Γ ⊢[PRAAx] f.powerTests a s τ h r D p x) :
    Γ ⊢[PRAAx] localAt s P τ h r ((a.field r).auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      ((a.field r).A r) a.degree p x (inst2 (D.basis a r) p x) := by
  rw [Local.basis_at]
  let F := scalarAt (a.field r).modulus x
  let m := scalarAt a.degree x
  let G := inst2 D.element p x
  unfold powerTests at ht
  ipra_rcases ht as ⟨len,eq,hn,test,rest⟩
  have c := generator p F G m hp hn test
  exact f.local_of_orbit a s P τ h r g v p x (inst2 D.gamma p x) (inst2 D.gammaDegree p x)
    (lattice p F G m) (inst2 D.left p x) (inst2 D.right p x)
    (inst2 D.leftQuotient p x) (inst2 D.rightQuotient p x)
    (inst2 D.leftDegree p x) (inst2 D.rightDegree p x) (inst2 D.leftWidth p x) (inst2 D.rightWidth p x)
    (inst2 D.leftLoss p x) (inst2 D.rightLoss p x) (root p F G m) (polynomial p F G m)
    (inst2 D.volume p x) (inst2 D.volumeDegree p x) hp hm hr hc len eq hn c.andE₁ c.andE₂ rest

#print axioms local_of_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames
