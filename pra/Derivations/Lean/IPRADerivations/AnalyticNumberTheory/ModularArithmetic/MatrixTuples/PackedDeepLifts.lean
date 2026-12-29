import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSampleChanges

/-! # Samples indexed by all deep residue codes

The canonical lift of each code is integral and packs back to its
index. A replacement therefore needs only to certify its own code
or to have zero weight. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalFiniteSum (near subst_near)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra (integralRect subst_integralRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W H V : PTm 2} {p a m w z u D i : PTm n}

def deepArgs (p a m : PTm n) := pairT (pw p (deepDepth a)) m

ipra_subst deepArgs [subst_pairT,subst_ap2,subst_deepDepth]

def deepLifts : PTm 2 :=
  rationalLift (fstT (var 1)) (sndT (var 1)) (sndT (var 1)) (var 0)

theorem deepLifts_at (p a m i : PTm n) :
    Γ ⊢[PRAAx] inst2 deepLifts i (deepArgs p a m) ≐ rationalLift (pw p (deepDepth a)) m m i := by
  ipra_eval! [deepLifts,deepArgs,subst_rationalLift]

theorem deepLifts.integral (a m i : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (inst2 deepLifts i (deepArgs p a m)) m m := by
  ipra_rw [deepLifts_at] using [subst_integralRect]
  exact integral_rationalLift _ _ _ _ hp

theorem deepLifts.deepCode (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i (deepSize p a m)) :
    Γ ⊢[PRAAx] deepCode p a m (inst2 deepLifts i (deepArgs p a m)) ≐ i := by
  ipra_rw [deepLifts_at] using [subst_deepCode]
  exact deepCode_lift a m hp hi

def codedChanges (W H V : PTm 2) (p a m w z u D : PTm n) :=
  let P := Syn.shift p
  let M := Syn.shift m
  let Q := inst2 H (var 0) (Syn.shift z)
  let R := inst2 V (var 0) (Syn.shift u)
  Fm.all (lt (var 0) (deepSize P (Syn.shift a) M) ⟶
    near (inst2 W (var 0) (Syn.shift w)) R (Syn.shift D) ⋏
      ((integralRect P Q M M ⋏ deepCode P (Syn.shift a) M Q ≐ var 0) ⋎ R ≐ scalarZero))

ipra_subst codedChanges [Syn.shift_subst,Syn.subst_shift,subst_deepSize,subst_near,subst_inst2,
  subst_integralRect,subst_deepCode,subst_scalarZero]

theorem codedChanges.atIndex (h : Γ ⊢[PRAAx] codedChanges W H V p a m w z u D)
    (hi : Γ ⊢[PRAAx] lt i (deepSize p a m)) :
    Γ ⊢[PRAAx] near (inst2 W i w) (inst2 V i u) D ⋏
      ((integralRect p (inst2 H i z) m m ⋏ deepCode p a m (inst2 H i z) ≐ i) ⋎
        inst2 V i u ≐ scalarZero) := by
  ipra_elim h at i with [hi] using [codedChanges,subst_deepSize,subst_near,subst_inst2,
    subst_integralRect,subst_deepCode,subst_scalarZero]

theorem codedChanges.changes (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] codedChanges W H V p a m w z u D) :
    Γ ⊢[PRAAx] sampleChanges deepLifts W H V p a m (deepSize p a m) (deepArgs p a m) w z u D := by
  unfold sampleChanges
  ipra_enter [hi] with [hp,h] using [Fermat.subst_prime,subst_codedChanges,subst_deepSize,
    subst_sampleChange,subst_inst2,subst_deepArgs]
  ipra_scope j _ _ shifting [a,m]
  ipra_obtain ⟨err,choice⟩ := codedChanges.atIndex h hi
  have good := deepLifts.integral a' m' j hp
  have code := deepLifts.deepCode hp hi
  refine .andI err ?_
  ipra_cases choice as [keep,drop] with [good,code]
  · exact .orI₁ (.andI good (.andI keep.andE₁ (code.eqTrans keep.andE₂.eqSymm)))
  exact .orI₂ drop

#print axioms deepLifts_at
#print axioms deepLifts.integral
#print axioms deepLifts.deepCode
#print axioms codedChanges.atIndex
#print axioms codedChanges.changes

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
