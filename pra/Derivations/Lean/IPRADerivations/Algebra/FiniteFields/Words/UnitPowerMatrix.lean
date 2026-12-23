import IPRADerivations.Algebra.FiniteFields.Words.UnitPowerTest
import IPRADerivations.Algebra.FiniteFields.Words.SignedMatrix
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedStackKernel

/-! # Stack the signed evaluation matrices at the chosen representatives

Each block outputs a field word, i.e. d consecutive coordinates
over the coefficient modulus q. The orbit labels always use p²,
even when q is a higher power of p. At q = p the input column
stores the two coefficient words one above the other. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Algebra.FiniteFields.UnitPowers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open ModularArithmetic.PackedRectangle
open ReducedResidues.UnitOrbit (leader subst_leader cycleCount subst_cycleCount)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H z b D x j X : PTm n} {f : PTm 2}

def data (p q d H z b D x : PTm n) := pairT (args q d H z D) (pairT b (pairT p x))
ipra_subst data [subst_args]

def block (f : PTm 2) (p q d H z b D x j : PTm n) :=
  signedMatrix q d H (point q d H z D (leader f D (p*p) x j)) b (phi D)
ipra_subst block [subst_signedMatrix,subst_point,subst_leader,phi,subst_ap2]

def blockBody (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let t := sndT (var 1)
  block f (fstT (sndT t)) (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (fstT (sndT (sndT a)))
    (fstT t) (sndT (sndT (sndT a))) (sndT (sndT t)) (var 0)

def matrixOver (f : PTm 2) (p q d H z b D x : PTm n) :=
  stack (blockBody f) q d (cycleCount f D (p*p) x) (two * phi D) (data p q d H z b D x)
ipra_subst matrixOver [subst_stack,subst_cycleCount,phi,subst_ap2,subst_data]

def matrix (f : PTm 2) (p d H z b D x : PTm n) :=
  matrixOver f p p d H z b D x
ipra_subst matrix [subst_matrixOver]

theorem block_at (f : PTm 2) (p q d H z b D x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (blockBody f) j (data p q d H z b D x) ≐ block f p q d H z b D x j := by
  ipra_eval [blockBody,data,args,subst_block]

theorem matrixOver_lt (f : PTm 2) (p d H z b D x : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (matrixOver f p q d H z b D x) (size q (d * cycleCount f D (p*p) x) (two * phi D)) :=
  stack_lt _ _ _ _ _ hq

theorem matrix_lt (f : PTm 2) (d H z b D x : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (matrix f p d H z b D x) (size p (d * cycleCount f D (p*p) x) (two * phi D)) :=
  matrixOver_lt f p d H z b D x hp

theorem zero_at_leader (cfg : Γ ⊢[PRAAx] signedOrbit p d H z b D)
    (hx : Γ ⊢[PRAAx] lt X (size p (two * phi D) one))
    (kill : Γ ⊢[PRAAx] mul p (d * cycleCount f D (p*p) x) (two * phi D) one
      (matrix f p d H z b D x) X ≐ zero)
    (hj : Γ ⊢[PRAAx] lt j (cycleCount f D (p*p) x)) :
    let y := point p d H z D (leader f D (p*p) x j)
    let L := phi D
    Γ ⊢[PRAAx] WordField.signedValue p d H y b (upperPart p L L one X)
      (lowerPart p L L one X) L ≐ zero := by
  intro y L
  unfold signedOrbit at cfg
  ipra_rcases cfg as ⟨h,_,_,_,_,hb,_,_⟩
  have hy : Γ ⊢[PRAAx] lt y (pw p d) := WordField.power_lt h _ _
  exact (signed_matrix_column h hy hb hx).eqSymm.eqTrans
    (block_kernel (WordField.pos h) h.andE₂.andE₁ hj (signed_matrix_lt y b L h)
      (block_at f p p d H z b D x j) kill)

theorem test_of_kernel (cfg : Γ ⊢[PRAAx] signedOrbit p d H z b D)
    (hx : Γ ⊢[PRAAx] lt X (size p (two * phi D) one))
    (kill : Γ ⊢[PRAAx] mul p (d * cycleCount f D (p*p) x) (two * phi D) one
      (matrix f p d H z b D x) X ≐ zero) :
    let L := phi D
    Γ ⊢[PRAAx] test f p d H z b D x (upperPart p L L one X) (lowerPart p L L one X) L := by
  intro L
  unfold L test
  ipra_enter [hj] with [cfg,hx,kill] using
    [subst_signedOrbit,subst_size,subst_mul,subst_matrix,subst_cycleCount,phi,subst_ap2,
     subst_upperPart,subst_lowerPart,WordField.subst_signedValue,subst_point,subst_leader]
  exact zero_at_leader cfg hx kill hj

#print axioms block_at
#print axioms matrixOver_lt
#print axioms matrix_lt
#print axioms zero_at_leader
#print axioms test_of_kernel

end LeanProofs.IPRA.Algebra.FiniteFields.UnitPowers
