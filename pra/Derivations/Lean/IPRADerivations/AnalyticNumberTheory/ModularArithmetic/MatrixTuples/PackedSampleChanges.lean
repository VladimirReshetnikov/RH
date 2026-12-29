import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedDeepSelection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedError

/-! # Replacing a weighted sample within its deep residue

Keep a nearby weight and replace the matrix by an integral one
in the same deep class. An entry may also be dropped, represented
by assigning weight zero to an arbitrary replacement matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalFiniteSum (near subst_near)
open RationalMatrixAlgebra (integralRect subst_integralRect isEq isEq_cases isEq_congr near_selected)
open RationalArithmetic (multiply)
open RationalSignedInteger (natCode)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B K W H V : PTm 2}
  {p a m N y w z u D P Q U R b i L x X r j : PTm n}

def sampleChange (p a m P Q U R D : PTm n) :=
  near U R D ⋏ ((integralRect p P m m ⋏ integralRect p Q m m ⋏
    deepCode p a m P ≐ deepCode p a m Q) ⋎ R ≐ scalarZero)

ipra_subst sampleChange [subst_near,subst_integralRect,subst_deepCode,subst_scalarZero]

def sampleChanges (K W H V : PTm 2) (p a m N y w z u D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    sampleChange (Syn.shift p) (Syn.shift a) (Syn.shift m)
      (inst2 K (var 0) (Syn.shift y)) (inst2 H (var 0) (Syn.shift z))
      (inst2 W (var 0) (Syn.shift w)) (inst2 V (var 0) (Syn.shift u)) (Syn.shift D))

ipra_subst sampleChanges [Syn.shift_subst,Syn.subst_shift,subst_sampleChange,subst_inst2]

theorem sampleChanges.atIndex (h : Γ ⊢[PRAAx] sampleChanges K W H V p a m N y w z u D)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] sampleChange p a m (inst2 K i y) (inst2 H i z) (inst2 W i w) (inst2 V i u) D := by
  ipra_elim h at i with [hi] using [sampleChanges,subst_sampleChange,subst_inst2]

theorem sampleChange.residue (j : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] le b (deepDepth a)) (h : Γ ⊢[PRAAx] sampleChange p a m P Q U R D) :
    Γ ⊢[PRAAx] near (multiply (natCode (isEq (localPack p b m m P) j)) U)
      (multiply (natCode (isEq (localPack p b m m Q) j)) R) D := by
  refine near_selected hd (isEq_cases _ _) (isEq_cases _ _) (.andI h.andE₁ ?_)
  ipra_cases h.andE₂ as [same,drop] with [hp,hb]
  · ipra_obtain ⟨ip,iq,eq⟩ := same
    exact .orI₁ (isEq_congr (deepCode.atDepth hp ip iq eq hb) (.eqRefl _))
  exact .orI₂ drop

theorem sampleChange.cell (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one D)
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x X i r j)
    (h : Γ ⊢[PRAAx] sampleChange p a m P Q U R D) :
    Γ ⊢[PRAAx] near (multiply (natCode (cellSelection p a m (fstT r) j P)) U)
      (multiply (natCode (cellSelection p a m (fstT r) j Q)) R) D := by
  refine near_selected hd (cellSelection_cases _ _ _ _ _ _) (cellSelection_cases _ _ _ _ _ _)
    (.andI h.andE₁ ?_)
  ipra_cases h.andE₂ as [same,drop] with [hp,hit]
  · ipra_obtain ⟨ip,iq,eq⟩ := same
    exact .orI₁ (deepCode.cellSelection_eq hp ip iq eq hit)
  exact .orI₂ drop

#print axioms sampleChanges.atIndex
#print axioms sampleChange.residue
#print axioms sampleChange.cell

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
