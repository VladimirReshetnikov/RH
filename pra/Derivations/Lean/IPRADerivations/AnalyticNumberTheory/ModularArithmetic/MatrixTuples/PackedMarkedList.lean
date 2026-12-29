import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMarkedBit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalArrowRule

/-! # Reading a marked shear at an ordered pair of vertices

Global parameters use the common argument x. Frame data belong
to a vertex. Marks and the arguments of the local reading map
belong to an ordered pair. The two outside tests use the original
matrix codes, so no injectivity of the local reading is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (ArrowRule)
open RationalBoundedArrowCode (width subst_width swap subst_swap)

structure MarkedList where
  p : PTm 2
  a : PTm 2
  e : PTm 2
  m : PTm 2
  dim : PTm 2
  cap : PTm 2
  A : PTm 2
  b : PTm 2
  K : PTm 2
  B : PTm 2
  C : PTm 2
  D : PTm 2
  U : PTm 2
  mark : PTm 3
  args : PTm 3
  read : PTm 2
  outside : PTm 2

namespace MarkedList

variable (s : MarkedList) {n : ℕ} {Γ : List (Fm PTm n)}

def frame (i x : PTm n) :=
  shearFrame (inst2 s.p zero x) (inst2 s.a zero x) (inst2 s.e zero x) (inst2 s.A i x)
    (inst2 s.m zero x) (inst2 s.b i x) (inst2 s.K i x) (inst2 s.B i x) (inst2 s.C i x)
    (inst2 s.D i x) (inst2 s.U i x)

def degreeAt (i x : PTm n) :=
  let m := inst2 s.m zero x
  let b := inst2 s.b i x
  frameDegree (inst2 s.p zero x) (inst2 s.a zero x) m b (monus m b)
    (inst2 s.K i x) (inst2 s.B i x) (inst2 s.C i x) (inst2 s.D i x) (inst2 s.U i x)

def backward (i j x u k : PTm n) :=
  reverseCodeIndex s.read (inst2 s.p zero x) (inst2 s.a zero x) (inst2 s.m zero x)
    (inst2 s.b i x) (inst2 s.b j x) (inst2 s.K i x) (inst2 s.B i x) (inst2 s.C i x)
    (inst2 s.D i x) (inst2 s.U i x) (inst2 s.K j x) (inst2 s.B j x) (inst2 s.C j x)
    (inst2 s.D j x) (inst2 s.U j x) (inst3 s.args i j x) (inst3 s.args j i x) u k

def localTest (i j x u k : PTm n) :=
  markedBit s.read (inst2 s.p zero x) (inst2 s.a zero x) (inst2 s.e zero x)
    (inst2 s.m zero x) (inst2 s.b i x) (inst2 s.A i x) (inst2 s.A j x)
    (inst2 s.K i x) (inst2 s.B i x) (inst2 s.C i x) (inst2 s.D i x) (inst2 s.U i x)
    (inst2 s.K j x) (inst3 s.mark i j x) (inst3 s.mark j i x) (inst2 s.dim zero x)
    (inst2 s.cap zero x) (inst3 s.args i j x) (inst3 s.args j i x) u k

def screen (i j x k : PTm n) :=
  inst2 s.outside (fstT k) (pairT i (pairT j x)) * inst2 s.outside (sndT k) (pairT j (pairT i x))

ipra_subst frame [subst_shearFrame,subst_inst2]
ipra_subst degreeAt [subst_frameDegree,subst_inst2,subst_ap2]
ipra_subst backward [subst_reverseCodeIndex,subst_inst2,subst_inst3]
ipra_subst localTest [subst_markedBit,subst_inst2,subst_inst3]
ipra_subst screen [subst_inst2,subst_pairT,subst_fstT,subst_sndT]

def degree := s.degreeAt (var 0 : PTm 2) (var 1)

def rule : ArrowRule :=
  let i := fstT (var 2 : PTm 3)
  let j := fstT (sndT (var 2 : PTm 3))
  let x := sndT (sndT (var 2 : PTm 3))
  ⟨width (inst2 s.cap zero (sndT (sndT (var 1)))),
    s.backward i j x (var 0) (var 1), s.localTest i j x (var 0) (var 1) * s.screen i j x (var 1)⟩

theorem degree_at (i x : PTm n) : Γ ⊢[PRAAx] inst2 s.degree i x ≐ s.degreeAt i x := by
  ipra_eval! [degree,subst_degreeAt]

theorem width_at (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 s.rule.width zero (pairT i (pairT j x)) ≐ width (inst2 s.cap zero x) := by
  dsimp only [rule]
  ipra_eval! [subst_width,subst_inst2]

theorem move_at (i j x u k : PTm n) :
    Γ ⊢[PRAAx] inst3 s.rule.move u k (pairT i (pairT j x)) ≐ s.backward i j x u k := by
  dsimp only [rule]
  ipra_eval! [subst_backward]

theorem test_at (i j x u k : PTm n) :
    Γ ⊢[PRAAx] inst3 s.rule.test u k (pairT i (pairT j x)) ≐
      s.localTest i j x u k * s.screen i j x k := by
  dsimp only [rule]
  ipra_eval! [subst_localTest,subst_screen]

theorem screen_swap (i j x k : PTm n) :
    Γ ⊢[PRAAx] s.screen j i x (swap k) ≐ s.screen i j x k := by
  unfold screen swap
  ipra_rw [fst_pair _ _,snd_pair _ _] using [subst_inst2]
  exact LeanProofs.IPRA.mul_comm _ _

#print axioms degree_at
#print axioms width_at
#print axioms move_at
#print axioms test_at
#print axioms screen_swap

end MarkedList

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
