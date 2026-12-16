import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairSelection

/-! # Separating verification of pair estimates from location of a row

Verification checks each record at its own four indices. Locating a
record then requires only the index equalities, independently of the
metric and of both matrix values. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def verified (p : PairData) (X : PTm 2) (H s J P t x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let i := inst2 p.out (var 0) (Syn.shift x)
    let j := inst2 p.piece (var 0) (Syn.shift x)
    let k := inst2 p.left (var 0) (Syn.shift x)
    let m := inst2 p.right (var 0) (Syn.shift x)
    let a := pairT i (Syn.shift y)
    p.matchesPair (Syn.shift H) (inst2 X k a) (inst2 X m a)
      (Syn.shift s) (Syn.shift P) (Syn.shift t) (Syn.shift J) (Syn.shift x) i j k m (var 0))

def located (p : PairData) (J x i j k m : PTm n) :=
  Fm.ex (lt (var 0) (Syn.shift J) ⋏
    inst2 p.out (var 0) (Syn.shift x) ≐ Syn.shift i ⋏
    inst2 p.piece (var 0) (Syn.shift x) ≐ Syn.shift j ⋏
    inst2 p.left (var 0) (Syn.shift x) ≐ Syn.shift k ⋏
    inst2 p.right (var 0) (Syn.shift x) ≐ Syn.shift m)

ipra_subst verified [Syn.shift_subst,Syn.subst_shift,subst_matchesPair]
ipra_subst located [Syn.shift_subst,Syn.subst_shift]

theorem verified_at {p : PairData} {X : PTm 2} {H s J P t x y w : PTm n}
    (h : Γ ⊢[PRAAx] p.verified X H s J P t x y) (hw : Γ ⊢[PRAAx] lt w J) :
    let i := inst2 p.out w x
    let j := inst2 p.piece w x
    let k := inst2 p.left w x
    let m := inst2 p.right w x
    Γ ⊢[PRAAx] p.matchesPair H (inst2 X k (pairT i y)) (inst2 X m (pairT i y)) s P t J x i j k m w := by
  intro i j k m
  ipra_elim h at w with [hw] using [verified,subst_matchesPair,subst_inst2]

#print axioms verified_at

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData
