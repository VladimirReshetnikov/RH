import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartBit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeyMasks
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedOrbitMinimum

/-! # Rows for the two listed masses

The outer address enumerates a prototype and a shear piece.
The inner address is a matrix code. Only chart hits contribute
to either side of the balance equation. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 26900

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (condVal subst_condVal condVal_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L x i r j : PTm n}

def massWidth (p a m : PTm n) := size (pieceModulus p a) m m

def massHeight (p a m L : PTm n) := (L * pieceLimit p a m) * massWidth p a m

def massData (p a m h L x : PTm n) :=
  pairT (pairT (pairT p a) (pairT m h)) (pairT L x)

def massGate (F G B : PTm 2) (p a m L x i r j : PTm n) :=
  chartBit F G B p a m L x (pieceResidue p a m (fstT r) j) i r j

ipra_subst massWidth [subst_size,subst_pieceModulus]
ipra_subst massHeight [subst_pieceLimit,subst_massWidth]
ipra_subst massData [subst_pairT]
ipra_subst massGate [subst_chartBit,subst_pieceResidue,subst_fstT]

private def massTemplate (F G B U : PTm 2) (source : Bool) : PTm 3 :=
  let b := fstT (var 2)
  let p := fstT (fstT b)
  let a := sndT (fstT b)
  let m := fstT (sndT b)
  let h := sndT (sndT b)
  let L := fstT (sndT (var 2))
  let x := sndT (sndT (var 2))
  let v := quo (var 0) (massWidth p a m)
  let j := rem (var 0) (massWidth p a m)
  let i := quo v (pieceLimit p a m)
  let r := rem v (pieceLimit p a m)
  let on := massGate F G B p a m L x i r j
  let code := if source then orbitMinimum (pieceModulus p a) m j else j
  condVal on (inst2 U (var 1) (keyArgs p a m h (fstT r) code L x zero)) zero

def massRow (F G B H : PTm 2) (source : Bool) : PTm 3 :=
  massTemplate F G B (if source then sourceMask H else targetMask H) source

theorem massGate_on
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x (pieceResidue p a m (fstT r) j) i r j) :
    Γ ⊢[PRAAx] massGate F G B p a m L x i r j ≐ one :=
  (chartBit_iff _ _ _ _ _ _ _ _ _ _ _ _).iffMpr hit

private theorem read_target (F G B U : PTm 2) (p a m h L x y k : PTm n) :
    let v := quo y (massWidth p a m)
    let j := rem y (massWidth p a m)
    let r := rem v (pieceLimit p a m)
    let i := quo v (pieceLimit p a m)
    Γ ⊢[PRAAx] inst3 (massTemplate F G B U false) y k (massData p a m h L x) ≐
      condVal (massGate F G B p a m L x i r j)
        (inst2 U k (keyArgs p a m h (fstT r) j L x zero)) zero := by
  dsimp only
  ipra_eval! [massTemplate,massData,subst_condVal,subst_inst2,subst_keyArgs,subst_fstT,
    subst_massGate,subst_pieceLimit,subst_massWidth,subst_ap2]

theorem massRow_target (F G B H : PTm 2) (p a m h L x v j k : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (massWidth p a m)) :
    let r := rem v (pieceLimit p a m)
    let i := quo v (pieceLimit p a m)
    Γ ⊢[PRAAx] inst3 (massRow F G B H false) (v * massWidth p a m + j) k (massData p a m h L x) ≐
      condVal (massGate F G B p a m L x i r j)
        (inst2 (targetMask H) k (keyArgs p a m h (fstT r) j L x zero)) zero := by
  dsimp only
  have e := div_mod_unique_at (Common.pos_of_one_le (le_trans (Common.one_le_succ j) hj))
    (congrAdd (mul_comm v _) (.eqRefl j)) hj
  have row := read_target (Γ := Γ) F G B (targetMask H) p a m h L x (v * massWidth p a m + j) k
  dsimp only at row
  ipra_rw* [e.andE₁,e.andE₂] at row using [subst_condVal,subst_inst2,subst_keyArgs,
    subst_fstT,subst_massGate,subst_ap2]
  exact row

private theorem read_source (F G B U : PTm 2) (p a m h L x y k : PTm n) :
    let v := quo y (massWidth p a m)
    let j := rem y (massWidth p a m)
    let r := rem v (pieceLimit p a m)
    let i := quo v (pieceLimit p a m)
    Γ ⊢[PRAAx] inst3 (massTemplate F G B U true) y k (massData p a m h L x) ≐
      condVal (massGate F G B p a m L x i r j)
        (inst2 U k (keyArgs p a m h (fstT r) (orbitMinimum (pieceModulus p a) m j) L x zero)) zero := by
  dsimp only
  ipra_eval! [massTemplate,massData,subst_condVal,subst_inst2,subst_keyArgs,subst_fstT,
    subst_massGate,subst_pieceLimit,subst_massWidth,subst_ap2,subst_orbitMinimum,subst_pieceModulus]

theorem massRow_source (F G B H : PTm 2) (p a m h L x v j k : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (massWidth p a m)) :
    let r := rem v (pieceLimit p a m)
    let i := quo v (pieceLimit p a m)
    Γ ⊢[PRAAx] inst3 (massRow F G B H true) (v * massWidth p a m + j) k (massData p a m h L x) ≐
      condVal (massGate F G B p a m L x i r j)
        (inst2 (sourceMask H) k (keyArgs p a m h (fstT r) (orbitMinimum (pieceModulus p a) m j) L x zero)) zero := by
  dsimp only
  have e := div_mod_unique_at (Common.pos_of_one_le (le_trans (Common.one_le_succ j) hj))
    (congrAdd (mul_comm v _) (.eqRefl j)) hj
  have row := read_source (Γ := Γ) F G B (sourceMask H) p a m h L x (v * massWidth p a m + j) k
  dsimp only at row
  ipra_rw* [e.andE₁,e.andE₂] at row using [subst_condVal,subst_inst2,subst_keyArgs,
    subst_fstT,subst_massGate,subst_ap2,subst_orbitMinimum]
  exact row

#print axioms massGate_on
#print axioms massRow_target
#print axioms massRow_source

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
