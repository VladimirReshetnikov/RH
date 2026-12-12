import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveDifference

/-! The residue test as an integer Gram matrix. Two diagonal terms
measure the stabilizers. Each of the cross terms counts a zero
of the pairing in one orientation. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueGram

open_ipra
open SpreadPositiveGram (dot difference difference_dot expansion flip)
open SpreadResidueKernel (marker wave test range balance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matrix (D X Y : PTm 2) : ZB3 :=
  difference (family marker X) (family (wave D) Y)

def gain (N q R a b : PTm n) : PTm n :=
  pred q*(R*R*a+N*b) + R + R

def loss (q R c : PTm n) : PTm n := q*R*eqb zero c

theorem entry (D X Y : PTm 2) (N q R g h u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hg : Γ ⊢[PRAAx] lt (inst2 X g u) N) (hh : Γ ⊢[PRAAx] lt (inst2 X h u) N)
    (gy : Γ ⊢[PRAAx] range (wave D) N q (inst2 Y g u))
    (hy : Γ ⊢[PRAAx] range (wave D) N q (inst2 Y h u))
    (bal : Γ ⊢[PRAAx] balance D N q (inst2 Y g u) (inst2 Y h u)) :
    let B := matrix D X Y
    let z := pairT R (pairT q u)
    let a := eqb (inst2 X h u) (inst2 X g u)
    let b := eqb (inst2 Y h u) (inst2 Y g u)
    let c := inst2 D (inst2 X g u) (inst2 Y h u)
    let d := inst2 D (inst2 X h u) (inst2 Y g u)
    ZT.toZ Γ (dot B B (N*q) g h z z) =
      ZT.toZ Γ ⟨q*gain N q R a b, q*(loss q R c + loss q R d)⟩ := by
  have e := natEq ((Common.pos_of_one_le hq).eqTrans (succ_eq_add_one _))
  simp only [Q.mk_add,Q.mk_one,map_add,map_one] at e
  have p : Groth.ι (Q.mk Γ (pred q)) = Groth.ι (Q.mk Γ q)-1 := by rw [e]; ring
  dsimp only [matrix]
  rw [ZT.toZ_eq (difference_dot _ _ _ _ _ _ _)]
  simp only [expansion,ZT.toZ_sub,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]
  rw [axis X _ _ _ _ _ hq hg, dual D Y _ _ _ _ _ gy hy bal, mixed D X Y _ _ _ _ _ hq hg hy,
    flip (family (wave D) Y) (family marker X), mixed D X Y _ _ _ _ _ hq hh gy]
  simp only [gain,loss,test,ZT.toZ,Q.mk_add,Q.mk_mul,Q.mk_one,map_add,map_mul,map_one,p]
  ring

#print axioms entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueGram
