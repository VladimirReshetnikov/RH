import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadDualVolume
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.SumTactics
import IPRADerivations.DiophantineNumberTheory.ThueGrid

/-! Triangular recovery of the probe digits. Write c_j for
w₀ X^j v and list the digits in reverse order. Evaluation of
the added covector on X^j v has coefficients c_(L−i+j).
For i>j these vanish, and the diagonal coefficient is c_L. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.ThueGrid (rem_cancel)
open PowerResidue (res_unique)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def args (L j z x : PTm n) := pairT (pairT L j) (pairT z x)

def body (c b : PTm 2) : PTm 2 :=
  let d := fstT (var 1)
  let y := sndT (var 1)
  inst2 c (monus (fstT d) (var 0)+sndT d) (fstT y) * inst2 b (var 0) (sndT y)

def probeSum (c b : PTm 2) (L j z x t : PTm n) :=
  ap2 (sumF (body c b)) t (args L j z x)

def vanishes (c : PTm 2) (L z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ inst2 c (var 0) (Syn.shift z) ≐ zero)

ipra_subst args
ipra_subst probeSum
ipra_subst vanishes [Syn.subst_shift,Syn.shift_subst]

theorem body_at (c b : PTm 2) (L j z x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (body c b) i (args L j z x) ≐ inst2 c (monus L i+j) z * inst2 b i x := by
  unfold args
  ipra_eval [body]
  refine congrMul (congrInst2 c ?_ ?_) (congrInst2 b (.eqRefl _) ?_) <;> ipra_pair_simp

theorem zero_at (c : PTm 2) (L z i : PTm n) (h : Γ ⊢[PRAAx] vanishes c L z)
    (hi : Γ ⊢[PRAAx] lt i L) : Γ ⊢[PRAAx] inst2 c i z ≐ zero := by
  ipra_elim h at i with [hi] using [vanishes]

theorem last (c b : PTm 2) (L j z x : PTm n)
    (hj : Γ ⊢[PRAAx] le j L) (h : Γ ⊢[PRAAx] vanishes c L z) :
    Γ ⊢[PRAAx] probeSum c b L j z x (succ L) ≐
      probeSum c b L j z x j + inst2 c L z * inst2 b j x := by
  have cut : Γ ⊢[PRAAx] probeSum c b L j z x (succ L) ≐ probeSum c b L j z x (succ j) := by
    unfold probeSum
    ipra_sum_cut from (Order.succ_le_succ hj) [hi] with [hj,h] using [subst_args,subst_vanishes]
    ipra_scope i sh Δ shifting [L,j]
    have fit : Δ ⊢[PRAAx] le (succ j'+i) L' := by
      have width := eq_add_of_le (Order.succ_le_succ hj)
      exact Order.le_of_lt_succ (le_congr (add_succ _ _) width.eqSymm (add_le_add_left _ hi))
    have lt' : Δ ⊢[PRAAx] lt (monus L' (succ j'+i)+j') L' := by
      ipra_le! with [eq_add_of_le fit]
    have hz := zero_at _ _ _ _ h lt'
    exact (body_at _ _ _ _ _ _ _).eqTrans ((congrMul hz (.eqRefl _)).eqTrans (zero_mul _))
  have diag := (add_comm (Γ := Γ) (monus L j) j).eqTrans (eq_add_of_le hj).eqSymm
  exact cut.eqTrans ((sum_succ' _ _ _).eqTrans (congrAdd (.eqRefl _) ((body_at _ _ _ _ _ _ _).eqTrans
    (congrMul (congrInst2 c diag (.eqRefl _)) (.eqRefl _)))))

theorem digit (p d a b x y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] gcd d p ≐ one)
    (ha : Γ ⊢[PRAAx] lt a p) (hb : Γ ⊢[PRAAx] lt b p)
    (hxy : Γ ⊢[PRAAx] x ≐ y)
    (h : Γ ⊢[PRAAx] rem (x+d*a) p ≐ rem (y+d*b) p) : Γ ⊢[PRAAx] a ≐ b := by
  have e := rem_cancel (Common.pos_of_two_le hp) (h.eqTrans
    (congrAp2 remF (congrAdd hxy.eqSymm (.eqRefl _)) (.eqRefl _)))
  exact (res_unique hp hd ha e).eqTrans (res_unique hp hd hb (.eqRefl _)).eqSymm

#print axioms last
#print axioms digit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
