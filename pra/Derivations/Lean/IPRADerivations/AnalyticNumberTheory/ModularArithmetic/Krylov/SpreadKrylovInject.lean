import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovEvaluate

/-! Injection of a covector with fixed evaluations and L+1
arbitrary residue digits into a single covector. The test
vectors and probe rows need only have the indicated pairings.
Recovery of the original covector is coordinatewise modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.ThueGrid (rem_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def equalMod (w : PTm 2) (p N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rem (inst2 w (var 0) (Syn.shift x)) (Syn.shift p) ≐
    rem (inst2 w (var 0) (Syn.shift y)) (Syn.shift p))

def test (w A b v c : PTm 2) (p N L z x y j : PTm n) :=
  lt (inst2 b j x) p ⋏ lt (inst2 b j y) p ⋏
    rowValues A v c p N L j z (succ L) ⋏
    rem (dot w v N x (pairT j z)) p ≐ rem (dot w v N y (pairT j z)) p

def fibre (w A b v c : PTm 2) (p N L z x y : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift L)) ⟶
    test w A b v c (Syn.shift p) (Syn.shift N) (Syn.shift L)
      (Syn.shift z) (Syn.shift x) (Syn.shift y) (var 0))

ipra_subst equalMod [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]
ipra_subst test
ipra_subst fibre [Syn.subst_shift,Syn.shift_subst]

theorem pairing (w v : PTm 2) (p N x y u : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] equalMod w p N x y) :
    Γ ⊢[PRAAx] rem (dot w v N x u) p ≐ rem (dot w v N y u) p := by
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
  ipra_enter [hi] with [hp]
  ipra_rw [mixed_at,mixed_at]
  exact rem_mul_congr (Common.pos_of_two_le hp) (h.allOpen.wk.impE hi) (.eqRefl _)

theorem observe (w A b v c : PTm 2) (p N L z x y j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] test w A b v c p N L z x y j)
    (e : Γ ⊢[PRAAx] equalMod (shiftRow w A b) p N (state (succ L) z x) (state (succ L) z y)) :
    Γ ⊢[PRAAx] scan c b p L z x y j := by
  unfold test at h
  ipra_rcases h as ⟨hx,hy,rows,same⟩
  have he := pairing _ v _ _ _ _ (pairT j z) hp e
  have ex := evaluate w A b v c p N L j z x _ hp rows
  have ey := evaluate w A b v c p N L j z y _ hp rows
  have pos := Common.pos_of_two_le hp
  exact .andI hx (.andI hy (rem_cancel pos
    ((ex.eqSymm.eqTrans (he.eqTrans ey)).eqTrans (rem_add_congr pos same.eqSymm (.eqRefl _)))))

theorem undo (w A b : PTm 2) (p N M z x y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] agrees b x y M)
    (e : Γ ⊢[PRAAx] equalMod (shiftRow w A b) p N (state M z x) (state M z y)) :
    Γ ⊢[PRAAx] equalMod w p N x y := by
  unfold equalMod
  ipra_enter [hi] with [hp,h] using [subst_agrees]
  ipra_scope i sh Δ shifting [M,z,x,y]
  have same : Δ ⊢[PRAAx] ap2 (sumF (increment A b)) M' (state i z' x') ≐
      ap2 (sumF (increment A b)) M' (state i z' y') := by
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [ht] using [subst_state]
    exact (increment_at _ _ _ _ _ _).eqTrans ((congrMul (.eqRefl _) (h.allOpen.wk.impE ht)).eqTrans
      (increment_at _ _ _ _ _ _).eqSymm)
  have r := e.allOpen.wk.impE hi
  simp only [Syn.shift,subst_state] at r
  refine rem_cancel (Common.pos_of_two_le hp) (c := ap2 (sumF (increment A b)) M' (state i z' y')) ?_
  exact (congrAp2 remF ((add_comm _ _).eqTrans ((congrAdd (.eqRefl _) same.eqSymm).eqTrans
    (shift_at _ _ _ _ _ _ _).eqSymm)) (.eqRefl _)).eqTrans
      (r.eqTrans (congrAp2 remF ((shift_at _ _ _ _ _ _ _).eqTrans (add_comm _ _)) (.eqRefl _)))

theorem inject (w A b v c : PTm 2) (p N L z x y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] gcd (inst2 c L z) p ≐ one)
    (hz : Γ ⊢[PRAAx] vanishes c L z)
    (h : Γ ⊢[PRAAx] fibre w A b v c p N L z x y)
    (e : Γ ⊢[PRAAx] equalMod (shiftRow w A b) p N (state (succ L) z x) (state (succ L) z y)) :
    Γ ⊢[PRAAx] agrees b x y (succ L) ⋏ equalMod w p N x y := by
  have obs : Γ ⊢[PRAAx] matchesAll c b p L z x y := by
    unfold matchesAll
    ipra_enter [hj] with [hp,e] using [subst_scan,subst_equalMod,subst_state]
    exact observe _ _ _ _ _ _ _ _ _ _ _ _ hp (h.allOpen.wk.impE hj) e
  have digits := recover _ _ _ _ _ _ _ hp hd hz obs
  exact .andI digits (undo _ _ _ _ _ _ _ _ _ hp digits e)

#print axioms inject

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
