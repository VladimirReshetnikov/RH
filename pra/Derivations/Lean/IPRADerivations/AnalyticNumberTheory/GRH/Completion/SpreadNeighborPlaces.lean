import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborKernel

/-! One reverse label over all split places. A single bounded
integer recovers membership in every local kernel and transports
the witnesses of membership in the paired cyclic modules. The
inputs are raw rows at each place, with no primitivity promise. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPlaces

open_ipra
open SpreadNeighborLabels (slots code)
open SpreadNeighborTag (tag subst_tag)
open SpreadNeighborKernel (annihilates)
open SpreadNeighborScale (scale subst_scale)
open SpreadMassNeighbors (degree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def payload (p i x : PTm n) := pairT p (pairT i x)

def digits (v : PTm 2) : PTm 2 :=
  tag v (fstT (var 1)) (fstT (sndT (var 1))) (pairT (var 0) (sndT (sndT (var 1))))

def label (v : PTm 2) (p i f x : PTm n) := code (digits v) p i f (payload p i x)

def multiple (v u : PTm 2) (p i x z a : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift i)) ⟶
    rem (inst2 u (var 0) (Syn.shift z)) (Syn.shift p*Syn.shift p) ≐
      rem (Syn.shift a * inst2 v (var 0) (Syn.shift x)) (Syn.shift p*Syn.shift p))

ipra_subst payload
ipra_subst label [SpreadNeighborLabels.subst_code,subst_payload]
ipra_subst multiple [Syn.subst_shift,Syn.shift_subst]

theorem digits_at (v : PTm 2) (p i x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (digits v) j (payload p i x) ≐ tag v p i (pairT j x) := by
  ipra_eval [digits,payload,subst_tag]

theorem fits (v : PTm 2) (p i f x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] slots (digits v) p i f (payload p i x) := by
  ipra_enter [hj] with [hp] using [Fermat.subst_prime,subst_payload]
  ipra_rw [digits_at]
  exact SpreadNeighborTag.below _ _ _ _ hp

theorem below (v : PTm 2) (p i f x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] lt (label v p i f x) (degree p i f) :=
  SpreadNeighborLabels.fitting _ _ _ _ _ (fits v p i f x hp)

theorem read (v : PTm 2) (p i f x j : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hj : Γ ⊢[PRAAx] lt j f) :
    let b := SpreadMassNeighbors.localCount p i
    Γ ⊢[PRAAx] rem (quo (label v p i f x) (pw b j)) b ≐ tag v p i (pairT j x) :=
  (SpreadNeighborLabels.read _ _ _ _ _ _ (fits v p i f x hp) hj).eqTrans (digits_at v p i x j)

theorem at_place (v w : PTm 2) (p i f x y j : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (e : Γ ⊢[PRAAx] label v p i f x ≐ label w p i f y) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] tag v p i (pairT j x) ≐ tag w p i (pairT j y) :=
  (read v _ _ _ _ _ hp hj).eqSymm.eqTrans
    ((congrAp2 remF (congrAp2 quoF e (.eqRefl _)) (.eqRefl _)).eqTrans (read w _ _ _ _ _ hp hj))

theorem kernel (v w u : PTm 2) (p i f x y j z : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (e : Γ ⊢[PRAAx] label v p i f x ≐ label w p i f y) (hj : Γ ⊢[PRAAx] lt j f) :
    let a := annihilates v u p i (pairT j x) z
    let b := annihilates w u p i (pairT j y) z
    Γ ⊢[PRAAx] (a ⟶ b) ⋏ (b ⟶ a) :=
  SpreadNeighborKernel.same _ _ _ _ _ _ _ _ hp (at_place v w p i f x y j hp e hj)

theorem cyclic (v w u : PTm 2) (p i f x y j z a : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (e : Γ ⊢[PRAAx] label v p i f x ≐ label w p i f y) (hj : Γ ⊢[PRAAx] lt j f)
    (h : Γ ⊢[PRAAx] multiple v u p i (pairT j x) z a) :
    Γ ⊢[PRAAx] multiple w u p i (pairT j y) z (a*scale v w p i (pairT j x) (pairT j y)) := by
  have localEq := at_place v w p i f x y j hp e hj
  ipra_enter [ht] with [hp,localEq] using [Fermat.subst_prime,subst_tag,subst_scale]
  have r := SpreadNeighborScale.entry v w _ _ _ _ _ hp localEq ht
  have row := h.allOpen.wk.impE ht
  simp only [Syn.shift,subst_pairT] at row
  refine row.eqTrans ?_
  exact (rem_mul_congr (Common.pos_of_two_le (SpreadNeighborNormalize.two_square hp.andE₁))
    (.eqRefl (rem (Syn.shift a) (Syn.shift p * Syn.shift p))) r).eqTrans (congrAp2 remF (mul_assoc _ _ _).eqSymm (.eqRefl _))

#print axioms below
#print axioms kernel
#print axioms cyclic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPlaces
