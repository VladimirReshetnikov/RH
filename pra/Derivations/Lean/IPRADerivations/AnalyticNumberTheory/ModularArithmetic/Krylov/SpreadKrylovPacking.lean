import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovInject
import IPRADerivations.Foundations.ConstantRadixPacking
import IPRADerivations.Foundations.RadixUniqueness

/-! Pack the displaced covector into one integer below p^N.
The index for the inputs is split into a fibre label and
a block of L+1 arbitrary digits. No lift of the output vector
is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_digit packed_lt subst_packed)
open SourceCoefficientReductionRadix (eq_of_digits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reduced (f : PTm 2) : PTm 2 := rem (inst2 f (var 0) (sndT (var 1))) (fstT (var 1))

def word (f : PTm 2) (p N x : PTm n) := packed (reduced f) N (pairT p x) p

ipra_subst word

theorem reduced_at (f : PTm 2) (p x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (reduced f) j (pairT p x) ≐ rem (inst2 f j x) p := by
  ipra_eval [reduced]
  exact congrAp2 remF (congrInst2 _ (.eqRefl _) (snd_pair _ _)) (.eqRefl _)

theorem small (f : PTm 2) (p N x : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      lt (inst2 (reduced f) (var 0) (Syn.shift (pairT p x))) (Syn.shift p)) := by
  ipra_enter [_hi] with [hp]
  exact lt_congr (reduced_at _ _ _ _).eqSymm (.eqRefl _) (Euler.rem_lt hp _)

theorem below (f : PTm 2) (p N x : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (word f p N x) (pw p N) :=
  packed_lt _ _ _ _ (small f p N x hp)

theorem read_word (f : PTm 2) (p N x j : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rem (quo (word f p N x) (pw p j)) p ≐ rem (inst2 f j x) p :=
  (packed_digit _ _ _ _ _ (small f p N x hp) hj).eqTrans (reduced_at _ _ _ _)

theorem same_word (f : PTm 2) (p N x y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] word f p N x ≐ word f p N y) :
    Γ ⊢[PRAAx] equalMod f p N x y := by
  unfold equalMod
  ipra_enter [hj] with [hp,e] using [subst_word]
  refine (read_word _ _ _ _ _ hp hj).eqSymm.eqTrans (Prf.eqTrans ?_ (read_word _ _ _ _ _ hp hj))
  exact congrAp2 remF (congrAp2 quoF e (.eqRefl _)) (.eqRefl _)

def digits : PTm 2 := rem (quo (fstT (sndT (var 1))) (pw (fstT (var 1)) (var 0))) (fstT (var 1))

theorem digits_at (p x u j : PTm n) :
    Γ ⊢[PRAAx] inst2 digits j (pairT p (pairT x u)) ≐ rem (quo x (pw p j)) p := by
  ipra_eval [digits]

theorem unique (p M x y u v : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] lt x (pw p M)) (hy : Γ ⊢[PRAAx] lt y (pw p M))
    (h : Γ ⊢[PRAAx] agrees digits (pairT p (pairT x u)) (pairT p (pairT y v)) M) :
    Γ ⊢[PRAAx] x ≐ y := by
  refine eq_of_digits _ _ _ _ (le_trans Common.one_le_two hp) hx hy ?_
  have a := h.allOpen.wk.impE (Prf.hyp0)
  simp only [Syn.shift,subst_pairT] at a
  exact (digits_at _ _ _ _).eqSymm.eqTrans (a.eqTrans (digits_at _ _ _ _))

#print axioms same_word
#print axioms unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
