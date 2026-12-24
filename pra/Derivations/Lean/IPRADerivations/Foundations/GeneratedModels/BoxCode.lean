import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Core.MultiSums
import IPRADerivations.Core.SubstCommand

/-! # Encoding a rectangular table as a single word in row order -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open FiniteSetExponential (code_lt pair_lt pair_fst pair_snd ev_curry_of_lt)
open LeanProofs.IPRA.Probability.ProductPower (dg)

private def flatten (A : PTm 3) : PTm 2 :=
  inst3 A (quo (var 0) (fstT (var 1))) (rem (var 0) (fstT (var 1))) (sndT (var 1))

def boxCode {n : ℕ} (A : PTm 3) (N q b z : PTm n) :=
  FiniteSetExponential.code (flatten A) (N*q) b (pairT q z)

ipra_subst boxCode [FiniteSetExponential.code,subst_ap2,subst_pairT]

variable {m : ℕ} {Γ : List (Fm PTm m)}

private theorem flatten_at (A : PTm 3) (i z : PTm m) {j q : PTm m}
    (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] inst2 (flatten A) (i*q+j) (pairT q z) ≐ inst3 A i j z := by
  have hq := Common.pos_of_one_le (lt_of_le_of_lt (zero_le j) hj)
  simp only [inst2,flatten,subst_inst3,quo,rem,subst_ap2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst3 A
    ((congrAp2 quoF (.eqRefl _) (fst_pair q z)).eqTrans (pair_fst (i := i) hq hj))
    ((congrAp2 remF (.eqRefl _) (fst_pair q z)).eqTrans (pair_snd (i := i) hq hj))
    (snd_pair q z)

theorem boxCode_lt (A : PTm 3) (n q z : PTm m) {b : PTm m}
    (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] lt (boxCode A n q b z) (pw b (n*q)) :=
  code_lt (flatten A) hb (n*q) (pairT q z)

theorem boxCode_at (A : PTm 3) {n q z i j b : PTm m}
    (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) (hi : Γ ⊢[PRAAx] lt i n)
    (hj : Γ ⊢[PRAAx] lt j q) (h : Γ ⊢[PRAAx] lt (inst3 A i j z) b) :
    Γ ⊢[PRAAx] dg b (i*q+j) (boxCode A n q b z) ≐ inst3 A i j z := by
  have e := flatten_at A i z hj
  exact (ev_curry_of_lt (flatten A) hb (pair_lt hi hj)
    (lt_congr e.eqSymm (.eqRefl b) h)).eqTrans e

#print axioms subst_boxCode
#print axioms boxCode_lt
#print axioms boxCode_at

end LeanProofs.IPRA.Foundations.GeneratedModels
