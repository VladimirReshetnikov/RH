import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveFrobenius

/-! # Low powers of the primitive residue

For a prime `q` with primitive residue `g = primitiveSeed q`, the powers
`g^j` with `2 ≤ j < q` differ from `g` modulo `q` (`primitive_power_ne`):
cancelling the unit `g` turns `g^j ≡ g` into `g^(j−1) ≡ 1`, which the order
`q − 1` of `g` excludes. `primitive_frobenius_ne` is the same statement for
the exponents `jq`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra exports
open Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_mul_congr2)
open LeanProofs.IPRA.AnalyticNumberTheory.OrderProduct (rem_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The powers `g^j`, `2 ≤ j < q`, of the primitive residue differ from `g` modulo `q`. -/
theorem primitive_power_ne (q j : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (hj : Γ ⊢[PRAAx] le two j) (hjq : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] neg (rem (pw (primitiveSeed q) j) q ≐ rem (primitiveSeed q) q) := by
  let g := primitiveSeed q
  have hM := prime_eq_succ_pred hq
  have unit := (primitive_seed_unit q hq).andE₂
  have j1 := Common.pos_of_one_le (le_trans Common.one_le_two hj)
  have split : Γ ⊢[PRAAx] pw g j ≐ pw g (pred j) * g :=
    (congrAp2 powF j1 (.eqRefl g)).eqTrans (pw_succ g (pred j))
  let g' := pw g (monus q two)
  have predq : Γ ⊢[PRAAx] pred q ≐ succ (monus q two) :=
    (congrPred (prime_eq_succ_succ hq)).eqTrans (pred_succ _)
  have inv : Γ ⊢[PRAAx] rem (g * g') q ≐ rem one q :=
    (congrAp2 remF ((mul_comm _ _).eqTrans ((pw_succ g (monus q two)).eqSymm.eqTrans
      (congrAp2 powF predq.eqSymm (.eqRefl g)))) (.eqRefl _)).eqTrans (RSA.fermat_unit_at hq unit)
  have one_small : Γ ⊢[PRAAx] rem one q ≐ one := Euler.rem_small hq.andE₁ hq.andE₁
  have live : Γ ⊢[PRAAx] lt (pred j) (pred (pw q one)) :=
    lt_congr (.eqRefl _) (congrPred (pw_one q).eqSymm)
      (Common.le_of_lt_succ (lt_congr j1 hM hjq))
  have nz : Γ ⊢[PRAAx] neg (pred j ≐ zero) :=
    .impI (le_lt_absurd _ (le_refl one) (le_congr (.eqRefl _) (j1.wk.eqTrans (congrSucc Prf.hyp0)) hj.wk))
  have order := (primitive_seed q hq).andE₂
  ipra_specialize order at (pred j) as miss with [live,nz] using [subst_primitiveSeed,pw]
  refine .impI ?_
  have H : ((rem (pw (primitiveSeed q) j) q ≐ rem (primitiveSeed q) q) :: Γ) ⊢[PRAAx]
      rem (pw g j) q ≐ rem g q := Prf.hyp0
  have H2 : _ ⊢[PRAAx] rem (pw g (pred j) * g * g') q ≐ rem (g * g') q :=
    rem_mul_congr2 hM.wk ((congrAp2 remF split.wk.eqSymm (.eqRefl _)).eqTrans H) (.eqRefl _)
  have H3 : _ ⊢[PRAAx] rem (pw g (pred j) * (g * g')) q ≐ rem one q :=
    (congrAp2 remF (mul_assoc _ _ _).eqSymm (.eqRefl _)).eqTrans (H2.eqTrans inv.wk)
  have H4 := rem_cancel hM.wk H3 inv.wk
  exact miss.wk.impE (H4.eqTrans one_small.wk)

#print axioms primitive_power_ne

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
