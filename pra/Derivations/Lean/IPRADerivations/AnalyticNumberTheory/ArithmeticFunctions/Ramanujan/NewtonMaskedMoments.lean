import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonAdjugateAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitMoments
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitOrthogonality

/-! # The unit adjugate as a multiplicative moment

The signed adjugate row is supported on units by construction. Its action
on f is a moment, so one nonzero pairing with an array y gives a unit
translate of f whose own moment against y is nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Analysis.RationalIntegralAdjugate (signedEntry)
open LeanProofs.IPRA.IntOrder (zabs zabs_congr)
open SignedUnitPermutation

variable {n : ℕ} {Γ : List (Fm PTm n)} {m : PTm n}

def weights : ZB := ZB.bundle (k := 1) (masked (var 1) (var 2) (var 0))

theorem weights_at (N e s : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (weights.val s (pairT N e)) (masked N e s) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 1) (masked (var 1) (var 2) (var 0)) s ![N,e]
  rw [subst_masked] at h
  exact h

private theorem off_weight (N e s : PTm n) (off : Γ ⊢[PRAAx] neg (gcd s N ≐ one)) :
    Γ ⊢[PRAAx] ZT.eq (weights.val s (pairT N e)) (ZT.ofNat zero) := by
  ipra_lc [masked] ZT.toZ_eq (weights_at (Γ := Γ) N e s) +
    ZT.toZ Γ (signedEntry (matrix N e) N one s) * natEq (eqb_of_ne off)

theorem weights_supported (N e : PTm n) : Γ ⊢[PRAAx] supported weights N (pairT N e) := by
  unfold supported
  ipra_enter [_hs,off] using [subst_pairT,↓Gcd.subst_gcd]
  exact off_weight _ _ _ off

private theorem weight_term (f : ZB) (N e x v s : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((ZB.dotBody (pull f) weights).val s (pairT (params N v x) (pairT N e)))
      ((actionBody f).val s (actionData N e v x)) := by
  have flip : Γ ⊢[PRAAx] rem (v*s) N ≐ rem (s*v) N := rem_of_eq (mul_comm v s)
  ipra_lc ZT.toZ_eq (ZB.dot_at (Γ := Γ) (pull f) weights (params N v x) (pairT N e) s) +
    ZT.toZ Γ (weights.val s (pairT N e)) *
      (ZT.toZ_eq (pull_at (Γ := Γ) f N v x s) + ZB.toZ_val_congr f flip (.eqRefl x)) +
    ZT.toZ Γ (f.val (rem (s*v) N) x) * ZT.toZ_eq (weights_at (Γ := Γ) N e s) -
    ZT.toZ_eq (action_at (Γ := Γ) f N e v x s)

theorem weight_action (f : ZB) (N e x v : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((moments f weights).val v (params N x (pairT N e))) (action f N e v x) := by
  apply ZT.derive
  rw [ZT.toZ_eq (moments_at _ _ _ _ _ _)]
  unfold moment ZB.dot action
  refine ZB.toZ_sum_congr _ _ _ _ _ ?_
  ipra_enter [_hs] using [subst_pairT,subst_params,subst_actionData]
  exact weight_term f _ _ _ _ _

theorem unit_moment_of_pairing (f y : ZB) (N e x z : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] neg (dvd m (zabs (pairing f weights y N x (pairT N e) z)))) :
    Γ ⊢[PRAAx] Fm.ex (lt (var 0) (Syn.shift N) ⋏ (gcd (var 0) (Syn.shift N) ≐ one) ⋏
      neg (dvd (Syn.shift m) (zabs ((moments f y).val (var 0) (Syn.shift (params N x z)))))) := by
  have eq := zabs_congr (ZT.toZ_eq (pairing_symm (Γ := Γ) f y weights N x z (pairT N e)))
  exact exists_unit_of_dot _ _ _ _ _ hm (.impI (h.wk.impE (dvd_congr eq.wk Prf.hyp0)))
    (weights_supported N e)

#print axioms weights_at
#print axioms weights_supported
#print axioms weight_action
#print axioms unit_moment_of_pairing

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
