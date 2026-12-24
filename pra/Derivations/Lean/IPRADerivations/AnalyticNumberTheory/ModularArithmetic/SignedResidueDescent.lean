import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedPowerDescent
import IPRADerivations.Core.EvalTactics

/-! # Descent for a shifted congruence on residue classes

A vector congruent to p^e times its translate modulo p^k vanishes
modulo p^k for positive e. Multiplication by a need not permute
the indices. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (power_descent)
open LeanProofs.IPRA.IntOrder (zabs zabs_congr subst_zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N e : PTm n}

private def step : PTm 2 := rem (fstT (var 1) * var 0) (sndT (var 1))

private theorem step_at (N a i : PTm n) :
    Γ ⊢[PRAAx] inst2 step i (pairT a N) ≐ rem (a*i) N := by
  ipra_eval [step,rem]

private theorem transfer (y : ZB) (x a i k : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (h : Γ ⊢[PRAAx] dvd (pw p k)
      (zabs (y.val i x - ZT.ofNat (pw p e)*y.val (rem (a*i) N) x))) :
    Γ ⊢[PRAAx] dvd (pw p k)
      (zabs (y.val i x - ZT.ofNat (p*pw p (pred e))*y.val (inst2 step i (pairT a N)) x)) := by
  have pe : Γ ⊢[PRAAx] pw p e ≐ pw p (pred e)*p :=
    (congrAp2 powF (Common.pos_of_one_le he) (.eqRefl p)).eqTrans (pw_succ _ _)
  refine dvd_congr (zabs_congr ?_) h
  ipra_lc 𝔞 (p*pw p (pred e)) * ZB.toZ_val_congr y (step_at (Γ := Γ) N a i) (.eqRefl x) -
    ZT.toZ Γ (y.val (rem (a*i) N) x) * natEq pe

theorem residue_descent (y : ZB) (x a k : PTm n)
    (hn : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le two p) (he : Γ ⊢[PRAAx] le one e)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      dvd (pw (Syn.shift p) (Syn.shift k)) (zabs (y.val (var 0) (Syn.shift x) -
        ZT.ofNat (pw (Syn.shift p) (Syn.shift e)) *
          y.val (rem (Syn.shift a * var 0) (Syn.shift N)) (Syn.shift x))))) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      dvd (pw (Syn.shift p) (Syn.shift k)) (zabs (y.val (var 0) (Syn.shift x)))) := by
  refine power_descent y step N x (pairT a N) k (pw p (pred e)) hp ?_ ?_
  · ipra_enter [_hi] with [hn] using [subst_pairT]
    ipra_rw [step_at] using [subst_lt]
    exact (div_mod_at (Common.pos_of_one_le hn)).andE₂
  · ipra_enter [hi] with [he] using [subst_pairT,pw,subst_ap2]
    exact transfer y _ _ _ _ he (h.allOpen.wk.impE hi)

#print axioms residue_descent

end LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation
