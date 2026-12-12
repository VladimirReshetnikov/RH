import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborScale
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModArith
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.Core.SumLemmas

/-! Equality of the reverse labels determines the kernel as an
actual finite congruence, including the zero and imprimitive
cases. The scalar in the comparison is fixed over all coordinates,
so it transports the whole pairing. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKernel

open_ipra
open SpreadNeighborTag (tag subst_tag)
open SpreadNeighborScale (scale subst_scale)
open SpreadNeighborNormalize (two_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body (v u : PTm 2) : PTm 2 :=
  inst2 v (var 0) (fstT (var 1)) * inst2 u (var 0) (sndT (var 1))

def scaled (m : PTm 2) : PTm 2 := fstT (var 1)*inst2 m (var 0) (sndT (var 1))

def dot (v u : PTm 2) (i x z : PTm n) := ap2 (sumF (body v u)) (succ i) (pairT x z)

def annihilates (v u : PTm 2) (p i x z : PTm n) := rem (dot v u i x z) (p*p) ≐ zero

ipra_subst dot
ipra_subst annihilates [subst_dot]

theorem body_at (v u : PTm 2) (t x z : PTm n) :
    Γ ⊢[PRAAx] inst2 (body v u) t (pairT x z) ≐ inst2 v t x * inst2 u t z := by
  ipra_eval [body]
  exact congrMul (congrInst2 v (.eqRefl _) (fst_pair x z)) (congrInst2 u (.eqRefl _) (snd_pair x z))

theorem scaled_at (m : PTm 2) (t c y : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaled m) t (pairT c y) ≐ c * inst2 m t y := by
  ipra_eval [scaled]
  exact congrMul (.eqRefl _) (congrInst2 m (.eqRefl _) (snd_pair c y))

theorem scaled_sum (w u : PTm 2) (i c y z : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (scaled (body w u))) (succ i) (pairT c (pairT y z)) ≐ c * dot w u i y z := by
  apply sum_scale_bounded
  ipra_enter [ht]
  exact scaled_at _ _ _ _

theorem dot_scale (v w u : PTm 2) (p i x y z : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (e : Γ ⊢[PRAAx] tag v p i x ≐ tag w p i y) :
    Γ ⊢[PRAAx] rem (dot v u i x z) (p*p) ≐
      rem (scale v w p i x y * dot w u i y z) (p*p) := by
  let c := scale v w p i x y
  have pos := Common.pos_of_two_le (two_square hp.andE₁)
  refine .eqTrans ?_ (congrAp2 remF (scaled_sum w u i c y z) (.eqRefl _))
  refine rem_sum_congr _ _ _ _ _ pos ?_
  unfold c
  ipra_enter [ht] with [hp,e] using [Fermat.subst_prime,subst_tag,subst_scale]
  ipra_rw [scaled_at,body_at v u,body_at w u]
  exact (rem_mul_congr (Common.pos_of_two_le (two_square hp.andE₁))
    (SpreadNeighborScale.entry v w _ _ _ _ _ hp e ht) (.eqRefl _)).eqTrans
      (congrAp2 remF (mul_assoc _ _ _) (.eqRefl _))

theorem transport (v w u : PTm 2) (p i x y z : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (e : Γ ⊢[PRAAx] tag v p i x ≐ tag w p i y) (h : Γ ⊢[PRAAx] annihilates w u p i y z) :
    Γ ⊢[PRAAx] annihilates v u p i x z := by
  refine (dot_scale v w u p i x y z hp e).eqTrans ?_
  refine (Euler.rem_mul_rem (two_square hp.andE₁) _ _).eqSymm.eqTrans ?_
  unfold annihilates at h
  ipra_rw [h,mul_zero,rem_zero]

theorem same (v w u : PTm 2) (p i x y z : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (e : Γ ⊢[PRAAx] tag v p i x ≐ tag w p i y) :
    Γ ⊢[PRAAx] (annihilates v u p i x z ⟶ annihilates w u p i y z) ⋏
      (annihilates w u p i y z ⟶ annihilates v u p i x z) :=
  .andI (.impI (transport _ _ _ _ _ _ _ _ hp.wk e.eqSymm.wk Prf.hyp0))
    (.impI (transport _ _ _ _ _ _ _ _ hp.wk e.wk Prf.hyp0))

#print axioms dot_scale
#print axioms same

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKernel
