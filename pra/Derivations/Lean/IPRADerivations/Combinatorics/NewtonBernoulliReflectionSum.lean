import IPRADerivations.Combinatorics.NewtonBernoulliReflectionTerms
import IPRADerivations.Core.SumReflect

/-! # Reversing an arithmetic progression of powers

Keep the total length m fixed and grow the number of paired terms.
Each Taylor remainder has the same factor (mN)². -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Foundations
open BinomialLinear (sign subst_sign)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N a j m : PTm n}

private def reflectionBody : ZT 5 := reflectionTail (var 1) (var 2) (var 3) (var 4) (var 0)
def reflectionSum (N k a m j : PTm n) := SignedParameterSum.sum reflectionBody N k a m j
ipra_subst reflectionSum [SignedParameterSum.subst_sum]

theorem reflectionSum_zero (N k a m : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (reflectionSum N k a m zero) (ZT.ofNat zero) :=
  SignedParameterSum.initial _ _ _ _ _

theorem reflectionSum_succ (N k a m j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (reflectionSum N k a m (succ j))
      (reflectionSum N k a m j + reflectionTail N k a m j) := by
  simpa only [reflectionSum,reflectionBody,subst_reflectionTail,Syn.subst_var,Matrix.cons_val] using
    SignedParameterSum.step (Γ := Γ) reflectionBody N k a m j

private def back (N k a m j : PTm n) :=
  ap2 (sumF (rflBody powerBody)) j (pairT m (parameters zero N k (monus N a)))
ipra_subst back [subst_parameters]

private theorem back_succ (N k a m j : PTm n) :
    Γ ⊢[PRAAx] back N k a m (succ j) ≐ back N k a m j +
      pw (monus N a + monus m (succ j)*N) k := by
  unfold back
  refine (sum_succ' _ _ _).eqTrans (congrAdd (.eqRefl _) ?_)
  rw [inst2_rflBody]
  exact (congrInst2 powerBody (congrMonus (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)).eqTrans
    (power_at _ _ _ _)

private def reflected (N k a m j : PTm n) :=
  sign (succ k) * ZT.ofNat (powerSum N (succ k) a j) +
  sign k * ZT.ofNat (succ k * (m*N) * powerSum N k a j) +
  ZT.ofNat ((m*N)*(m*N)) * reflectionSum N k a m j

ipra_subst reflected [subst_sign,subst_powerSum,subst_reflectionSum]

private theorem add_pair (k : PTm n) (ha : Γ ⊢[PRAAx] le a N) (hj : Γ ⊢[PRAAx] lt j m)
    (ih : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (back N (succ k) a m j)) (reflected N k a m j)) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (back N (succ k) a m (succ j))) (reflected N k a m (succ j)) := by
  ipra_lc [reflected] ZT.toZ_eq ih + ZT.toZ_eq (reflection_term k ha hj) +
    natEq (back_succ (Γ := Γ) N (succ k) a m j) -
    ZT.toZ Γ (sign (succ k)) * natEq (powerSum_succ (Γ := Γ) N (succ k) a j) -
    ZT.toZ Γ (sign k) * 𝔞 (succ k * (m*N)) * natEq (powerSum_succ (Γ := Γ) N k a j) -
    𝔞 ((m*N)*(m*N)) * ZT.toZ_eq (reflectionSum_succ (Γ := Γ) N k a m j)

private theorem paired (k : PTm n) (ha : Γ ⊢[PRAAx] le a N) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (back N (succ k) a m j)) (reflected N k a m j) := by
  ipra_induct_upto j using [subst_back,subst_reflected]
  · have e : Γ ⊢[PRAAx] back N (succ k) a m zero ≐ zero := sum_zero _ _
    ipra_lc [reflected] natEq e -
      ZT.toZ Γ (sign (succ k)) * natEq (powerSum_zero (Γ := Γ) N (succ k) a) -
      ZT.toZ Γ (sign k) * 𝔞 (succ k * (m*N)) * natEq (powerSum_zero (Γ := Γ) N k a) -
      𝔞 ((m*N)*(m*N)) * ZT.toZ_eq (reflectionSum_zero (Γ := Γ) N k a m)
  ipra_step [ih,hi] with [ha,hj] using [subst_back,subst_reflected]
  exact add_pair _ ha (lt_of_lt_of_le hi hj) ih

theorem powerSum_reflect (k m : PTm n) {N a : PTm n} (ha : Γ ⊢[PRAAx] le a N) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (powerSum N (succ k) (monus N a) m))
      (sign (succ k) * ZT.ofNat (powerSum N (succ k) a m) +
        sign k * ZT.ofNat (succ k * (m*N) * powerSum N k a m) +
        ZT.ofNat ((m*N)*(m*N)) * reflectionSum N k a m m) := by
  have h : Γ ⊢[PRAAx] powerSum N (succ k) (monus N a) m ≐ back N (succ k) a m m :=
    sum_reflect _ _ _
  change Γ ⊢[PRAAx] ZT.eq _ (reflected N k a m m)
  ipra_lc natEq h + ZT.toZ_eq (paired k ha (le_refl m))

#print axioms reflectionSum_zero
#print axioms reflectionSum_succ
#print axioms powerSum_reflect

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
