import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPascalFrobenius

/-! # Geometric sums of prime-power length modulo p

The congruence for length p propagates to every p^e by splitting
the sum into p equal blocks. This gives control of the geometric factor
before multiplication by I−U.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalCyclicAction (power subst_power power_zero power_add power_mul power_integral
  orbitSum subst_orbitSum orbit_stride orbit_integral difference_integral subst_difference)
open RationalMatrixAlgebra
open RationalPascal (row eval_power eval_ones orbit_one)

local notation "δ" => RationalCyclicAction.difference

variable {n : ℕ} {Γ : List (Fm PTm n)} {U m p s : PTm n}

def prefixAt (p m : PTm n) :=
  let q := Syn.shift p
  let k := Syn.shift m
  Fm.all (integralRect q (var 0) k k ⟶
    sameMod q (orbitSum (var 0) k q) (power (δ (var 0) k) k (pred q)) k k)

ipra_subst prefixAt [subst_integralRect,subst_sameMod,subst_orbitSum,subst_power,
  subst_difference,RationalMatrixAlgebra.subst_up_shift]

theorem prefix_apply (f : Γ ⊢[PRAAx] prefixAt p m) (u : Γ ⊢[PRAAx] integralRect p U m m) :
    Γ ⊢[PRAAx] sameMod p (orbitSum U m p) (power (δ U m) m (pred p)) m m := by
  ipra_elim f at U with [u] using [prefixAt,subst_integralRect,subst_sameMod,subst_orbitSum,
    subst_power,subst_difference]

theorem prefix_frobenius (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] prefixAt p m) :
    Γ ⊢[PRAAx] frobeniusAt p m := by
  unfold frobeniusAt
  ipra_enter [u] with [hp,f] using [subst_prime,subst_prefixAt,subst_integralRect,
    subst_sameMod,subst_power,subst_difference]
  exact frobenius_from_prefix hp u (Common.pos_of_two_le hp.andE₁)
    (reverse_difference hp (prefix_apply f u))

theorem checked_prefix {k : ℕ} (m : PTm n) (hp : Γ ⊢[PRAAx] prime (num (k+1)))
    (check : row (k+1) k = List.replicate (k+1) 1) :
    Γ ⊢[PRAAx] prefixAt (num (k+1)) m := by
  unfold prefixAt
  ipra_enter [u] with [hp] using [subst_prime,subst_integralRect,subst_sameMod,subst_power,
    subst_difference,subst_orbitSum,LeanProofs.IPRA.Foundations.NumeralPrimes.subst_num]
  have a := eval_power (Nat.succ_pos _) hp u k
  rw [check] at a
  ipra_scope i sh Δ
  have e : Δ ⊢[PRAAx] pred (num (k+1)) ≐ num k := pred_succ _
  ipra_rw [e] using [subst_sameMod,subst_power]
  exact same_trans hp (same_of_equal hp (matEq_symm (eval_ones _ _ (k+1)))) a

private theorem pred_product (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] s ≐ succ (pred s)) :
    Γ ⊢[PRAAx] pred (p*s) ≐ pred s + pred p*s := by
  have e := Common.pos_of_two_le hp.andE₁
  ipra_lc 𝔞 s * natEq e + natEq hs - natEq (Common.pos_mul e hs)

theorem prefix_step (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] prefixAt p m)
    (u : Γ ⊢[PRAAx] integralRect p U m m)
    (hs : Γ ⊢[PRAAx] s ≐ succ (pred s))
    (fr : Γ ⊢[PRAAx] sameMod p (power (δ U m) m s) (δ (power U m s) m) m m)
    (ih : Γ ⊢[PRAAx] sameMod p (orbitSum U m s) (power (δ U m) m (pred s)) m m) :
    Γ ⊢[PRAAx] sameMod p (orbitSum U m (p*s)) (power (δ U m) m (pred (p*s))) m m := by
  have v := power_integral _ _ _ s hp u
  have d := difference_integral _ _ _ hp u
  have step := same_power (pred p) hp (power_integral _ _ _ s hp d)
    (difference_integral _ _ _ hp v) fr
  have factor := same_trans hp (prefix_apply f v) (same_trans hp (reverse_difference hp step)
    (same_of_equal hp (power_mul _ _ _ _)))
  have block := same_mul hp (power_integral _ _ _ _ hp d) (orbit_integral _ _ _ _ hp v) ih factor
  ipra_rw [pred_product hp hs] using [subst_sameMod,subst_power]
  exact same_trans hp (same_of_equal hp (matEq_symm (orbit_stride _ _ _ _)))
    (same_trans hp block (same_of_equal hp (matEq_symm (power_add _ _ _ _))))

theorem prefix_iterate (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] prefixAt p m) (u : Γ ⊢[PRAAx] integralRect p U m m) :
    Γ ⊢[PRAAx] sameMod p (orbitSum U m (pw p e)) (power (δ U m) m (pred (pw p e))) m m := by
  ipra_binduct e using [subst_sameMod,subst_orbitSum,subst_power,subst_difference]
  · ipra_rw [pw_zero,pred_succ zero,power_zero] using [subst_sameMod,subst_orbitSum,subst_power]
    exact same_of_equal hp (orbit_one _ _)
  · ipra_step [ih] with [hp,f,u] using [subst_prime,subst_prefixAt,subst_integralRect,
      subst_sameMod,subst_orbitSum,subst_power,subst_difference]
    ipra_scope i sh _
    ipra_rw [pw_succ,mul_comm (pw (sh p) i) (sh p)] using [subst_sameMod,subst_orbitSum,subst_power]
    exact prefix_step hp f u (Common.pos_pw (Common.pos_of_two_le hp.andE₁) i)
      (frobenius_iterate i hp (prefix_frobenius hp f) u) ih

#print axioms prefix_frobenius
#print axioms checked_prefix
#print axioms prefix_iterate

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
