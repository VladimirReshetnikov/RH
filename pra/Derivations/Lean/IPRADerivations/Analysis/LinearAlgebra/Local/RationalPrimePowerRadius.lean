import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimePowerGap
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimitivePascal

/-! # Exact normalized valuation of a prime-power root shift

Write s = p^e, d = (p−1)s and D = I−U. The geometric sum for
U^s makes D^d a multiple of p. For the opposite bound factor pI
as D times the orbit complement. That complement is congruent
to −D^(d−1) modulo p, so its d-th power is divisible by p^(d−1).
Together the two bounds give d·vₚ(det D) = m.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat matNeg integralRect_matNeg)
open RationalCyclicAction (power power_mul power_add power_integral orbitSum
  primitive primitive_integral difference_integral)
open RationalLocalExceptional (matMul_neg_right)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero value)
open RationalPrimeValuationOrder (zle_antisymm)
open RationalScalarDeterminantGaussianEmbedding (determinant)

local notation "δ" => RationalCyclicAction.difference

variable {n : ℕ} {Γ : List (Fm PTm n)} {U m p q : PTm n}

theorem frobenius_multiples (e t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] integralRect p U m m) :
    Γ ⊢[PRAAx] sameMod p (power (δ (power U m (pw p e)) m) m t)
      (power (δ U m) m (t*pw p e)) m m := by
  have a := power_integral _ _ _ (pw p e) hp u
  have b := power_integral _ _ _ (pw p e) hp (difference_integral _ _ _ hp u)
  have h := frobenius_iterate e hp (prime_frobenius m hp) u
  exact same_trans hp (same_power t hp (difference_integral _ _ _ hp a) b (reverse_difference hp h))
    (same_of_equal hp (power_mul _ _ _ _))

theorem cyclotomic_divisible (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] integralRect p U m m)
    (sum : Γ ⊢[PRAAx] matEq (orbitSum (power U m (pw p e)) m p) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] bound p (power (δ U m) m (pred p*pw p e)) m m (ZT.ofNat one) := by
  have a := power_integral _ _ _ (pw p e) hp u
  have h := same_trans hp (prefix_apply (prime_prefix m hp) a)
    (frobenius_multiples e (pred p) hp u)
  exact transfer hp (of_equal hp sum (zero_bound _ _ _ _)) h

theorem primitive_scaled (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] integralRect p U m m) (size : Γ ⊢[PRAAx] p ≐ succ (succ q)) :
    Γ ⊢[PRAAx] sameMod p (primitive (power U m (pw p e)) m p)
      (matMul (power (δ U m) m (q*pw p e)) (matNeg (identityMat m) m m) m m m) m m := by
  have a := power_integral _ _ _ (pw p e) hp u
  have d := power_integral _ _ _ (q*pw p e) hp (difference_integral _ _ _ hp u)
  have z := integralRect_matNeg _ _ _ _ hp (integralRect_identityMat _ m hp)
  have b := same_mul hp d z (frobenius_multiples e q hp u) (same_of_equal hp (matEq_refl _ _ _))
  refine same_trans hp (primitive_congruence hp a size) (same_trans hp (same_of_equal hp ?_) b)
  exact matEq_symm (matEq_trans (matMul_neg_right _ _ _ _ _)
    (RationalBlockTriangular.matNeg_congr_matEq (matMul_id_right _ _ _)))

theorem orbit_complement_congruence (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] integralRect p U m m) (size : Γ ⊢[PRAAx] p ≐ succ (succ q)) :
    Γ ⊢[PRAAx] sameMod p (orbitFactor U m (pw p e) p)
      (matMul (power (δ U m) m (pred (pw p e)+q*pw p e)) (matNeg (identityMat m) m m) m m m)
        m m := by
  have a := power_integral _ _ _ (pw p e) hp u
  have d := difference_integral _ _ _ hp u
  have b := same_mul hp (power_integral _ _ _ _ hp d) (primitive_integral _ _ _ p hp a)
    (prefix_iterate e hp (prime_prefix m hp) u) (primitive_scaled e hp u size)
  exact same_trans hp b (same_of_equal hp (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matMul_congr_left _ _ _ _ (matEq_symm (power_add _ _ _ _)))))

theorem prime_power_radius (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] integralRect p U m m)
    (sum : Γ ⊢[PRAAx] matEq (orbitSum (power U m (pw p e)) m p) (zeroMat m m) m m) :
    let x := determinant (δ U m) m
    Γ ⊢[PRAAx] nonzero x ⋏ ZT.eq (ZT.ofNat (pred p*pw p e) * value p x) (ZT.ofNat m) := by
  have size := prime_eq_succ_succ hp
  have z := integralRect_matNeg _ _ _ _ hp (integralRect_identityMat _ m hp)
  have d := complement_valuation hp (difference_integral _ _ _ hp u) (integral_complement _ hp u) z
    (orbit_complement_commutes _ _ _ _) (prime_complement sum) (orbit_complement_congruence e hp u size)
  have lo := determinant_power_floor hp d.andE₁ (cyclotomic_divisible e hp u sum)
  have s := Common.pos_pw (Common.pos_of_two_le hp.andE₁) e
  have a := (congrPred size).eqTrans (pred_succ _)
  have eq : Γ ⊢[PRAAx] pred p*pw p e ≐ succ (pred (pw p e)+monus p two*pw p e) := by
    ipra_lc 𝔞 (pw p e)*natEq a + natEq s
  refine .andI d.andE₁ (zle_antisymm ?_ ?_)
  · ipra_rw [eq] using [subst_zle,ZT.subst_mul,ZT.subst_ofNat]
    exact d.andE₂
  · ipra_zle zsl lo

#print axioms frobenius_multiples
#print axioms cyclotomic_divisible
#print axioms orbit_complement_congruence
#print axioms prime_power_radius

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
