import IPRADerivations.Algebra.QuadraticTensorFamily
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerComponents
import IPRADerivations.DiophantineNumberTheory.BiquadraticFamily

/-! # Prescribed signs over each prime-power component

A single pair of row programs produces all U local witnesses.
The exponent is the valuation of K at the requested prime.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.DiophantineNumberTheory.BiquadraticNegativeNorm

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticTensorNorm (familyNorm of_eq)
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open ModularArithmetic.PrimePowerCRT (primePart subst_primePart part_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem family_norm (f t k : PTm 2) (T K U p x : PTm n)
    (ht : Γ ⊢[PRAAx] inst2 t p x ≐ T) (hk : Γ ⊢[PRAAx] inst2 k p x ≐ Valuation.val p K)
    (hp : Γ ⊢[PRAAx] prime p) (h2 : Γ ⊢[PRAAx] dvd two T)
    (h3 : Γ ⊢[PRAAx] dvd (two+one) T) :
    Γ ⊢[PRAAx] familyNorm (QBody.signature f) (constants f t k) (linears f t k)
      T (primePart p K) U p x := by
  unfold familyNorm
  ipra_enter [_hj] with [ht,hk,hp,h2,h3] using [subst_inst2,Valuation.subst_val,
    Fermat.subst_prime,dvd,rem,subst_ap2,two,subst_primePart]
  ipra_scope j sh Δ shifting [T,K,p,x]
  exact of_eq (part_positive p' K' hp)
    (constants_at f t k T' _ p' j x' ht hk) (linears_at f t k T' _ p' j x' ht hk)
    (ZT.eq_refl _) (norm_signature f T' p' _ j x' hp h2 h3)

#print axioms family_norm

end LeanProofs.IPRA.DiophantineNumberTheory.BiquadraticNegativeNorm
