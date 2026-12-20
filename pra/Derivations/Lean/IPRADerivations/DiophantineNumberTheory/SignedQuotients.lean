import IPRADerivations.DiophantineNumberTheory.SignedEuclidean

/-!
# Uniqueness and translation of signed Euclidean quotients

Cross addition reduces uniqueness for integer pairs to uniqueness for
natural quotients. The remainders are already natural numbers.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedQuotients

open_ipra
open SignedEuclidean (quotient remainder euclidean)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A proposed decomposition with a reduced digit determines both outputs
of the signed division program. Quotients agree as decoded integers. -/
theorem div_mod_unique {N r : PTm n} {b k : ZT n}
    (hN : Γ ⊢[PRAAx] le one N) (hr : Γ ⊢[PRAAx] lt r N)
    (eq : Γ ⊢[PRAAx] ZT.eq (b-ZT.ofNat r) (ZT.ofNat N*k)) :
    Γ ⊢[PRAAx] ZT.eq (quotient b N) k ⋏ (remainder b N ≐ r) := by
  have dec := euclidean b N hN
  have same : Γ ⊢[PRAAx]
      N*((quotient b N).pos+k.neg)+remainder b N ≐ N*(k.pos+(quotient b N).neg)+r := by
    apply deriveNat
    linear_combination (norm := (ipra_norm; simp only [ZT.toZ]; ring1))
      ZT.toZ_eq eq - ZT.toZ_eq dec.andE₁
  exact euclid_unique same dec.andE₂ hr

/-- Small natural inputs have quotient zero and are already reduced. -/
theorem ofNat_lt {N r : PTm n} (hN : Γ ⊢[PRAAx] le one N) (hr : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] ZT.eq (quotient (ZT.ofNat r) N) (ZT.ofNat zero) ⋏
      (remainder (ZT.ofNat r) N ≐ r) :=
  div_mod_unique hN hr (by ipra_lc)

theorem quotient_congr (N : PTm n) (b b' : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (e : Γ ⊢[PRAAx] ZT.eq b b') :
    Γ ⊢[PRAAx] ZT.eq (quotient b N) (quotient b' N) := by
  have dec := euclidean b' N hN
  refine (div_mod_unique hN dec.andE₂ ?_).andE₁
  ipra_lc ZT.toZ_eq e + ZT.toZ_eq dec.andE₁

theorem quotient_shift (N : PTm n) (b v : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ZT.eq (quotient (b+ZT.ofNat N*v) N) (quotient b N+v) := by
  have dec := euclidean b N hN
  refine (div_mod_unique hN dec.andE₂ ?_).andE₁
  ipra_lc ZT.toZ_eq dec.andE₁

#print axioms div_mod_unique
#print axioms ofNat_lt
#print axioms quotient_congr
#print axioms quotient_shift

end LeanProofs.IPRA.DiophantineNumberTheory.SignedQuotients
