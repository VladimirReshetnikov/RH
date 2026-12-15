import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NaturalAgreement

/-! # Negating natural representatives modulo a prime power

If the rational x is represented by a, its negative is represented
by (p^k−1)a. This includes precision zero and unreduced a. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open RationalArithmetic (negative)
open RationalAlgebra (negative_add negative_congr)
open GaussianRationalSyntheticBounds (natCode natCode_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem agree_negative {p k x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] agreesAt p k x y) :
    Γ ⊢[PRAAx] agreesAt p k (negative x) (negative y) :=
  sDivisible_congr p k (negative_add _ _) (sDivisible_negative hp h)

theorem negative_natural (p k a : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] agreesAt p k (negative (natCode a)) (natCode (pred (pw p k)*a)) := by
  let q := pw p k
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) k
  have e : Γ ⊢[PRAAx] a + pred q*a ≐ q*a :=
    (add_comm _ _).eqTrans ((succ_mul _ _).eqSymm.eqTrans (congrMul pos.eqSymm (.eqRefl _)))
  have div : Γ ⊢[PRAAx] sDivisible p k (natCode (a + pred q*a)) :=
    .andI (nat_integral _ _ hp) (dvd_of_eq' pos ((natural_size _).eqTrans e))
  exact sDivisible_congr p k ((negative_congr (natCode_add _ _).eqSymm).eqTrans (negative_add _ _))
    (sDivisible_negative hp div)

theorem agree_negative_natural {p k x a : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] agreesAt p k x (natCode a)) :
    Γ ⊢[PRAAx] agreesAt p k (negative x) (natCode (pred (pw p k)*a)) :=
  agree_chain hp (agree_negative hp h) (negative_natural _ _ _ hp)

#print axioms agree_negative
#print axioms negative_natural
#print axioms agree_negative_natural

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
