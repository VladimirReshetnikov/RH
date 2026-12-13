import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualEstimate

/-! The unused part of the shift always pays the whole prime powers in the degree scaling. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_associative)
open GaussianRationalSyntheticBounds (natCode natCode_multiply subst_natCode)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_allowance (p J D I d w t f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one D) (hf : Γ ⊢[PRAAx] le f w) :
    Γ ⊢[PRAAx] le (quo d D) (monus (shiftPrice p J D I d w t) f) := by
  have h := Common.pos_pw (Common.pos_of_two_le hp.andE₁) J
  have e := Division.quo_mul_mul (Γ := Γ) (x := d) (Common.pos_of_one_le hd) h
  have pos := Common.pos_of_one_le (Common.one_le_mul _ _ (Common.one_le_of_pos h) hd)
  have sub := Division.quo_mono pos
    (le_add_right (pw p J*d) (I*t))
  have paid : Γ ⊢[PRAAx] le (quo d D + f) (shiftPrice p J D I d w t) :=
    le_trans (add_le_add_right f (le_congr e (.eqRefl _) sub)) (add_le_add_left _ hf)
  have cap := Common.le_add_monus (Γ := Γ) (shiftPrice p J D I d w t) f
  exact le_of_add_le_add_right (le_congr (.eqRefl _) (add_comm _ _) (le_trans paid cap))

theorem integral_raise (p a b y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] le a b) (it : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p a)) y)) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p b)) y) := by
  have e := (congrAp2 powF (eq_add_of_le h) (.eqRefl p)).eqTrans
    ((pw_add p a (monus b a)).eqTrans (mul_comm _ _))
  let q := pw p (monus b a)
  have mul := integral_multiply _ _ _ hp (VectorJet.nat_integral p q hp) it
  have eq := (RationalAlgebra.multiply_congr (GaussianRationalSyntheticBounds.natCode_congr e) (.eqRefl y)).eqTrans
    ((RationalAlgebra.multiply_congr (natCode_multiply _ _).eqSymm (.eqRefl y)).eqTrans
      (multiply_associative _ _ _))
  ipra_rw [eq] using [subst_integral]
  exact mul

#print axioms degree_allowance
#print axioms integral_raise

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
