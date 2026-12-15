import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarResidue
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalHalfNinthProductLower

/-! Equality of the bounded representatives detects agreement of integral
rational codes. Recovering integrality itself requires a reduced input code. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open RationalNormalForm (wellFormed)
open RationalDeterminantPrimeIntegral (integral integral_add)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open GaussianRationalSyntheticBounds (natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_residue_eq_of_agreement {p k a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integral p a) (hb : Γ ⊢[PRAAx] integral p b)
    (h : Γ ⊢[PRAAx] agreesAt p k a b) :
    Γ ⊢[PRAAx] scalarResidue p k a ≐ scalarResidue p k b := by
  have e := agree_chain hp (reverse_agreement hp (scalar_residue p k a hp ha))
    (agree_chain hp h (scalar_residue p k b hp hb))
  have r := residues hp (q_agree_embed hp e)
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) k
  exact (Division.div_mod_of_lt pos (scalar_residue_lt p k a hp)).andE₂.eqSymm.eqTrans
    (r.eqTrans (Division.div_mod_of_lt pos (scalar_residue_lt p k b hp)).andE₂)

theorem agreement_of_scalar_residue_eq {p k a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integral p a) (hb : Γ ⊢[PRAAx] integral p b)
    (h : Γ ⊢[PRAAx] scalarResidue p k a ≐ scalarResidue p k b) :
    Γ ⊢[PRAAx] agreesAt p k a b :=
  agree_chain hp (agree_congr (.eqRefl _) (natCode_congr h) (scalar_residue p k a hp ha))
    (reverse_agreement hp (scalar_residue p k b hp hb))

theorem integral_of_scalar_agreement {p k a b : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (wa : Γ ⊢[PRAAx] wellFormed a) (hb : Γ ⊢[PRAAx] integral p b)
    (h : Γ ⊢[PRAAx] agreesAt p k a b) :
    Γ ⊢[PRAAx] integral p a := by
  refine integral_congr _ ?_ (integral_add _ _ _ hp h.andE₁ hb)
  exact ((RationalAlgebra.swap_tail _ _ _).eqTrans
    (RationalHalfNinthProductLower.add_negative_cancel _ _ wa)).eqSymm

theorem integral_of_agreement {p k c x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] integral p c) (h : Γ ⊢[PRAAx] agreesAt p k x y)
    (hy : Γ ⊢[PRAAx] integral p (RationalArithmetic.multiply c y)) :
    Γ ⊢[PRAAx] integral p (RationalArithmetic.multiply c x) :=
  integral_of_scalar_agreement hp (RationalArithmetic.multiply_guard _ _) hy (agree_integral_factor hp hc h)

theorem integral_of_product_agreement {p k c x r : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] agreesAt p k (RationalArithmetic.multiply c x)
      (GaussianRationalSyntheticBounds.natCode r)) :
    Γ ⊢[PRAAx] integral p (RationalArithmetic.multiply c x) :=
  integral_of_scalar_agreement hp (RationalArithmetic.multiply_guard _ _) (nat_integral _ _ hp) h

#print axioms integral_of_agreement
#print axioms integral_of_product_agreement
#print axioms scalar_residue_eq_of_agreement
#print axioms agreement_of_scalar_residue_eq
#print axioms integral_of_scalar_agreement

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
