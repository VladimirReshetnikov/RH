import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedCommonDenominator

/-! Two coprime denominator certificates recover the signed numerator
of a canonical rational code over denominator one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoprimeDenominators

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
  (dvd_of_eq' gcd_greatest' eq_one_of_dvd_one)
open RationalArithmetic (represents)
open RationalIntegerNormalization (normalize normalize_denominator reduced_denominator_identity)
open RationalNormalForm (wellFormed denominator_positive)
open RationalSignedCommonDenominator (represented_normalize)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem denominator_divides (x A : PTm n) (u : ZT n) (hA : Γ ⊢[PRAAx] le one A)
    (hx : Γ ⊢[PRAAx] wellFormed x) (rep : Γ ⊢[PRAAx] represents x u A) :
    Γ ⊢[PRAAx] dvd (denominatorOf x) A := by
  have form := represented_normalize x A u hA hx rep
  have den := (congrSucc (congrSnd form)).eqTrans (normalize_denominator u A hA)
  have factor := reduced_denominator_identity u A hA
  have eo := factor.eqTrans ((mul_comm _ _).eqTrans (congrMul den.eqSymm (.eqRefl _)))
  exact dvd_of_eq' (Common.pos_of_one_le (denominator_positive x)) eo

/-- A canonical rational with positive coprime scales has denominator one. -/
theorem denominator_one (x A B : PTm n) (u v : ZT n)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (cop : Γ ⊢[PRAAx] gcd A B ≐ one) (hx : Γ ⊢[PRAAx] wellFormed x)
    (left : Γ ⊢[PRAAx] represents x u A) (right : Γ ⊢[PRAAx] represents x v B) :
    Γ ⊢[PRAAx] denominatorOf x ≐ one := by
  have hp := Common.pos_of_one_le (denominator_positive (Γ := Γ) x)
  have both := gcd_greatest' hp (denominator_divides x A u hA hx left)
    (denominator_divides x B v hB hx right)
  exact eq_one_of_dvd_one hp (dvd_congr cop both)

/-- The signed pair already stored in the input code is the
returned integral coefficient. -/
theorem read_integer (x A B : PTm n) (u v : ZT n)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (cop : Γ ⊢[PRAAx] gcd A B ≐ one) (hx : Γ ⊢[PRAAx] wellFormed x)
    (left : Γ ⊢[PRAAx] represents x u A) (right : Γ ⊢[PRAAx] represents x v B) :
    Γ ⊢[PRAAx] x ≐ normalize (numeratorOf x) one := by
  have den := denominator_one x A B u v hA hB cop hx left right
  have rep := RationalRepresentations.represents_self (Γ := Γ) x
  exact represented_normalize _ _ _ (le_refl one) hx (by ipra_rw [← den]; exact rep)

#print axioms denominator_one
#print axioms read_integer

end LeanProofs.IPRA.Analysis.RationalCoprimeDenominators
