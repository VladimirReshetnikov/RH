import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.Agreement
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # A rational sample for a prescribed residue

Clearing both powers of p and the positive scale t recovers the
integer y exactly. The scale need not be prime to p. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArithmetic (multiply)
open RationalDivision (divide subst_divide multiply_divide_cancel)
open RationalNaturalProducts (multiply_interchange)
open RationalNonzero (nonzero_fraction_of_pos)
open RationalNormalForm (normalize_fixed_point normalize_well_formed)
open RationalSignedInteger (natCode subst_natCode natCode_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledSample (p d t y : PTm n) :=
  divide (natCode y) (natCode (pw p d * (pw p d * t)))

ipra_subst scaledSample [subst_divide, subst_natCode, pw]

theorem scaled_sample_agreement (p d t y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le one t) :
    let z := natCode (pw p d)
    Γ ⊢[PRAAx] agreesAt p (d+d)
      (multiply z (multiply (multiply z (scaledSample p d t y)) (natCode t))) (natCode y) := by
  intro z
  let x := scaledSample p d t y
  have hz := pw_one_le (le_trans Common.one_le_two hp.andE₁) d
  have pos := Common.one_le_mul _ _ hz (Common.one_le_mul _ _ hz ht)
  have den : Γ ⊢[PRAAx] multiply z (multiply z (natCode t)) ≐ natCode (pw p d * (pw p d * t)) :=
    (multiply_congr (.eqRefl z) (natCode_multiply _ _)).eqTrans (natCode_multiply _ _)
  have clear : Γ ⊢[PRAAx] multiply z (multiply (multiply z x) (natCode t)) ≐ natCode y :=
    ipra_chain [
      multiply_congr (.eqRefl z) (multiply_associative z x (natCode t)),
      multiply_congr (.eqRefl z) (multiply_interchange z x (natCode t)),
      multiply_interchange z x (multiply z (natCode t)),
      multiply_congr (.eqRefl x) den,
      multiply_divide_cancel (natCode y) _ (nonzero_fraction_of_pos pos (le_refl one)),
      normalize_fixed_point (natCode y) (normalize_well_formed _ _ (le_refl one))]
  exact agree_congr clear.eqSymm (.eqRefl _) (agree_self p (d+d) (natCode y) hp)

#print axioms scaled_sample_agreement

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
