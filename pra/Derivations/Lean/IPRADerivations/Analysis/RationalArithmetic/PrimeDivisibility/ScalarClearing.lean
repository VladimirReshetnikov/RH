import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarCriterion

/-! Increase the clearing exponent at an independent fixed precision.
The smaller clearing already gives an integral rational, so multiplication
by the missing power suffices for both integrality and residue agreement. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalDeterminantPrimeIntegral (integral integral_multiply subst_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_shift (p k a b r y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (split : Γ ⊢[PRAAx] b ≐ r + a)
    (hi : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p a)) y)) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p b)) y) ⋏
      rem (scalarResidue p k (multiply (natCode (pw p a)) y) * pw p r) (pw p k) ≐
      rem (scalarResidue p k (multiply (natCode (pw p b)) y)) (pw p k) := by
  have factor := (congrAp2 powF split (.eqRefl p)).eqTrans (pw_add _ _ _)
  have eq : Γ ⊢[PRAAx] multiply (multiply (natCode (pw p a)) y) (natCode (pw p r)) ≐
      multiply (natCode (pw p b)) y := by
    refine (multiply_commutative _ _).eqTrans ((multiply_associative _ _ _).eqSymm.eqTrans ?_)
    exact multiply_congr ((natCode_multiply _ _).eqTrans (natCode_congr factor.eqSymm)) (.eqRefl _)
  have big := integral_multiply _ _ _ hp hi (nat_integral p (pw p r) hp)
  ipra_rw [eq] at big using [subst_integral]
  have small := scalar_residue p k _ hp hi
  have scaled := agree_congr eq (.eqRefl _) (multiply_natural _ hp small)
  exact .andI big (residues hp (q_agree_embed hp
    (agree_chain hp (reverse_agreement hp scaled) (scalar_residue p k _ hp big))))

theorem scalar_drop (p d t y : PTm n) (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le t d)
    (hi : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p (d+t))) y)) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p (d+d))) y) ⋏
      rem (scalarResidue p (d+d) (multiply (natCode (pw p (d+t))) y) * pw p (monus d t))
        (pw p (d+d)) ≐
      rem (scalarResidue p (d+d) (multiply (natCode (pw p (d+d))) y)) (pw p (d+d)) := by
  have split : Γ ⊢[PRAAx] d+d ≐ monus d t + (d+t) :=
    (congrAdd (.eqRefl d) (eq_add_of_le ht)).eqTrans
      ((add_assoc _ _ _).eqSymm.eqTrans (add_comm _ _))
  exact scalar_shift _ _ _ _ _ _ hp split hi

#print axioms scalar_shift
#print axioms scalar_drop

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
