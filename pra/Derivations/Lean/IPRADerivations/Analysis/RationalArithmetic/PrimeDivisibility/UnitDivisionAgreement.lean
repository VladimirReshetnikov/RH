import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ResidueWeight
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants

/-! # Divide a rational code by a unit using its modular inverse -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalNaturalFractions (unitWeight unit_weight_cancel)
open RationalArithmetic (multiply multiply_guard)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalDeterminantPrimeIntegral (integral integral_multiply integral_normalize)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply)
open RationalNormalForm (wellFormed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem agree_unit_division (p k x a b u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] le one b) (unit : Γ ⊢[PRAAx] neg (dvd p b))
    (inv : Γ ⊢[PRAAx] rem (b*u) (pw p k) ≐ rem one (pw p k))
    (wf : Γ ⊢[PRAAx] wellFormed x) (h : Γ ⊢[PRAAx] agreesAt p k x (natCode a)) :
    Γ ⊢[PRAAx] integral p (unitWeight x b) ⋏ agreesAt p k (unitWeight x b) (natCode (u*a)) := by
  have hx := integral_of_scalar_agreement hp wf (nat_integral p a hp) h
  have hy : Γ ⊢[PRAAx] integral p (unitWeight x b) :=
    integral_multiply _ _ _ hp hx (integral_normalize p b _ hp hb unit)
  refine .andI hy ?_
  have scale := agree_integral_factor hp hy (natural_agreement hp inv.eqSymm)
  have e : Γ ⊢[PRAAx] multiply (unitWeight x b) (natCode (b*u)) ≐ multiply x (natCode u) :=
    (multiply_congr (.eqRefl _) (natCode_multiply _ _).eqSymm).eqTrans
      ((multiply_associative _ _ _).eqSymm.eqTrans
        (multiply_congr (unit_weight_cancel x b hb wf).eqSymm (.eqRefl _)))
  have first := agree_congr (RationalSumConstants.multiply_one_right _ (multiply_guard _ _)) e scale
  exact agree_chain hp first (agree_congr (.eqRefl _) (natCode_congr (mul_comm _ _)) (multiply_natural u hp h))

#print axioms agree_unit_division

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
