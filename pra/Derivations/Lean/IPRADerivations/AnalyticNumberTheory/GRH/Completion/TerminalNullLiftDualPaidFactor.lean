import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualIntegralSum

/-! Clear a denominator of the whole pairing before applying the common
order test. The factor may itself be divisible by the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_associative multiply_congr multiply_commutative)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalDeterminantPrimeIntegral (integral)
open HeckeColengthResidueSums (scalarVector scalar_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem paid_rem_of_integral (p K D c t z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (order : Γ ⊢[PRAAx] Valuation.val p D ≐ K)
    (it : Γ ⊢[PRAAx] integral p (multiply (natCode c) t))
    (h : Γ ⊢[PRAAx] agreesAt p K (multiply (natCode D) t) (natCode z)) :
    Γ ⊢[PRAAx] rem (c*z) (pw p K) ≐ zero := by
  refine rem_of_integral _ _ _ _ _ hp order it ?_
  have paid := agree_integral_factor hp (VectorJet.nat_integral _ c hp) h
  refine agree_congr ?_ (natCode_multiply _ _) paid
  exact (multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans (multiply_associative _ _ _))

theorem paid_column_zero_at (p K F d U i J : PTm 1) (G : PTm 2) (B : PTm 3) (x c l : PTm n)
    (hp : Γ ⊢[PRAAx] prime (inst1 p x)) (hl : Γ ⊢[PRAAx] lt l (inst1 F x))
    (order : Γ ⊢[PRAAx] Valuation.val (inst1 p x) (scaleAt d U J G x) ≐ inst1 K x)
    (it : Γ ⊢[PRAAx] integral (inst1 p x)
      (multiply (natCode c) (pairing d U i G B (inst1 J x) x l))) :
    Γ ⊢[PRAAx] entry (scalarVector (pw (inst1 p x) (inst1 K x)) (inst1 F x) c
      (columnAt p K F d U i J G B x)) l ≐ zero :=
  (scalar_vector_at _ _ _ _ _ hl).eqTrans (paid_rem_of_integral _ _ _ _ _ _ hp order it
    (pairing_agrees p K F d U i J G B x l hp hl))

#print axioms paid_rem_of_integral
#print axioms paid_column_zero_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
