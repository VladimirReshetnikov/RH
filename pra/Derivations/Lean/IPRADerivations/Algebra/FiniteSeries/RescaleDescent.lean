import IPRADerivations.Algebra.FiniteSeries.JetRescale
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter
import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients
import IPRADerivations.Algebra.FiniteAlgebra.ResidueProjection
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerCancellation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt

/-! # Cancel the prime power in a rescaling by the prime

At precision `p^k`, row `i` of the rescaling `A(pT)` is `p^i` times row
`i` of `A`. When two such rescalings agree and `i < k`, the factor `p^i`
is smaller than the modulus, so the two rows of `A` and `B` agree
modulo `p` (`cancel_small_scalar`). This is the descent from an identity
after evaluation at the translated coordinate `p·Y₁` to an identity of
the series themselves modulo `p`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteAlgebra (project_at)
open Primes (prime)
open Fermat (subst_prime)
open PrimePowerCancellation (cancel_small_scalar)
open WeightedMangoldt (pw_lt_exp)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open Coefficients

variable [Coefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Digits modulo `p` agree after cancelling a power `p^i` below the precision `p^k`. -/
theorem scale_power_cancel (p k F i X Y : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hik : Γ ⊢[PRAAx] lt i k)
    (eq : Γ ⊢[PRAAx] coeffScale (pw p k) F (pw p i) X ≐ coeffScale (pw p k) F (pw p i) Y) :
    Γ ⊢[PRAAx] scalarVector p F one X ≐ scalarVector p F one Y := by
  have h₂ : Γ ⊢[PRAAx] le two p := hp.andE₁
  have pos := le_trans Common.one_le_two h₂
  have small : Γ ⊢[PRAAx] lt (pw p i) (pw p k) := pw_lt_exp h₂ hik
  have low : Γ ⊢[PRAAx] le one (pw p i) := pw_one_le pos i
  rw [CoordinateCoefficients.coordinate_scale, CoordinateCoefficients.coordinate_scale] at eq
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hp,small,low,eq] using [subst_prime,subst_scalarVector,subst_entry,pw]
  refine (project_at _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (project_at _ _ _ _ hl).eqSymm)
  refine cancel_small_scalar _ _ _ _ _ hp low small ?_
  exact (scalar_vector_at _ _ _ _ _ hl).eqSymm.eqTrans
    ((entry_congr eq (.eqRefl _)).eqTrans (scalar_vector_at _ _ _ _ _ hl))

/-- Row `i < k` of two rescalings by `p` at precision `p^k`: if the rescaled rows agree,
the unit-normalized rows agree modulo `p`. -/
theorem rescale_row_cancel (p k F R S N A B i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hi : Γ ⊢[PRAAx] lt i N) (hik : Γ ⊢[PRAAx] lt i k)
    (eq : Γ ⊢[PRAAx] jetRescale (pw p k) F R S N (coeffScalar (pw p k) F R S p) A ≐
      jetRescale (pw p k) F R S N (coeffScalar (pw p k) F R S p) B) :
    let q := pw p k
    let u := coeffUnit q F R S
    Γ ⊢[PRAAx] scalarVector p F one (coeffMul q F R S u (entry A i)) ≐
      scalarVector p F one (coeffMul q F R S u (entry B i)) := by
  intro q u
  have pos : Γ ⊢[PRAAx] le one q := le_trans Common.one_le_two hq
  have row : ∀ C : PTm n, Γ ⊢[PRAAx] entry (jetRescale q F R S N (coeffScalar q F R S p) C) i ≐
      coeffScale q F (pw p i) (coeffMul q F R S u (entry C i)) := fun C =>
    (jet_rescale_at _ _ _ _ _ _ _ _ hi).eqTrans
      ((mul_pair_congr _ _ _ _ (coeff_scalar_power _ _ _ _ _ _ hq hF hR) (.eqRefl _)).eqTrans
        (coeff_scalar_left _ _ _ _ _ _ _ pos))
  exact scale_power_cancel p k F i _ _ hp hik
    ((row A).eqSymm.eqTrans ((entry_congr eq (.eqRefl i)).eqTrans (row B)))

#print axioms scale_power_cancel
#print axioms rescale_row_cancel

end LeanProofs.IPRA.Algebra.FiniteSeries
