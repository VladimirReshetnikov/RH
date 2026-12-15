import IPRADerivations.Algebra.FiniteAlgebra.ResidueProducts
import IPRADerivations.Algebra.FiniteAlgebra.ResidueZeroFold
import IPRADerivations.Algebra.FiniteSeries.EulerOperator
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.DegreeAnnihilation
import IPRADerivations.Algebra.FiniteSeries.DegreeQuotient

/-! # A vanishing Euler derivative supplies the degree test

At precision p^(2d), multiplication by degree j may annihilate
a nonzero coefficient. Every coordinate of that coefficient is
nevertheless divisible by p^j for all j through d. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open Coefficients
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (scalar_vector_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)

open CoordinateCoefficients

variable [Coefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem vector_multiple_of_annihilation (p d F j B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le j d)
    (kill : Γ ⊢[PRAAx] coeffScale (pw p (d+d)) F j B ≐ coeffZero (pw p (d+d)) F) :
    Γ ⊢[PRAAx] vectorMultiple F (pw p j) B := by
  unfold vectorMultiple
  ipra_enter [hl] with [hp,hj,kill] using [subst_prime,subst_coeffScale,subst_coeffZero,pw]
  ipra_scope l sh Δ shifting [p,d,F]
  refine ModularArithmetic.degree_annihilation _ _ _ _ hp hj ?_
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates (pw p' (d'+d')) F') hl
  rw [coordinate_scale, coordinate_zero] at kill
  exact (scalar_vector_at _ _ _ _ _ hl).eqSymm.eqTrans ((entry_congr kill (.eqRefl l)).eqTrans z)

theorem degree_divisible_of_euler (p d F L A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (kill : Γ ⊢[PRAAx] wordEuler (pw p (d+d)) F d L A ≐ jetZero (pw p (d+d)) F (wordLength d L)) :
    Γ ⊢[PRAAx] degreeDivisible p F d L A := by
  unfold degreeDivisible
  ipra_enter [hi] with [hp,kill] using [subst_prime,subst_wordEuler,subst_jetZero,subst_wordLength,pw]
  ipra_scope i sh Δ shifting [d,L]
  have room := Common.le_of_lt_succ (Division.quo_lt_of_lt_mul (word_block_pos d' L') hi)
  refine vector_multiple_of_annihilation _ _ _ _ _ hp room ?_
  exact (word_euler_at _ _ _ _ _ _ hi).eqSymm.eqTrans ((entry_congr kill (.eqRefl i)).eqTrans
    (jet_zero_at _ _ _ _ hi))

#print axioms vector_multiple_of_annihilation
#print axioms degree_divisible_of_euler

end LeanProofs.IPRA.Algebra.FiniteSeries
