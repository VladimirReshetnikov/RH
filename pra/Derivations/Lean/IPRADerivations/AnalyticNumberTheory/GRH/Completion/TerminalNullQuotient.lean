import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithPivotInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Existence

/-! A pivot of a null frame may be chosen by the cost of its row.
A nonzero reduction at the prime makes it divide every reduced vector in
the prescribed monic algebra, even at higher precision. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open HeckeColengthFactoredPivot (quotient_of_factored_pair)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicResidueRepack (packResidueVector)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotQuotient (findQuotient)
open HeckeColengthPrimeActionField (prime_action_injective_of_irreducible)
open HeckeColengthPrimeInverse (primeInverseWord prime_inverse_word_agreement)
open HeckeColengthQuotientSearch (quotientBound)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResiduePrimeDefect (monic_residue_unit_lift_of_prime_congruence)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalJetResidueProducts (scaledCoordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The bounded quotient search succeeds at every positive precision
for a pivot detected by the nonzero residue word test. -/
theorem quotient_hit_power (p D S H X Y : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hD : Γ ⊢[PRAAx] le one D)
    (nz : Γ ⊢[PRAAx] neg (packResidueVector p D X ≐ zero)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] scaledCoordinates (modulus P) (width P) one X X) →
    (Γ ⊢[PRAAx] scaledCoordinates (modulus P) (width P) one Y Y) →
    (Γ ⊢[PRAAx] lt (findQuotient P C X Y) (quotientBound P)) := by
  intro q C P reducedX reducedY
  let F := firstMonicIrreducibleWord p D
  let G := prescribedMonicWord p (succ H) D
  let B := residueWordVector p (width P) (primeInverseWord P C p X)
  have valid := WordField.first_valid hp hD
  have pos := le_trans Common.one_le_two hp.andE₁
  have leq : Γ ⊢[PRAAx] le p q := le_base_pw (Common.one_le_succ H)
  have hq := le_trans hp.andE₁ leq
  have fit := lift_monic_word_lt p q D F (le_trans pos leq)
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have multiple : Γ ⊢[PRAAx] q ≐ p*pw p H := (pw_succ p H).eqTrans (mul_comm _ _)
  have inj := prime_action_injective_of_irreducible q p (pw p H) D F S X hq hp.andE₁ leq
    multiple valid.andE₁ hD valid.andE₂.andE₂.andE₁ valid.andE₂.andE₂.andE₂ nz
  have agree := prime_inverse_word_agreement P C p X pos inj
  have inv := monic_residue_unit_lift_of_prime_congruence q D G S p X B H
    hq hD fit pos fields.andE₁.eqSymm agree
  exact quotient_of_factored_pair q D G S one X Y X Y _ hq hD fit reducedX reducedY inv

/-- The precision-one shear may use any nonzero pivot. -/
theorem quotient_hit (p D S X Y : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hD : Γ ⊢[PRAAx] le one D)
    (nz : Γ ⊢[PRAAx] neg (packResidueVector p D X ≐ zero)) :
    let q := pw p (succ zero)
    let C := monicProductWord q D (prescribedMonicWord p (succ zero) D)
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] scaledCoordinates (modulus P) (width P) one X X) →
    (Γ ⊢[PRAAx] scaledCoordinates (modulus P) (width P) one Y Y) →
    (Γ ⊢[PRAAx] lt (findQuotient P C X Y) (quotientBound P)) :=
  quotient_hit_power p D S zero X Y hp hD nz

#print axioms quotient_hit_power
#print axioms quotient_hit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
