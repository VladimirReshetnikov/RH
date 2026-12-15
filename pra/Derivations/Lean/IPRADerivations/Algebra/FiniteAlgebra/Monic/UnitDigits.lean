import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicUnitReading
import IPRADerivations.Algebra.FiniteAlgebra.Monic.MonicCommutative
import IPRADerivations.Algebra.FiniteAlgebra.Packed.ResidueUnitLaws

/-! The computed monic packet unit has its exact coefficient digits. -/

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicCommutative (monic_product_vector_comm_of_dimensions)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicUnitReading (monic_candidate_one_accepted power_digit)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthResidueUnitLaws (certified_left_unit_at)
open HeckeColengthResidueUnitSearch (unitBit)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)

set_option autoImplicit false
set_option maxHeartbeats 540000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Any certified unit in the monic power basis has the digits of one. -/
theorem certified_unit_digit_at (q D F P l : PTm k)
    (eq : Γ ⊢[PRAAx] modulus P ≐ q) (ed : Γ ⊢[PRAAx] width P ≐ D)
    (searched : Γ ⊢[PRAAx] unitBit P (monicProductWord q D F) (unitWord P) ≐ one)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (unitVector P) l ≐ eqb l zero) := by
  intro hl
  let C := monicProductWord q D F
  let Q := modulus P
  let d := width P
  let U := unitVector P
  let V := residueWordVector Q d one
  have Q₂ : Γ ⊢[PRAAx] le two Q := le_congr (.eqRefl two) eq.eqSymm hq
  have QPos : Γ ⊢[PRAAx] le one Q := le_trans le_one_two Q₂
  have dPos : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) ed.eqSymm hD
  have rangeEq : Γ ⊢[PRAAx] pw Q d ≐ pw q D := congrAp2 powF ed eq
  have own := monic_candidate_one_accepted P F Q₂ dPos (lt_congr (.eqRefl F) rangeEq.eqSymm hF)
  have CExact : Γ ⊢[PRAAx] monicProductWord Q d F ≐ C := by
    ipra_congr (monicProductWord (var 0) (var 1) (var 2) : PTm 3)
      with [eq, ed, .eqRefl F]
  have test : Γ ⊢[PRAAx] unitBit P (monicProductWord Q d F) one ≐ unitBit P C one := by
    ipra_congr (unitBit (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl P, CExact, .eqRefl one]
  have oneGood := test.eqSymm.eqTrans own
  have left := certified_left_unit_at P C one U l QPos oneGood hl
  have right := certified_left_unit_at P C (unitWord P) V l QPos searched hl
  have commute := monic_product_vector_comm_of_dimensions q D F P V U eq ed (le_trans le_one_two hq) hD
  have same := left.eqSymm.eqTrans ((entry_congr commute (.eqRefl l)).eqTrans right)
  have uDigit := residue_word_vector_at Q d (unitWord P) l hl
  have vDigit := residue_word_vector_at Q d one l hl
  have pos := Common.pos_of_one_le QPos
  have uReduced := (rem_eq_of_eq_rem pos uDigit).eqTrans uDigit.eqSymm
  have vReduced := (rem_eq_of_eq_rem pos vDigit).eqTrans vDigit.eqSymm
  exact uReduced.eqSymm.eqTrans (same.eqTrans (vReduced.eqTrans (vDigit.eqTrans
    ((digit_congr (.eqRefl Q) (pw_zero Q).eqSymm (.eqRefl l)).eqTrans (power_digit Q zero l Q₂)))))

#print axioms certified_unit_digit_at

end LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis
