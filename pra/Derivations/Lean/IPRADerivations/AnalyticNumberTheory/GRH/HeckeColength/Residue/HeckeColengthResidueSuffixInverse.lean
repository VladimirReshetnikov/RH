import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDiagonalInverse
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueSuffixDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueProductUnits
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueIdentityDeterminant

/-! The packed inverse product tracks the determinant of the same
trailing square at each backward step. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSuffixInverse

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_certified)
open HeckeColengthResidueAlgebra (productVector subst_productVector packed_vectors_eq_of_entries)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant)
open HeckeColengthResidueDeterminantCongruence (residue_determinant_matrix_congr_at)
open HeckeColengthResidueDiagonalInverse
  (residueDiagonalInverse subst_residueDiagonalInverse residue_diagonal_inverse_zero residue_diagonal_inverse_succ)
open HeckeColengthResidueIdentityDeterminant (empty_residue_det)
open HeckeColengthResidueInverseSearch (residueInverse)
open HeckeColengthResidueMatrixCongruence (equalResidueMatrices)
open HeckeColengthResidueMatrixRelation (shiftThree matrixEntryContext matrix_entry_row_bound matrix_entry_column_bound
  equal_residue_matrices_intro)
open HeckeColengthResiduePivotLaplace (clearedOutsidePivot)
open HeckeColengthResidueProductUnits (monic_residue_unit_square monic_residue_inverse_product)
open HeckeColengthResidueSuffix (residueSquareSuffix subst_residueSquareSuffix residue_square_suffix_at)
open HeckeColengthResidueSuffixDeterminant (monic_residue_suffix_determinant_step)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 790000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The exact packed determinant of the given trailing square. -/
abbrev residueSuffixDeterminant (P C A o s : PTm k) : PTm k :=
  residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P) (residueSquareSuffix A o s) s

ipra_subst residueSuffixDeterminant [subst_residueDeterminant, subst_productTable, subst_residueSquareSuffix,
  modulus, width, unitVector, unitWord, residueWordVector, subst_digitRows, subst_fstT, subst_sndT]

/-- At the empty suffix both inverse and determinant are the literal
unit of the same monic residue packet. -/
theorem monic_residue_suffix_inverse_zero (q D F S A n : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let mul := productVector (modulus P) (productTable P C) (width P)
    Γ ⊢[PRAAx] mul (residueSuffixDeterminant P C A (monus n zero) zero)
      (residueDiagonalInverse P C A n zero) ≐ unitVector P := by
  intro C P mul
  have cert := raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF)
  have pos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have det := empty_residue_det P C (residueSquareSuffix A (monus n zero) zero) pos cert
  have inv := residue_diagonal_inverse_zero (Γ := Γ) P C A n
  refine (?_ : Γ ⊢[PRAAx] mul (residueSuffixDeterminant P C A (monus n zero) zero)
      (residueDiagonalInverse P C A n zero) ≐ mul (unitVector P) (unitVector P)).eqTrans
    (monic_residue_unit_square q D F S hq hD hF)
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl (modulus P), .eqRefl (productTable P C), .eqRefl (width P), det, inv]

/-- A cleared original column and a searched inverse for its diagonal
cell advance the determinant-inverse equation at the actual suffix. -/
theorem monic_residue_suffix_inverse_succ (q D F S A n s : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (live : Γ ⊢[PRAAx] lt s n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let d := width P
    let U := unitVector P
    let mul := productVector (modulus P) (productTable P C) d
    let i := monus n (succ s)
    let X := cell A i i
    let V := residueSuffixDeterminant P C A (monus n s) s
    let W := residueDiagonalInverse P C A n s
    (Γ ⊢[PRAAx] clearedOutsidePivot (residueSquareSuffix A i (succ s)) s zero zero d) →
    (Γ ⊢[PRAAx] mul X (residueInverse P C X) ≐ U) →
    (Γ ⊢[PRAAx] mul V W ≐ U) →
    (Γ ⊢[PRAAx] mul (residueSuffixDeterminant P C A i (succ s))
      (residueDiagonalInverse P C A n (succ s)) ≐ U) := by
  intro C P d U mul i X V W cleared inverse prior
  have move : Γ ⊢[PRAAx] residueSuffixDeterminant P C A (succ i) s ≐ V := by
    unfold V
    ipra_congr (residueSuffixDeterminant (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl P, .eqRefl C, .eqRefl A, (Common.monus_succ_of_lt live).eqSymm, .eqRefl s]
  have det : Γ ⊢[PRAAx] residueSuffixDeterminant P C A i (succ s) ≐ mul X V := by
    refine (monic_residue_suffix_determinant_step q D F S U A i s hq hD hF cleared).eqTrans ?_
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl (modulus P), .eqRefl (productTable P C), .eqRefl d, .eqRefl X, move]
  have inv := residue_diagonal_inverse_succ (Γ := Γ) P C A n s
  refine (?_ : Γ ⊢[PRAAx] mul (residueSuffixDeterminant P C A i (succ s))
      (residueDiagonalInverse P C A n (succ s)) ≐ mul (mul X V) (mul W (residueInverse P C X))).eqTrans
    (monic_residue_inverse_product q D F S X V (residueInverse P C X) W hq hD hF inverse prior)
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl (modulus P), .eqRefl (productTable P C), .eqRefl d, det, inv]

private theorem residue_suffix_full_matrix (Q d A n : PTm k) :
    Γ ⊢[PRAAx] equalResidueMatrices Q d n (residueSquareSuffix A zero n) A := by
  refine equal_residue_matrices_intro Q d n _ _ ?_
  let Δ := matrixEntryContext d n Γ
  let a := shiftThree A
  let i : PTm (k+3) := var 2
  let j : PTm (k+3) := var 1
  let l : PTm (k+3) := var 0
  have atCell := residue_square_suffix_at (Γ := Δ) a zero (shiftThree n) i j
    (matrix_entry_row_bound d n) (matrix_entry_column_bound d n)
  have address : Δ ⊢[PRAAx] cell a (zero + i) (zero + j) ≐ cell a i j :=
    entry_congr (entry_congr (.eqRefl a) (zero_add i)) (zero_add j)
  simpa only [Δ, a, i, j, l, shiftThree, Syn.shift, subst_residueSquareSuffix,
    ConciseIPRA.PTm.subst_zero] using congrAp2 remF (entry_congr (atCell.eqTrans address) (.eqRefl l))
    (.eqRefl (shiftThree Q))

/-- The suffix starting at zero has exactly the original determinant. -/
theorem residue_suffix_full_determinant (P C A n : PTm k)
    (positive : Γ ⊢[PRAAx] le one (modulus P)) :
    Γ ⊢[PRAAx] residueSuffixDeterminant P C A zero n ≐
      residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P) A n := by
  let Q := modulus P
  let d := width P
  let T := productTable P C
  let U := unitVector P
  refine packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let l : PTm (k+1) := var 0
  let Δ := lt l (Syn.shift d) :: Γ.map Fm.shift
  let a := Syn.shift A
  let m := Syn.shift n
  let q := Syn.shift Q
  let d' := Syn.shift d
  let t := Syn.shift T
  let u := Syn.shift U
  have read := residue_determinant_matrix_congr_at (Γ := Δ) q t d' u
    (residueSquareSuffix a zero m) a m l (Order.shift_one_le positive).wk Prf.hyp0
    (residue_suffix_full_matrix q d' a m)
  simpa only [Δ, l, Q, d, T, U, a, m, q, d', t, u, Syn.shift, subst_residueSuffixDeterminant,
    subst_residueDeterminant, subst_residueSquareSuffix, subst_productTable, subst_fstT, subst_sndT, subst_digitRows,
    modulus, width, unitVector, unitWord, residueWordVector, ConciseIPRA.PTm.subst_zero] using read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueSuffixInverse
