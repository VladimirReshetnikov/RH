import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueNilpotence
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicUnitReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicResidueRepack

/-!
# Exact inverse correction at the finite prime-power precision

The input inverse has a prime-multiple defect. The literal Horner
iteration accumulates the finite geometric sum, whose last defect
power vanishes in the actual Hecke residue basis.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueUnitLift

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_certified)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at sum_congr product_vector_add_left product_vector_add_right)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_vector_at product_congr packed_vectors_eq_of_entries)
open HeckeColengthResidueNilpotence (positivePower subst_positivePower positive_power_zero positive_power_succ
  monic_residue_prime_multiple_nilpotent)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthResidueUnitLaws (certified_left_unit_at)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalJetResidueProducts (productCoordinate zeroCoordinates subst_zeroCoordinates zero_coordinates_at)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem sum_assoc (q D A B C : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sumVector q D (sumVector q D A B) C ≐ sumVector q D A (sumVector q D B C) := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [live] with [hq] using [one]
  have pos := Common.pos_of_one_le hq
  refine ((sum_vector_at _ _ (sumVector _ _ _ _) _ _ live).eqTrans
    (rem_add_congr pos (rem_eq_of_eq_rem pos (sum_vector_at _ _ _ _ _ live)) (.eqRefl _))).eqTrans ?_
  refine (congrAp2 remF (add_assoc _ _ _) (.eqRefl _)).eqTrans ?_
  exact ((sum_vector_at _ _ _ (sumVector _ _ _ _) _ live).eqTrans
    (rem_add_congr pos (.eqRefl _) (rem_eq_of_eq_rem pos (sum_vector_at _ _ _ _ _ live)))).eqSymm

private def inverseData (q T D B E : PTm k) : PTm k := pairVector 4 ![q,T,D,B,E]
ipra_subst inverseData [pairVector, subst_pairT]

private abbrev field (x : PTm k) (i : Fin 5) : PTm k := pairVectorField 4 x i

private theorem field_at (q T D B E : PTm k) (i : Fin 5) :
    Γ ⊢[PRAAx] field (inverseData q T D B E) i ≐ ![q,T,D,B,E] i :=
  pairVectorField_eq 4 ![q,T,D,B,E] (.eqRefl _) i

private def inverseBase : PTm 1 := field (var 0) 3

private def inverseStep : PTm 3 :=
  let x := var 2
  sumVector (field x 0) (field x 2) (field x 3)
    (productVector (field x 0) (field x 1) (field x 2) (var 1) (field x 4))

/-- The initial inverse and one Horner step for each subsequent
power of the literal residue defect. -/
def correctedInverse (q T D B E n : PTm k) : PTm k :=
  ap2 (rec2 inverseBase inverseStep) n (inverseData q T D B E)

ipra_subst correctedInverse [subst_ap2, subst_inverseData]

theorem corrected_inverse_zero (q T D B E : PTm k) :
    Γ ⊢[PRAAx] correctedInverse q T D B E zero ≐ B := by
  refine (rec2_zero inverseBase inverseStep (inverseData q T D B E)).eqTrans ?_
  simp only [inverseBase, subst_pairVectorField, Syn.subst_var, Matrix.cons_val_zero]
  exact field_at q T D B E 3

theorem corrected_inverse_succ (q T D B E n : PTm k) :
    Γ ⊢[PRAAx] correctedInverse q T D B E (succ n) ≐
      sumVector q D B (productVector q T D (correctedInverse q T D B E n) E) := by
  refine (rec2_succ inverseBase inverseStep n (inverseData q T D B E)).eqTrans ?_
  simp only [inverseStep, subst_sumVector, subst_productVector, subst_pairVectorField, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let x := inverseData q T D B E
  change Γ ⊢[PRAAx] sumVector (field x 0) (field x 2) (field x 3)
    (productVector (field x 0) (field x 1) (field x 2) (correctedInverse q T D B E n) (field x 4)) ≐ _
  ipra_congr (sumVector (var 0) (var 2) (var 3)
    (productVector (var 0) (var 1) (var 2) (var 5) (var 4)) : PTm 6)
    with [field_at q T D B E 0, field_at q T D B E 1, field_at q T D B E 2, field_at q T D B E 3,
      field_at q T D B E 4, .eqRefl (correctedInverse q T D B E n)]

private theorem unit_times_defect (P C p R : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P))
    (cert : Γ ⊢[PRAAx] HeckeColengthResidueUnitSearch.unitBit P C (unitWord P) ≐ one) :
    let Q := modulus P
    let d := width P
    let E := scalarVector Q d p R
    Γ ⊢[PRAAx] productVector Q (productTable P C) d (unitVector P) E ≐ E := by
  intro Q d E
  refine packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [live] with [hq, cert] using
    [Q, d, E, modulus, width, unitWord, residueWordVector, subst_digitRows,
     HeckeColengthResidueUnitSearch.subst_unitBit, one]
  have positive : _ ⊢[PRAAx] le one (modulus (subst (fun i => var i.succ) P)) := hq
  let P' := subst (fun i => var i.succ) P
  have reduced := scalar_vector_at (modulus P') (width P') (subst (fun i => var i.succ) p)
    (subst (fun i => var i.succ) R) (var 0) live
  exact (certified_left_unit_at _ _ (unitWord _) _ _ positive cert live).eqTrans
    ((rem_eq_of_eq_rem (Common.pos_of_one_le positive) reduced).eqTrans reduced.eqSymm)

private theorem lift_equation_step (q D F S A B E X Y : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let mul := productVector Q T d
    let add := sumVector Q d
    let U := unitVector P
    (Γ ⊢[PRAAx] add (mul A B) E ≐ U) →
    (Γ ⊢[PRAAx] mul U E ≐ E) →
    (Γ ⊢[PRAAx] add (mul A X) Y ≐ U) →
    (Γ ⊢[PRAAx] add (mul A (add B (mul X E))) (mul Y E) ≐ U) := by
  intro C P Q d T mul add U base unit old
  have positive : Γ ⊢[PRAAx] le one Q := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have distribute := product_vector_add_right Q T d A B (mul X E) positive
  have assoc := (monic_raw_residue_tensor_assoc q D F S A X E hq hD hF).eqSymm
  have regroup := (sum_assoc Q d (mul A B) (mul (mul A X) E) (mul Y E) positive).eqTrans
    (sum_congr Q d (.eqRefl (mul A B)) (product_vector_add_left Q T d (mul A X) Y E positive).eqSymm)
  exact (sum_congr Q d (distribute.eqTrans (sum_congr Q d (.eqRefl (mul A B)) assoc)) (.eqRefl (mul Y E))).eqTrans
    (regroup.eqTrans ((sum_congr Q d (.eqRefl (mul A B)) ((product_congr Q T d old (.eqRefl E)).eqTrans unit)).eqTrans base))

private theorem geometric_equation (q D F S A B E n : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let mul := productVector Q T d
    let add := sumVector Q d
    let U := unitVector P
    (Γ ⊢[PRAAx] add (mul A B) E ≐ U) →
    (Γ ⊢[PRAAx] mul U E ≐ E) →
    (Γ ⊢[PRAAx] add (mul A (correctedInverse Q T d B E n)) (positivePower Q T d E n) ≐ U) := by
  intro C P Q d T mul add U base unit
  let I : Fm PTm (k+1) :=
    sumVector (Syn.shift Q) (Syn.shift d)
      (productVector (Syn.shift Q) (Syn.shift T) (Syn.shift d) (Syn.shift A)
        (correctedInverse (Syn.shift Q) (Syn.shift T) (Syn.shift d) (Syn.shift B) (Syn.shift E) (var 0)))
      (positivePower (Syn.shift Q) (Syn.shift T) (Syn.shift d) (Syn.shift E) (var 0)) ≐ Syn.shift U
  ipra_qfind_upto n with I [I, mul, add]
  · exact (sum_congr Q d (product_congr Q T d (.eqRefl A) (corrected_inverse_zero Q T d B E))
      (positive_power_zero Q T d E)).eqTrans base
  · ipra_step [old, hlt] with [hq, hD, hF, base, unit] using
      [I, C, P, Q, d, T, mul, add, U, modulus, width, unitWord, residueWordVector, subst_digitRows, two, one]
    have step := lift_equation_step _ _ _ _ _ _ _ _ _ hq hD hF base unit old
    exact (sum_congr _ _ (product_congr _ _ _ (.eqRefl _) (corrected_inverse_succ _ _ _ _ _ _))
      (positive_power_succ _ _ _ _ _)).eqTrans step

private theorem inverse_of_vanishing_residual (P C A X Y : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P))
    (vanishes : Γ ⊢[PRAAx] zeroCoordinates Y (width P))
    (eq : Γ ⊢[PRAAx] sumVector (modulus P) (width P)
      (productVector (modulus P) (productTable P C) (width P) A X) Y ≐ unitVector P) :
    Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) A X ≐ unitVector P := by
  refine packed_vectors_eq_of_entries (width P) _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ?_
  ipra_enter [live] with [hq, vanishes, eq] using
    [modulus, width, unitWord, residueWordVector, subst_digitRows, one]
  have pos := Common.pos_of_one_le (hq : _ ⊢[PRAAx] le one (modulus (subst (fun i => var i.succ) P)))
  let P' := subst (fun i => var i.succ) P
  have coordinate := product_vector_at (modulus P') (productTable P' (subst (fun i => var i.succ) C))
    (width P') (subst (fun i => var i.succ) A) (subst (fun i => var i.succ) X) (var 0) live
  have reduced := (rem_eq_of_eq_rem pos coordinate).eqTrans coordinate.eqSymm
  refine Prf.eqTrans (Prf.eqSymm ?_) (entry_congr eq (.eqRefl _))
  exact (sum_vector_at _ _ _ _ _ live).eqTrans
    ((congrAp2 remF ((congrAdd (.eqRefl _) (zero_coordinates_at _ _ _ vanishes live)).eqTrans
      (add_zero _)) (.eqRefl _)).eqTrans reduced)

/-- An inverse whose exact defect is a prime multiple lifts to an
exact inverse in the same actual monic residue packet at precision p^(n+1). -/
theorem monic_residue_unit_lift (q D F S p A B R n : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let E := scalarVector Q d p R
    (Γ ⊢[PRAAx] pw p (succ n) ≐ Q) →
    (Γ ⊢[PRAAx] sumVector Q d (productVector Q T d A B) E ≐ unitVector P) →
    (Γ ⊢[PRAAx] productVector Q T d A (correctedInverse Q T d B E n) ≐ unitVector P) := by
  intro C P Q d T E precision base
  have positive : Γ ⊢[PRAAx] le one Q := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have cert := raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF)
  have unit := unit_times_defect P C p R positive cert
  have formula := geometric_equation q D F S A B E n hq hD hF base unit
  have vanishes := monic_residue_prime_multiple_nilpotent q D F S p R n (le_trans le_one_two hq) hD precision
  exact inverse_of_vanishing_residual P C A (correctedInverse Q T d B E n) (positivePower Q T d E n)
    positive vanishes formula

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueUnitLift
