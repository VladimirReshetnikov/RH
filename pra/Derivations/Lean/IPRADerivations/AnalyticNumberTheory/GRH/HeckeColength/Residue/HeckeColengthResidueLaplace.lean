import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMinorBlock
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMinorSign
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicWeightedProduct

/-!
# Expand the original residue determinant through a cleared column

Keep the last row fixed. The only surviving signed block is precisely
the genuine ordered smaller determinant multiplied by the pivot cell
and the ordinary cofactor sign.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueLaplace

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open HeckeColengthMonicUnitReading (power_digit)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLastRowProduct (minorTable subst_minorTable)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count parity digit)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthResidueDeterminant
  (residueDeterminant subst_residueDeterminant productTerm termsData subst_termsData signBody productBody sign_body_at product_body_at)
open HeckeColengthResidueMinorBlock
  (clearedBeforeLastRow residueLastRowBlock residue_determinant_one_minor_block_at
    residue_last_row_block_scale_sum_at residue_determinant_last_row_blocks_at)
open HeckeColengthResidueMinorSign
  (residueSignBit subst_residueSignBit monic_residue_minor_signed_term)
open HeckeColengthMonicWeightedProduct (monic_raw_product_weighted)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord monicPowerWord monic_product_word_digit_at monic_product_word_lt)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_fields)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable product_table_dimensions product_table_coordinate_at packedProductDigit)
open TerminalJetResidueProducts (product_coordinate_width_one rem_sum_factor)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_vector_at)

set_option autoImplicit false
set_option maxHeartbeats 660000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def pivotData (q T D K x : PTm k) : PTm k := pairVector 4 ![q,T,D,K,x]
private def field (x : PTm k) (i : Fin 5) : PTm k := pairVectorField 4 x i

ipra_subst pivotData [pairVector, subst_pairT]

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 5) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 4 x i

private theorem field_at (q T D K x : PTm k) (i : Fin 5) :
    Γ ⊢[PRAAx] field (pivotData q T D K x) i ≐ ![q,T,D,K,x] i :=
  pairVectorField_eq 4 ![q,T,D,K,x] (.eqRefl _) i

private def pivotWeight : PTm 2 := inst2 signBody (var 0) (field (var 1) 4)

private def pivotProduct : PTm 2 :=
  productVector (field (var 1) 0) (field (var 1) 1) (field (var 1) 2) (field (var 1) 3)
    (inst2 productBody (var 0) (field (var 1) 4))

private theorem pivot_weight_at (q T D K x s : PTm k) :
    Γ ⊢[PRAAx] inst2 pivotWeight s (pivotData q T D K x) ≐ inst2 signBody s x := by
  change Γ ⊢[PRAAx] Syn.subst ![s, pivotData q T D K x] (inst2 signBody (var 0) (field (var 1) 4)) ≐ _
  simp only [subst_inst2, subst_field, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrInst2 signBody (.eqRefl s) (field_at q T D K x 4)

private theorem pivot_product_at (q T D K x s : PTm k) :
    Γ ⊢[PRAAx] inst2 pivotProduct s (pivotData q T D K x) ≐ productVector q T D K (inst2 productBody s x) := by
  change Γ ⊢[PRAAx] Syn.subst ![s, pivotData q T D K x]
    (productVector (field (var 1) 0) (field (var 1) 1) (field (var 1) 2) (field (var 1) 3)
      (inst2 productBody (var 0) (field (var 1) 4))) ≐ _
  simp only [subst_productVector, subst_inst2, subst_field, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (inst2 productBody (var 4) (var 5)) : PTm 6)
    with [field_at q T D K x 0, field_at q T D K x 1, field_at q T D K x 2, field_at q T D K x 3,
      .eqRefl s, field_at q T D K x 4]

private theorem monic_minor_weighted_product (q D F S U A K m : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let q₀ := modulus P
    let T := productTable P C
    let D₀ := width P
    let x := termsData q₀ T D₀ U A m
    Γ ⊢[PRAAx] productVector q₀ T D₀ K (residueDeterminant q₀ T D₀ U A m) ≐
      weightedVector pivotWeight pivotProduct q₀ D₀ (count m) (pivotData q₀ T D₀ K x) := by
  intro C P q₀ T D₀ x
  refine monic_raw_product_weighted signBody productBody pivotWeight pivotProduct q D F S K (count m) x
    (pivotData q₀ T D₀ K x) hq hD (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (count m)) :: Γ.map Fm.shift
  have weight := pivot_weight_at (Γ := Δ) (Syn.shift q₀) (Syn.shift T) (Syn.shift D₀) (Syn.shift K) (Syn.shift x) (var 0)
  have product := pivot_product_at (Γ := Δ) (Syn.shift q₀) (Syn.shift T) (Syn.shift D₀) (Syn.shift K) (Syn.shift x) (var 0)
  simpa only [Δ, q₀, T, D₀, P, C, Syn.shift, subst_pivotData] using Prf.andI weight.eqSymm product.eqSymm

/-- Each actual last-row block equals its signed pivot times the
determinant of the ordered column-deleted matrix. -/
theorem monic_residue_last_row_block_at (q D F S U A m c l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hc : Γ ⊢[PRAAx] lt c (succ m)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let q₀ := modulus P
    let T := productTable P C
    let D₀ := width P
    (Γ ⊢[PRAAx] lt l D₀) →
    (Γ ⊢[PRAAx] residueLastRowBlock q₀ T D₀ U A m c l ≐
      rem (residueSignBit q₀ (par (m+c)) *
        entry (productVector q₀ T D₀ (cell A m c) (residueDeterminant q₀ T D₀ U (minorTable A m c) m)) l) q₀) := by
  intro C P q₀ T D₀ hl
  let M := minorTable A m c
  let K := cell A m c
  let a := residueSignBit q₀ (par (m+c))
  let x := termsData q₀ T D₀ U M m
  let y := pivotData q₀ T D₀ K x
  let f := coordinateBody pivotWeight pivotProduct
  have positive : Γ ⊢[PRAAx] le one q₀ := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have weighted := monic_minor_weighted_product q D F S U M K m (le_trans le_one_two hq) hD
  have value := (weighted_vector_at pivotWeight pivotProduct q₀ D₀ (count m) y l hl).eqSymm.eqTrans
    (entry_congr weighted.eqSymm (.eqRefl l))
  refine (residue_last_row_block_scale_sum_at f q₀ T D₀ U A m c l a (pairT y l) positive ?_).eqTrans
    (congrAp2 remF (congrMul (.eqRefl a) value) (.eqRefl q₀))
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift (count m)) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let D' := Syn.shift D
  let F' := Syn.shift F
  let S' := Syn.shift S
  let U' := Syn.shift U
  let A' := Syn.shift A
  let m' := Syn.shift m
  let c' := Syn.shift c
  let l' := Syn.shift l
  let r : PTm (k+1) := var 0
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let q₀' := modulus P'
  let T' := productTable P' C'
  let D₀' := width P'
  let M' := minorTable A' m' c'
  let K' := cell A' m' c'
  let x' := termsData q₀' T' D₀' U' M' m'
  let y' := pivotData q₀' T' D₀' K' x'
  let a' := residueSignBit q₀' (par (m'+c'))
  let b' := HeckeColengthResidueDeterminant.signTerm q₀' m' r
  let z' := productVector q₀' T' D₀' K' (productTerm q₀' T' D₀' U' M' m' r)
  have live : Δ ⊢[PRAAx] lt r (count m') := by
    simpa only [Δ, m', Syn.shift, subst_count] using (Prf.hyp0 : Δ ⊢[PRAAx] lt r (Syn.shift (count m)))
  have hc' : Δ ⊢[PRAAx] lt c' (succ m') := by
    simpa only [Δ, c', m', Syn.shift, ConciseIPRA.PTm.subst_succ] using (Order.shift_lt hc).wk
  have hF' : Δ ⊢[PRAAx] lt F' (pw q' D') := by
    simpa only [Δ, q', D', F', Syn.shift, pw, subst_ap2] using (Order.shift_lt hF).wk
  have cofactor := monic_residue_minor_signed_term q' D' F' S' U' A' m' c' r l'
    (shift_two_le hq).wk (Order.shift_one_le hD).wk hF' hc' live
  have weight : Δ ⊢[PRAAx] inst2 pivotWeight r y' ≐ b' :=
    (pivot_weight_at q₀' T' D₀' K' x' r).eqTrans (sign_body_at q₀' T' D₀' U' M' m' r)
  have prod' : Δ ⊢[PRAAx] inst2 pivotProduct r y' ≐ z' :=
    (pivot_product_at (Γ := Δ) q₀' T' D₀' K' x' r).eqTrans
      (by
        unfold z'
        ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
          with [.eqRefl q₀', .eqRefl T', .eqRefl D₀', .eqRefl K', product_body_at q₀' T' D₀' U' M' m' r])
  have read : Δ ⊢[PRAAx] inst2 f r (pairT y' l') ≐ b' * entry z' l' :=
    (coordinate_body_at pivotWeight pivotProduct y' r l').eqTrans
      (congrMul weight (entry_congr prod' (.eqRefl l')))
  have finish := cofactor.eqTrans
    (congrAp2 remF ((mul_assoc a' b' (entry z' l')).eqTrans (congrMul (.eqRefl a') read.eqSymm)) (.eqRefl q₀'))
  simpa only [Δ, r, q', D', F', S', U', A', m', c', l', C', P', q₀', T', D₀', M', K', x', y', a',
    a, x, y, K, M, q₀, T, D₀, P, C, Syn.shift, modulus, width, subst_fstT, subst_sndT, subst_pairT,
    subst_rawPacketFromTensor, subst_monicProductWord, subst_productTable, subst_termsData,
    subst_minorTable, subst_cell, subst_pivotData, subst_residueSignBit, par, subst_ap1, PTm.subst_add,
    PTm.subst_mul, subst_count] using finish

/-- When the selected column is zero above the last row, the original
monic determinant coordinate is the signed pivot times the determinant
of the actual ordered smaller residue table. -/
theorem monic_residue_one_column_laplace (q D F S U A m c l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hc : Γ ⊢[PRAAx] lt c (succ m)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let q₀ := modulus P
    let T := productTable P C
    let D₀ := width P
    (Γ ⊢[PRAAx] lt l D₀) →
    (Γ ⊢[PRAAx] clearedBeforeLastRow A m c D₀) →
    (Γ ⊢[PRAAx] entry (residueDeterminant q₀ T D₀ U A (succ m)) l ≐
      rem (residueSignBit q₀ (par (m+c)) *
        entry (productVector q₀ T D₀ (cell A m c) (residueDeterminant q₀ T D₀ U (minorTable A m c) m)) l) q₀) := by
  intro C P q₀ T D₀ hl cleared
  exact (residue_determinant_one_minor_block_at q₀ T D₀ U A m c l hc hl cleared).eqTrans
    (monic_residue_last_row_block_at q D F S U A m c l hq hD hF hc hl)

/-- The signed last-row cofactor product at one residue coordinate. -/
def residueLastRowCofactor (q T D U A m l c : PTm k) : PTm k :=
  residueSignBit q (par (m+c)) *
    entry (productVector q T D (cell A m c) (residueDeterminant q T D U (minorTable A m c) m)) l

ipra_subst residueLastRowCofactor [subst_residueSignBit, par, subst_ap1, PTm.subst_add, PTm.subst_mul,
  subst_entry, subst_productVector, subst_cell, subst_residueDeterminant, subst_minorTable]

private def lastRowData (q T D U A m l : PTm k) : PTm k := pairVector 6 ![q,T,D,U,A,m,l]

ipra_subst lastRowData [pairVector, subst_pairT]

private def lastRowBody : PTm 2 :=
  let x := var 1
  residueLastRowCofactor (pairVectorField 6 x 0) (pairVectorField 6 x 1) (pairVectorField 6 x 2)
    (pairVectorField 6 x 3) (pairVectorField 6 x 4) (pairVectorField 6 x 5) (pairVectorField 6 x 6) (var 0)

private theorem last_row_body_at (q T D U A m l c : PTm k) :
    Γ ⊢[PRAAx] inst2 lastRowBody c (lastRowData q T D U A m l) ≐ residueLastRowCofactor q T D U A m l c := by
  simp only [lastRowBody, inst2, subst_residueLastRowCofactor, subst_pairVectorField, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let read (i : Fin 7) : Γ ⊢[PRAAx] pairVectorField 6 (lastRowData q T D U A m l) i ≐ ![q,T,D,U,A,m,l] i :=
    pairVectorField_eq 6 ![q,T,D,U,A,m,l] (.eqRefl _) i
  ipra_congr (residueLastRowCofactor (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [read 0, read 1, read 2, read 3, read 4, read 5, read 6, .eqRefl c]

/-- Sum an initial segment of the signed products along the last row. -/
def residueLastRowCofactorPrefix (q T D U A m l n : PTm k) : PTm k :=
  ap2 (sumF lastRowBody) n (lastRowData q T D U A m l)

ipra_subst residueLastRowCofactorPrefix [subst_ap2, subst_lastRowData]

theorem residue_last_row_cofactor_prefix_succ (q T D U A m l n : PTm k) :
    Γ ⊢[PRAAx] residueLastRowCofactorPrefix q T D U A m l (succ n) ≐
      residueLastRowCofactorPrefix q T D U A m l n + residueLastRowCofactor q T D U A m l n :=
  (sum_succ' lastRowBody n (lastRowData q T D U A m l)).eqTrans
    (congrAdd (.eqRefl _) (last_row_body_at q T D U A m l n))

/-- Transfer a common scalar from the sum of the actual cofactor
products to the sum of a bounded body representing the same residues. -/
theorem residue_cofactor_prefix_scale (f : PTm 2) (q T D U A m l n a x : PTm k)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift n) ⟶
      rem (residueLastRowCofactor (Syn.shift q) (Syn.shift T) (Syn.shift D)
        (Syn.shift U) (Syn.shift A) (Syn.shift m) (Syn.shift l) (var 0)) (Syn.shift q) ≐
      rem (Syn.shift a * inst2 f (var 0) (Syn.shift x)) (Syn.shift q))) :
    Γ ⊢[PRAAx] rem (residueLastRowCofactorPrefix q T D U A m l n) q ≐
      rem (a * ap2 (sumF f) n x) q := by
  refine rem_sum_factor lastRowBody f n q a (lastRowData q T D U A m l) x hq (.allI (.impI ?_))
  have body := last_row_body_at (Γ := lt (var 0) (Syn.shift n) :: Γ.map Fm.shift)
    (Syn.shift q) (Syn.shift T) (Syn.shift D) (Syn.shift U) (Syn.shift A) (Syn.shift m) (Syn.shift l) (var 0)
  simpa only [Syn.shift, subst_lastRowData] using
    (congrAp2 remF body (.eqRefl (Syn.shift q))).eqTrans (h.allOpen.wk.impE Prf.hyp0)

/-- Sum the signed cofactor products of all columns of the last row. -/
def residueLastRowCofactorSum (q T D U A m l : PTm k) : PTm k :=
  residueLastRowCofactorPrefix q T D U A m l (succ m)

ipra_subst residueLastRowCofactorSum [subst_residueLastRowCofactorPrefix, ConciseIPRA.PTm.subst_succ]

/-- The determinant of any original monic residue matrix is the signed
sum of all its ordered last-row cofactors. -/
theorem monic_residue_last_row_laplace (q D F S U A m l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let q₀ := modulus P
    let T := productTable P C
    let D₀ := width P
    (Γ ⊢[PRAAx] lt l D₀) →
    (Γ ⊢[PRAAx] entry (residueDeterminant q₀ T D₀ U A (succ m)) l ≐
      rem (residueLastRowCofactorSum q₀ T D₀ U A m l) q₀) := by
  intro C P q₀ T D₀ hl
  have positive := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  refine residue_determinant_last_row_blocks_at lastRowBody q₀ T D₀ U A m l
    (lastRowData q₀ T D₀ U A m l) positive hl (.allI (.impI ?_))
  let q' := Syn.shift q
  let D' := Syn.shift D
  let F' := Syn.shift F
  let S' := Syn.shift S
  let U' := Syn.shift U
  let A' := Syn.shift A
  let m' := Syn.shift m
  let l' := Syn.shift l
  let c : PTm (k+1) := var 0
  let Δ := lt c (succ m') :: Γ.map Fm.shift
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let q₀' := modulus P'
  let T' := productTable P' C'
  let D₀' := width P'
  have live : Δ ⊢[PRAAx] lt c (succ m') := Prf.hyp0
  have hF' : Δ ⊢[PRAAx] lt F' (pw q' D') := by
    simpa only [Δ, q', D', F', Syn.shift, pw, subst_ap2] using (Order.shift_lt hF).wk
  have hl' : Δ ⊢[PRAAx] lt l' D₀' := by
    simpa only [Δ, l', q', D', F', S', D₀', P', C', D₀, P, C, Syn.shift, width, subst_fstT, subst_sndT,
      subst_rawPacketFromTensor, subst_monicProductWord] using (Order.shift_lt hl).wk
  have factor := monic_residue_last_row_block_at q' D' F' S' U' A' m' c l'
    (shift_two_le hq).wk (Order.shift_one_le hD).wk hF' live hl'
  have read := last_row_body_at (Γ := Δ) q₀' T' D₀' U' A' m' l' c
  have value := (congrAp2 remF read (.eqRefl q₀')).eqTrans factor.eqSymm
  simpa only [Δ, c, q', D', F', S', U', A', m', l', q₀', T', D₀', P', C', q₀, T, D₀, P, C,
    Syn.shift, modulus, width, subst_fstT, subst_sndT, subst_rawPacketFromTensor, subst_monicProductWord,
    subst_productTable, subst_lastRowData, ConciseIPRA.PTm.subst_succ] using value

private theorem scalar_product_word (q : PTm k) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] monicProductWord q one zero ≐ one := by
  let C := monicProductWord q one zero
  let x := pw q (zero+zero)
  have positive : Γ ⊢[PRAAx] le one q := le_trans le_one_two hq
  have q1 := pw_one (Γ := Γ) q
  have live : Γ ⊢[PRAAx] lt (zero : PTm k) one := Order.lt_succ_of_le (le_refl zero)
  have FBound : Γ ⊢[PRAAx] lt zero (pw q one) := lt_congr (.eqRefl _) q1.eqSymm positive
  have x1 : Γ ⊢[PRAAx] x ≐ one := (congrAp2 powF (zero_add zero) (.eqRefl q)).eqTrans (pw_zero q)
  have inputBound : Γ ⊢[PRAAx] lt x (pw q one) := lt_congr x1.eqSymm q1.eqSymm hq
  have power : Γ ⊢[PRAAx] monicPowerWord q one zero zero zero ≐ one :=
    (rem_of_low q one one zero x hq FBound inputBound).eqTrans x1
  have onlySlot : Γ ⊢[PRAAx] zero+one*(zero+one*zero) ≐ (zero : PTm k) := by ipra_ring
  have onlyWidth : Γ ⊢[PRAAx] one*one*one ≐ (one : PTm k) := by ipra_ring
  have CBound : Γ ⊢[PRAAx] lt C q :=
    lt_congr (.eqRefl _) ((congrAp2 powF onlyWidth (.eqRefl q)).eqTrans q1)
      (monic_product_word_lt q one zero positive)
  have quotient : Γ ⊢[PRAAx] quo C one ≐ C :=
    Division.quo_eq_mul (.eqRefl one) (one_mul C).eqSymm
  have digitC : Γ ⊢[PRAAx] digit q C zero ≐ C := by
    change Γ ⊢[PRAAx] rem (quo C (pw q zero)) q ≐ C
    exact (congrAp2 remF ((congrAp2 quoF (.eqRefl C) (pw_zero q)).eqTrans quotient) (.eqRefl q)).eqTrans
      (rem_of_lt (Common.pos_of_one_le positive) CBound)
  have digitOne : Γ ⊢[PRAAx] digit q one zero ≐ one :=
    (digit_congr (.eqRefl q) (pw_zero q).eqSymm (.eqRefl zero)).eqTrans
      ((power_digit q zero zero hq).eqTrans (eqb_of_eq (.eqRefl zero)))
  exact digitC.eqSymm.eqTrans ((digit_congr (.eqRefl q) (.eqRefl C) onlySlot.eqSymm).eqTrans
    ((monic_product_word_digit_at q one zero zero zero zero positive (le_refl one) live live live).eqTrans
      ((digit_congr (.eqRefl q) power (.eqRefl zero)).eqTrans digitOne)))

/-- At a nontrivial modulus, the monic quotient by X gives the exact
modulus, width and multiplication table of the literal scalar packet. -/
theorem scalar_monic_tensor_dimensions (R : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one) :
    let C := monicProductWord (modulus R) one zero
    let P := rawPacketFromTensor (modulus R) one C zero
    Γ ⊢[PRAAx] (modulus P ≐ modulus R) ⋏ (width P ≐ width R) ⋏
      (productTable P C ≐ productTable R one) := by
  intro C P
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) (modulus R) one C zero
  have dEq := fields.andE₂.andE₁.eqTrans hD.eqSymm
  have cEq := scalar_product_word (modulus R) hq
  refine .andI fields.andE₁ (.andI dEq ((product_table_dimensions P R C fields.andE₁ dEq).eqTrans ?_))
  ipra_congr (productTable (var 0) (var 1) : PTm 2) with [.eqRefl R, cEq]

/-- The literal rank-one packet using tensor word one has the same
cofactor expansion as the generated monic relation X at that modulus. -/
theorem scalar_residue_last_row_laplace (R U A m : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one) :
    let q := modulus R
    let D := width R
    let T := productTable R one
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U A (succ m)) zero ≐
      rem (residueLastRowCofactorSum q T D U A m zero) q := by
  intro q D T
  let C := monicProductWord q one zero
  let P := rawPacketFromTensor q one C zero
  let q₀ := modulus P
  let D₀ := width P
  let T₀ := productTable P C
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q one C zero
  have compare := scalar_monic_tensor_dimensions R hq hD
  have qEq : Γ ⊢[PRAAx] q₀ ≐ q := compare.andE₁
  have dEq : Γ ⊢[PRAAx] D₀ ≐ D := compare.andE₂.andE₁
  have tableEq : Γ ⊢[PRAAx] T₀ ≐ T := compare.andE₂.andE₂
  have FBound : Γ ⊢[PRAAx] lt zero (pw q one) :=
    lt_congr (.eqRefl _) (pw_one q).eqSymm (le_trans le_one_two hq)
  have live : Γ ⊢[PRAAx] lt zero D₀ :=
    lt_congr (.eqRefl _) fields.andE₂.andE₁.eqSymm (Order.lt_succ_of_le (le_refl zero))
  have eq := monic_residue_last_row_laplace q one zero zero U A m zero hq (le_refl one) FBound live
  have det : Γ ⊢[PRAAx] residueDeterminant q₀ T₀ D₀ U A (succ m) ≐ residueDeterminant q T D U A (succ m) := by
    ipra_congr (residueDeterminant (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [qEq, tableEq, dEq, .eqRefl U, .eqRefl A, .eqRefl (succ m)]
  have cofactor : Γ ⊢[PRAAx] residueLastRowCofactorSum q₀ T₀ D₀ U A m zero ≐
      residueLastRowCofactorSum q T D U A m zero := by
    ipra_congr (residueLastRowCofactorSum (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
      with [qEq, tableEq, dEq, .eqRefl U, .eqRefl A, .eqRefl m, .eqRefl zero]
  exact (entry_congr det.eqSymm (.eqRefl zero)).eqTrans (eq.eqTrans (congrAp2 remF cofactor qEq))

/-- The product in the same scalar packet is the ordinary residue
product of its two coordinates. -/
theorem scalar_residue_product_coordinate (R A B : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus R)) (hD : Γ ⊢[PRAAx] width R ≐ one) :
    let q := modulus R
    let T := productTable R one
    Γ ⊢[PRAAx] entry (productVector q T (width R) A B) zero ≐ rem (entry A zero * entry B zero) q := by
  intro q T
  let D := width R
  have live : Γ ⊢[PRAAx] lt zero D :=
    lt_congr (.eqRefl _) hD.eqSymm (Order.lt_succ_of_le (le_refl zero))
  have point := (product_table_coordinate_at R one zero zero zero live live live)
  have address : Γ ⊢[PRAAx] zero+D*(zero+D*zero) ≐ zero := by ipra_ring
  have digitOne : Γ ⊢[PRAAx] digit q one zero ≐ one :=
    (digit_congr (.eqRefl q) (pw_zero q).eqSymm (.eqRefl zero)).eqTrans
      ((power_digit q zero zero hq).eqTrans (eqb_of_eq (.eqRefl zero)))
  have basis := point.eqTrans ((digit_congr (.eqRefl q) (.eqRefl one) address).eqTrans digitOne)
  exact (product_vector_at q T D A B zero live).eqTrans
    ((product_coordinate_width_one q T D A B zero hD).eqTrans (congrAp2 remF
      ((congrMul (.eqRefl _) basis).eqTrans (by ipra_ring)) (.eqRefl q)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueLaplace
