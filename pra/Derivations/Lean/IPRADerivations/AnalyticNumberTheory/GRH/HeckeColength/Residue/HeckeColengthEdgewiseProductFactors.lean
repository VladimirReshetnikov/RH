import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthEdgewiseProductSum
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixProductFold
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixRelation

/-! Factor the original same-edge double contraction into its
ordinary weight and monomial matrix products. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgewiseProductFactors

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientSum (dotData subst_dotData dotVectorBody dot_vector_body_at)
open HeckeColengthEdgewiseBlock (edgeOf subst_edgeOf weightOf subst_weightOf edgewiseBlock subst_edgewiseBlock
  edgewise_block_same_edge_at edgewise_block_distinct_edges_at edgewise_product_distinct_edges_at)
open HeckeColengthEdgewiseProductSum (splitData subst_splitData splitBody split_body_at
  monic_edgewise_product_same_edge_at)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (zeroVector)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct subst_residueMatrixProduct)
open HeckeColengthResidueMatrixCongruence (equalResidueMatricesDims)
open HeckeColengthResidueMatrixRelation (matrixEntryDimsContext shiftThree matrix_entry_dims_row_bound
  matrix_entry_dims_column_bound matrix_entry_dims_digit_bound matrix_entry_dims_hyp equal_residue_matrices_dims_intro)
open HeckeColengthResidueMatrixProductFold (matrix_product_cell_mul_left)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthResidueVectorSumFold (leftMultiplyData subst_leftMultiplyData leftMultiplySummand left_multiply_summand_at)
open HeckeColengthResidueVectorSumReading (residue_vector_sum_fold_at)

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem product_vector_congr_right (r T d x y y' : PTm k)
    (hy : Γ ⊢[PRAAx] y ≐ y') :
    Γ ⊢[PRAAx] productVector r T d x y ≐ productVector r T d x y' := by
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl r, .eqRefl T, .eqRefl d, .eqRefl x, hy]

private theorem edge_product_column_sum_at (q D F S U V A B H E W i j β l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt (weightOf E W i) H) (hj : Γ ⊢[PRAAx] lt (weightOf E W j) H) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let r := modulus P
    let d := width P
    let T := productTable P C
    let mul := productVector r T d
    let e := edgeOf E W i
    let X := cell (residueMatrixProduct P C (entry U e) (entry V e) H) (weightOf E W i) (weightOf E W j)
    let Y := mul (cell A (rem i W) β) (cell B β (rem j W))
    let data := splitData P C U V A B E W i j l
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] entry (mul X Y) l ≐ rem (ap2 (sumF (colB splitBody)) H (pairT β data)) r) := by
  intro C P r d T mul e X Y data hl
  let y := pairT β data
  let dot := dotData P C (entry U e) (entry V e) (weightOf E W i) (weightOf E W j) zero
  have pos := raw_packet_modulus_positive q D C S hq
  have turn := monic_raw_product_vector_comm q D F S X Y hq hD
  have split := matrix_product_cell_mul_left P C (entry U e) (entry V e) Y H
    (weightOf E W i) (weightOf E W j) pos hi hj
  refine (entry_congr (turn.eqTrans split) (.eqRefl l)).eqTrans
    (residue_vector_sum_fold_at (leftMultiplySummand dotVectorBody) (colB splitBody) r d H
      (leftMultiplyData r T d Y dot) y l pos hl ?_)
  ipra_enter [_hh] with [hq, hD] using [y, data, C, P, r, d, T, mul, e, Y, dot, modulus, width]
  refine Prf.eqTrans ?_ (entry_congr ((left_multiply_summand_at dotVectorBody _ _ _ _ _ (var 0)).eqTrans
    ((product_vector_congr_right _ _ _ _ _ _ (dot_vector_body_at _ _ _ _ _ _ (var 0) zero)).eqTrans
      (monic_raw_product_vector_comm _ _ _ _ _ _ hq hD))).eqSymm (.eqRefl _))
  rw [inst2_colB]
  exact (congrInst3 splitBody (.eqRefl (var 0)) (fst_pair _ _) (snd_pair _ _)).eqTrans
    (split_body_at _ _ _ _ _ _ _ _ _ _ (var 0) _ _)

private def reducedBody (f : PTm 2) : PTm 2 :=
  rem (inst2 f (var 0) (sndT (var 1))) (fstT (var 1))

private theorem reduced_body_at (f : PTm 2) (i q x : PTm k) :
    Γ ⊢[PRAAx] inst2 (reducedBody f) i (pairT q x) ≐ rem (inst2 f i x) q := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT q x] (reducedBody f) ≐ rem (inst2 f i x) q
  simp only [reducedBody, rem, subst_ap2, subst_inst2, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAp2 remF (congrInst2 f (.eqRefl i) (snd_pair q x)) (fst_pair q x)

private theorem sum_reduced_body (f : PTm 2) (q W x : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (ap2 (sumF (reducedBody f)) W (pairT q x)) q ≐ rem (ap2 (sumF f) W x) q := by
  refine rem_sum_congr (reducedBody f) f (pairT q x) x W (Common.pos_of_one_le hq) ?_
  ipra_enter [_hs] with [hq]
  exact (congrAp2 remF (reduced_body_at f (var 0) _ _) (.eqRefl _)).eqTrans
    (rem_rem' _ (Common.pos_of_one_le hq))

private theorem edge_product_factor_coordinates (q D F S U V A B H E W i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt (weightOf E W i) H) (hj : Γ ⊢[PRAAx] lt (weightOf E W j) H)
    (ha : Γ ⊢[PRAAx] lt (rem i W) W) (hb : Γ ⊢[PRAAx] lt (rem j W) W) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let r := modulus P
    let d := width P
    let T := productTable P C
    let e := edgeOf E W i
    let X := cell (residueMatrixProduct P C (entry U e) (entry V e) H) (weightOf E W i) (weightOf E W j)
    let Y := cell (residueMatrixProduct P C A B W) (rem i W) (rem j W)
    let data := splitData P C U V A B E W i j l
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] entry (productVector r T d X Y) l ≐ rem (ap2 (sumF (pB splitBody)) W (pairT H data)) r) := by
  intro C P r d T e X Y data hl
  let y := pairT H data
  let dot := dotData P C A B (rem i W) (rem j W) zero
  have pos := raw_packet_modulus_positive q D C S hq
  have split := matrix_product_cell_mul_left P C A B X W (rem i W) (rem j W) pos ha hb
  refine (entry_congr split (.eqRefl l)).eqTrans
    ((residue_vector_sum_fold_at (leftMultiplySummand dotVectorBody) (reducedBody (pB splitBody)) r d W
      (leftMultiplyData r T d X dot) (pairT r y) l pos hl ?_).eqTrans
        (sum_reduced_body (pB splitBody) r W y pos))
  ipra_enter [_hb] with [hq, hD, hi, hj, hl] using [y, dot, data, P, C, r, d, T, e, X, modulus, width]
  exact ((reduced_body_at (pB splitBody) (var 0) _ _).eqTrans
    (congrAp2 remF (pB_at splitBody (var 0) _ _) (.eqRefl _))).eqTrans
    ((edge_product_column_sum_at _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) _ hq hD hi hj hl).eqSymm.eqTrans
      ((entry_congr (product_vector_congr_right _ _ _ _ _ _
        (dot_vector_body_at _ _ _ _ _ _ (var 0) zero).eqSymm) (.eqRefl _)).eqTrans
        (entry_congr (left_multiply_summand_at dotVectorBody _ _ _ _ _ (var 0)).eqSymm (.eqRefl _))))

/-- At the same edge, the actual center product equals the product
of the original edge's Schur-weight contraction and its monomial
contraction, in the same packed residue coordinates. -/
theorem monic_edgewise_product_factors_at (q D F S U V A B H E W i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W)
    (hi : Γ ⊢[PRAAx] lt i ((H*E)*W)) (hj : Γ ⊢[PRAAx] lt j ((H*E)*W))
    (same : Γ ⊢[PRAAx] edgeOf E W i ≐ edgeOf E W j) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let n := (H*E)*W
    let L := edgewiseBlock P C U A H E W
    let K := edgewiseBlock P C V B H E W
    let e := edgeOf E W i
    let X := cell (residueMatrixProduct P C (entry U e) (entry V e) H) (weightOf E W i) (weightOf E W j)
    let Y := cell (residueMatrixProduct P C A B W) (rem i W) (rem j W)
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProduct P C L K n) i j) l ≐
      entry (productVector (modulus P) (productTable P C) (width P) X Y) l) := by
  intro C P n L K e X Y hl
  have hw (s : PTm k) (hs : Γ ⊢[PRAAx] lt s n) : Γ ⊢[PRAAx] lt (weightOf E W s) H := by
    have reorder : Γ ⊢[PRAAx] n ≐ W*(E*H) := by
      change Γ ⊢[PRAAx] (H*E)*W ≐ W*(E*H)
      ipra_ring
    exact Division.quo_lt_of_lt_mul (Common.pos_of_one_le hE)
      (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hW) (lt_congr (.eqRefl s) reorder hs))
  have lsum := monic_edgewise_product_same_edge_at q D F S U V A B H E W i j l hq hD hF hE hW hi hj same hl
  have rsum := edge_product_factor_coordinates q D F S U V A B H E W i j l (le_trans le_one_two hq) hD
    (hw i hi) (hw j hj) (rem_lt _ _ hW) (rem_lt _ _ hW) hl
  have reorder := congrAp2 remF (fubini (Γ := Γ) splitBody H W (splitData P C U V A B E W i j l)) (.eqRefl (modulus P))
  exact lsum.eqTrans (reorder.eqTrans rsum.eqSymm)

private def familyData (P C U V H : PTm k) : PTm k := pairVector 4 ![P,C,U,V,H]
ipra_subst familyData [pairVector, subst_pairT]

private def familyField (x : PTm k) (i : Fin 5) : PTm k := pairVectorField 4 x i
private theorem subst_familyField {n : ℕ} (s : Fin k → PTm n) (x : PTm k) (i : Fin 5) :
    Syn.subst s (familyField x i) = familyField (Syn.subst s x) i := subst_pairVectorField s 4 x i

private def familyBody : PTm 2 :=
  let x := var 1
  residueMatrixProduct (familyField x 0) (familyField x 1) (entry (familyField x 2) (var 0))
    (entry (familyField x 3) (var 0)) (familyField x 4)

/-- Each original edge has its own product of two weight matrices. -/
def edgeWeightProducts (P C U V H E : PTm k) : PTm k :=
  sequence familyBody E (familyData P C U V H)
ipra_subst edgeWeightProducts [subst_sequence, subst_familyData]

theorem edge_weight_products_at (P C U V H E e : PTm k) (he : Γ ⊢[PRAAx] lt e E) :
    Γ ⊢[PRAAx] entry (edgeWeightProducts P C U V H E) e ≐
      residueMatrixProduct P C (entry U e) (entry V e) H := by
  refine (sequence_decode familyBody he).eqTrans ?_
  simp only [familyBody, inst2, subst_residueMatrixProduct, subst_familyField, subst_entry, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have read (j : Fin 5) : Γ ⊢[PRAAx] familyField (familyData P C U V H) j ≐ ![P,C,U,V,H] j :=
    pairVectorField_eq 4 ![P,C,U,V,H] (.eqRefl _) j
  ipra_congr (residueMatrixProduct (var 0) (var 1) (entry (var 2) (var 5)) (entry (var 3) (var 5)) (var 4) : PTm 6)
    with [read 0, read 1, read 2, read 3, read 4, .eqRefl e]

/-- The exact packed form of the source's `edgewise_mul`. The
center product is the edgewise tensor of the per-edge weight
products and the common monomial product. -/
theorem monic_edgewise_mul_at (q D F S U V A B H E W i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W)
    (hi : Γ ⊢[PRAAx] lt i ((H*E)*W)) (hj : Γ ⊢[PRAAx] lt j ((H*E)*W)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let n := (H*E)*W
    let L := edgewiseBlock P C U A H E W
    let K := edgewiseBlock P C V B H E W
    let middle := edgewiseBlock P C (edgeWeightProducts P C U V H E) (residueMatrixProduct P C A B W) H E W
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProduct P C L K n) i j) l ≐ entry (cell middle i j) l) := by
  intro C P n L K middle hl
  let e := edgeOf E W i
  let pr := edgeWeightProducts P C U V H E
  let ab := residueMatrixProduct P C A B W
  have he : Γ ⊢[PRAAx] lt e E := rem_lt _ _ hE
  refine .orE (eq_or_ne e (edgeOf E W j)) ?_ ?_
  · let Δ := (e ≐ edgeOf E W j) :: Γ
    have same : Δ ⊢[PRAAx] e ≐ edgeOf E W j := Prf.hyp0
    have left := monic_edgewise_product_factors_at q D F S U V A B H E W i j l hq.wk hD.wk hF.wk
      hE.wk hW.wk hi.wk hj.wk same hl.wk
    have right := edgewise_block_same_edge_at P C pr ab H E W i j hi.wk hj.wk same
    have eq := edge_weight_products_at (Γ := Δ) P C U V H E e he.wk
    let r := modulus P
    let d := width P
    let T := productTable P C
    let a := weightOf E W i
    let b := weightOf E W j
    let Y := cell ab (rem i W) (rem j W)
    have factor : Δ ⊢[PRAAx] productVector r T d (cell (entry pr e) a b) Y ≐
        productVector r T d (cell (residueMatrixProduct P C (entry U e) (entry V e) H) a b) Y := by
      have sameCell : Δ ⊢[PRAAx] cell (entry pr e) a b ≐
          cell (residueMatrixProduct P C (entry U e) (entry V e) H) a b :=
        entry_congr (entry_congr eq (.eqRefl a)) (.eqRefl b)
      ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl r, .eqRefl T, .eqRefl d, sameCell, .eqRefl Y]
    exact left.eqTrans (entry_congr (right.eqTrans factor).eqSymm (.eqRefl l))
  · let Δ := neg (e ≐ edgeOf E W j) :: Γ
    have away : Δ ⊢[PRAAx] neg (e ≐ edgeOf E W j) := Prf.hyp0
    have pos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
    have left := edgewise_product_distinct_edges_at P C U V A B H E W i j l pos.wk hi.wk hj.wk hl.wk away
    have right := edgewise_block_distinct_edges_at P C pr ab H E W i j hi.wk hj.wk away
    have z := zero_coordinates_at (Γ := Δ) (zeroVector P) (width P) l (packed_zero_coordinates (modulus P) (width P)) hl.wk
    exact left.eqTrans (((entry_congr right (.eqRefl l)).eqTrans z).eqSymm)

/-- The full comparison needed by the packed near-inverse receiver,
using the computed product of the original two edgewise factors. -/
theorem monic_edgewise_mul_residues (q D F S U V A B H E W : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let n := (H*E)*W
    let L := edgewiseBlock P C U A H E W
    let K := edgewiseBlock P C V B H E W
    let middle := edgewiseBlock P C (edgeWeightProducts P C U V H E) (residueMatrixProduct P C A B W) H E W
    Γ ⊢[PRAAx] equalResidueMatricesDims (modulus P) (width P) n n
      (residueMatrixProduct P C L K n) middle := by
  intro C P n L K middle
  ipra_enter [hi, hj, hl] with [hq, hD, hF, hE, hW]
    using [C, P, n, L, K, middle, modulus, width, two, one, pw]
  exact congrAp2 remF (monic_edgewise_mul_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hD hF hE hW hi hj hl) (.eqRefl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthEdgewiseProductFactors
