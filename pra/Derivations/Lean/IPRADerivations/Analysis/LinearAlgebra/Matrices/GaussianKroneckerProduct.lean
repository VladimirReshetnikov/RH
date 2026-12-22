import IPRADerivations.Core.Chain
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapRank

/-! # Rectangular Kronecker products of Gaussian rational matrices

`isKron` describes the entries of a table without requiring a particular code.
The mixed-product law `rightMap_of_isKron` therefore applies both to the
Gaussian table `kron` and to a rational table after entrywise embedding. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.GaussianKroneckerProduct

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalFiniteSum (multiply_body_at sum_multiply)
open GaussianRationalBlockSums (block_body_at sum_blocks)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at subst_scalarData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kronProduct (A B m2 n2 r c : PTm n) : PTm n :=
  qmul (cell A (quo r m2) (quo c n2)) (cell B (rem r m2) (rem c n2))

def kronBody : PTm 3 :=
  kronProduct (fstT (fstT (var 2))) (sndT (fstT (var 2)))
    (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

def kron (A B m1 n1 m2 n2 : PTm n) : PTm n :=
  table kronBody (m1 * m2) (n1 * n2) (pairT (pairT A B) (pairT m2 n2))

def isKronRow (K A B n1 m2 n2 i1 : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m2) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift n1)) ⟶
      .all (lt (var 0) (Syn.shift (Syn.shift (Syn.shift n2))) ⟶
        cell (Syn.shift (Syn.shift (Syn.shift K)))
          (Syn.shift (Syn.shift (Syn.shift m2)) * Syn.shift (Syn.shift (Syn.shift i1)) + var 2)
          (Syn.shift (Syn.shift (Syn.shift n2)) * var 1 + var 0) ≐
        qmul (cell (Syn.shift (Syn.shift (Syn.shift A))) (Syn.shift (Syn.shift (Syn.shift i1))) (var 1))
             (cell (Syn.shift (Syn.shift (Syn.shift B))) (var 2) (var 0)))))

def isKron (K A B m1 n1 m2 n2 : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m1) ⟶
    isKronRow (Syn.shift K) (Syn.shift A) (Syn.shift B)
      (Syn.shift n1) (Syn.shift m2) (Syn.shift n2) (var 0))

ipra_subst kronProduct [subst_qmul, subst_cell, subst_ap2]
ipra_subst kron [subst_table, subst_pairT, PTm.subst_mul]
ipra_subst isKronRow [PTm.subst_mul, PTm.subst_add]
ipra_subst isKron

theorem kron_lt_mul {i1 m1 i2 m2 : PTm n}
    (hi1 : Γ ⊢[PRAAx] lt i1 m1) (hi2 : Γ ⊢[PRAAx] lt i2 m2) :
    Γ ⊢[PRAAx] lt (m2 * i1 + i2) (m1 * m2) :=
  lt_congr (congrAdd (mul_comm i1 m2) (.eqRefl i2)) (.eqRefl _) (Order.mul_add_lt_mul hi1 hi2)

theorem kron_read (A B m1 n1 m2 n2 i1 i2 j1 j2 : PTm n)
    (hi1 : Γ ⊢[PRAAx] lt i1 m1) (hi2 : Γ ⊢[PRAAx] lt i2 m2)
    (hj1 : Γ ⊢[PRAAx] lt j1 n1) (hj2 : Γ ⊢[PRAAx] lt j2 n2) :
    Γ ⊢[PRAAx] cell (kron A B m1 n1 m2 n2) (m2 * i1 + i2) (n2 * j1 + j2) ≐
      qmul (cell A i1 j1) (cell B i2 j2) := by
  have hr := kron_lt_mul hi1 hi2
  have hc := kron_lt_mul hj1 hj2
  have hLook : Γ ⊢[PRAAx] cell (kron A B m1 n1 m2 n2) (m2 * i1 + i2) (n2 * j1 + j2) ≐
      kronProduct A B m2 n2 (m2 * i1 + i2) (n2 * j1 + j2) := by
    ipra_table hr hc [kronBody, subst_kronProduct]
  have hQR := div_mod_unique_at (Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hi2))
    (.eqRefl (m2 * i1 + i2)) hi2
  have hQC := div_mod_unique_at (Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) hj2))
    (.eqRefl (n2 * j1 + j2)) hj2
  exact hLook.eqTrans (qmul_congr
    (GaussianScalarColumnSelection.cell_congr (.eqRefl A) hQR.andE₁ hQC.andE₁)
    (GaussianScalarColumnSelection.cell_congr (.eqRefl B) hQR.andE₂ hQC.andE₂))

theorem kron_isKron (A B m1 n1 m2 n2 : PTm n) :
    Γ ⊢[PRAAx] isKron (kron A B m1 n1 m2 n2) A B m1 n1 m2 n2 := by
  unfold isKron
  ipra_enter [hi1] using [subst_kron, subst_isKronRow]
  unfold isKronRow
  ipra_enter [hi2, hj1, hj2] with [hi1] using [subst_kron, subst_cell, subst_qmul]
  exact kron_read _ _ _ _ _ _ _ _ _ _ hi1 hi2 hj1 hj2

theorem isKron_read {K A B m1 n1 m2 n2 i1 i2 j1 j2 : PTm n}
    (h : Γ ⊢[PRAAx] isKron K A B m1 n1 m2 n2)
    (hi1 : Γ ⊢[PRAAx] lt i1 m1) (hi2 : Γ ⊢[PRAAx] lt i2 m2)
    (hj1 : Γ ⊢[PRAAx] lt j1 n1) (hj2 : Γ ⊢[PRAAx] lt j2 n2) :
    Γ ⊢[PRAAx] cell K (m2 * i1 + i2) (n2 * j1 + j2) ≐ qmul (cell A i1 j1) (cell B i2 j2) := by
  ipra_elim h at i1 with [hi1] using [isKron]
    at i2 with [hi2] using [isKronRow, subst_cell, subst_qmul, Syn.subst_up_shift]
    at j1 with [hj1] using [subst_cell, subst_qmul, Syn.subst_up_shift]
    at j2 with [hj2] using [subst_cell, subst_qmul]

theorem lt_factor_right {r m1 m2 : PTm n} (hr : Γ ⊢[PRAAx] lt r (m1 * m2)) :
    Γ ⊢[PRAAx] m2 ≐ succ (pred m2) :=
  Common.pos_of_one_le (OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ r) hr))

theorem isKron_at {K A B m1 n1 m2 n2 r c : PTm n}
    (h : Γ ⊢[PRAAx] isKron K A B m1 n1 m2 n2)
    (hr : Γ ⊢[PRAAx] lt r (m1 * m2)) (hc : Γ ⊢[PRAAx] lt c (n1 * n2)) :
    Γ ⊢[PRAAx] cell K r c ≐ qmul (cell A (quo r m2) (quo c n2)) (cell B (rem r m2) (rem c n2)) := by
  have hm2 := lt_factor_right hr
  have hn2 := lt_factor_right hc
  have hdr := div_mod_at (x := r) hm2
  have hdc := div_mod_at (x := c) hn2
  have hqR := Division.quo_lt_of_lt_mul hm2 (lt_congr (.eqRefl r) (mul_comm m1 m2) hr)
  have hqC := Division.quo_lt_of_lt_mul hn2 (lt_congr (.eqRefl c) (mul_comm n1 n2) hc)
  exact ipra_chain [GaussianScalarColumnSelection.cell_congr (.eqRefl K) hdr.andE₁ hdc.andE₁,
    isKron_read h hqR hdr.andE₂ hqC hdc.andE₂]

/-- The mixed-product law for two rectangular Kronecker products. -/
theorem rightMap_of_isKron {K1 K2 A1 A2 B1 B2 m1 t1 n1 m2 t2 n2 : PTm n}
    (h1 : Γ ⊢[PRAAx] isKron K1 A1 A2 m1 t1 m2 t2)
    (h2 : Γ ⊢[PRAAx] isKron K2 B1 B2 t1 n1 t2 n2) :
    Γ ⊢[PRAAx] isKron (rightMap K1 K2 (m1 * m2) (t1 * t2) (n1 * n2))
      (rightMap A1 B1 m1 t1 n1) (rightMap A2 B2 m2 t2 n2) m1 n1 m2 n2 := by
  unfold isKron isKronRow
  ipra_enter [hi1, hi2, hj1, hj2] with [h1, h2]
    using [subst_isKron, subst_rightMap, subst_cell, subst_qmul, PTm.subst_mul, PTm.subst_add]
  let s4 (t : PTm n) : PTm (n + 4) := Syn.shift (Syn.shift (Syn.shift (Syn.shift t)))
  let r := s4 m2 * var 3 + var 2
  let c := s4 n2 * var 1 + var 0
  have hr := kron_lt_mul hi1 hi2
  have hc := kron_lt_mul hj1 hj2
  have hProd := right_map_cell (s4 K1) (s4 K2) (s4 m1 * s4 m2) (s4 t1 * s4 t2) (s4 n1 * s4 n2) r c hr hc
  let C := cell (rightMap (s4 A2) (s4 B2) (s4 m2) (s4 t2) (s4 n2)) (var 2) (var 0)
  have hProdA := right_map_cell (s4 A1) (s4 B1) (s4 m1) (s4 t1) (s4 n1) (var 3) (var 1) hi1 hj1
  refine ipra_chain [hProd,
    GaussianRationalFiniteSum.sum_index_congr scalarBody (mul_comm (s4 t1) (s4 t2)) (.eqRefl _),
    sum_blocks scalarBody (s4 t2) (s4 t1) _, ?_,
    sum_multiply scalarBody C (s4 t1) (scalarData (s4 A1) (s4 B1) (var 3) (var 1)),
    qmul_commutative C _, ← qmul_congr hProdA (.eqRefl C)]
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ (s4 t1) _ _ ?_
  ipra_enter [hk1] with [hi1, hi2, hj1, hj2, h1, h2]
    using [r, c, C, s4, subst_inst2, subst_pairT, PTm.subst_mul, PTm.subst_add,
      subst_scalarData, subst_cell, subst_rightMap, subst_isKron]
  let s5 (t : PTm n) : PTm (n + 5) := Syn.shift (s4 t)
  let r5 := s5 m2 * var 4 + var 3
  let c5 := s5 n2 * var 2 + var 1
  let C5 := cell (rightMap (s5 A2) (s5 B2) (s5 m2) (s5 t2) (s5 n2)) (var 3) (var 1)
  let fac := qmul (cell (s5 A1) (var 4) (var 0)) (cell (s5 B1) (var 0) (var 2))
  have hProdB := right_map_cell (s5 A2) (s5 B2) (s5 m2) (s5 t2) (s5 n2) (var 3) (var 1) hi2 hj2
  refine ipra_chain [block_body_at scalarBody (s5 t2) (var 0) (scalarData (s5 K1) (s5 K2) r5 c5),
    ?_, sum_multiply scalarBody fac (s5 t2) (scalarData (s5 A2) (s5 B2) (var 3) (var 1)),
    ← qmul_congr (.eqRefl fac) hProdB, qmul_commutative fac C5,
    ← qmul_congr (.eqRefl C5) (scalar_body_at (s5 A1) (s5 B1) (var 4) (var 2) (var 0)),
    ← multiply_body_at scalarBody C5 (var 0) _]
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ (s5 t2) _ _ ?_
  ipra_enter [hk2] with [hi1, hi2, hj1, hj2, hk1, h1, h2]
    using [r5, c5, fac, s5, s4, subst_inst2, subst_pairT, PTm.subst_mul, PTm.subst_add,
      subst_scalarData, subst_cell, subst_qmul, subst_isKron]
  let s6 (t : PTm n) : PTm (n + 6) := Syn.shift (s5 t)
  let r6 := s6 m2 * var 5 + var 4
  let c6 := s6 n2 * var 3 + var 2
  let fac6 := qmul (cell (s6 A1) (var 5) (var 1)) (cell (s6 B1) (var 1) (var 3))
  exact ipra_chain [inst2_offB_pair scalarBody (var 0) (s6 t2 * var 1)
      (scalarData (s6 K1) (s6 K2) r6 c6),
    scalar_body_at (s6 K1) (s6 K2) r6 c6 (s6 t2 * var 1 + var 0),
    qmul_congr (isKron_read h1 hi1 hi2 hk1 hk2) (isKron_read h2 hk1 hk2 hj1 hj2),
    qmul_shuffle _ _ _ _,
    ← qmul_congr (.eqRefl fac6) (scalar_body_at (s6 A2) (s6 B2) (var 4) (var 2) (var 0)),
    ← multiply_body_at scalarBody fac6 (var 0) _]

#print axioms kron_isKron
#print axioms rightMap_of_isKron

end LeanProofs.IPRA.Analysis.GaussianKroneckerProduct
