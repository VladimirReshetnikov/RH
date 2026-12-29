import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianCharacteristicColumnRecurrence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalSquareProduct

/-! # Variable-size Cayley–Hamilton over the Gaussian rationals

For any numerical size `m : PTm n` and any `m × m` table `A`, let
`P = GaussianRationalCharacteristicPolynomial.polynomial A m` be the
monic characteristic polynomial `det(zI - A)` in descending degree order.
Evaluating `P(A)` by right-Horner recursion yields a table whose every
entry `cell (rightHorner P A m (succ m)) s l` (`s, l < m`) equals `qzero`. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalCharacteristicPolynomial (polynomial subst_polynomial)
open GaussianRationalFiberVandermonde (table subst_table table_lookup delta subst_delta)
open GaussianRationalHorner (qzero qadd qmul canonical qadd_canonical)
open GaussianRationalLagrangeCardinals (delta_equal)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct scalarDot
  scalar_body_at subst_scalarData product_lookup sum_add_of sum_zero_of_terms deltaSum)
open GaussianRationalPolynomialBuffers (distribute_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSquareProduct (associative_at)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qzero_canonical qmul_zero_left)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P A B H m k r s l u i j : PTm n}

private theorem cell_congr_mat {X Y : PTm n} (h : Γ ⊢[PRAAx] X ≐ Y) (i j : PTm n) :
    Γ ⊢[PRAAx] cell X i j ≐ cell Y i j := by
  ipra_congr (cell (var 0) (var 1) (var 2) : PTm 3) with [h, .eqRefl i, .eqRefl j] using [subst_cell]

private theorem delta_congr_right (i : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] delta i a ≐ delta i b := by
  ipra_congr (delta (var 0) (var 1) : PTm 2) with [.eqRefl i, h] using [subst_delta]

private theorem entry_replacement_congr (A m s r : PTm n) {B₁ B₂ : PTm n}
    (hb : Γ ⊢[PRAAx] B₁ ≐ B₂) :
    Γ ⊢[PRAAx] entry (replacement A B₁ m s) r ≐ entry (replacement A B₂ m s) r := by
  ipra_congr (entry (replacement (var 0) (var 1) (var 2) (var 3)) (var 4) : PTm 5)
    with [.eqRefl A, hb, .eqRefl m, .eqRefl s, .eqRefl r]
    using [Foundations.MasterCertificate.subst_entry, subst_replacement]

private theorem cell_matrixProduct_congr (m i j : PTm n) {X₁ X₂ Y₁ Y₂ : PTm n}
    (hx : Γ ⊢[PRAAx] X₁ ≐ X₂) (hy : Γ ⊢[PRAAx] Y₁ ≐ Y₂) :
    Γ ⊢[PRAAx] cell (matrixProduct X₁ Y₁ m) i j ≐ cell (matrixProduct X₂ Y₂ m) i j := by
  ipra_congr (cell (matrixProduct (var 0) (var 1) (var 2)) (var 3) (var 4) : PTm 5)
    with [hx, hy, .eqRefl m, .eqRefl i, .eqRefl j]
    using [subst_cell, subst_matrixProduct]

private def zeroCellBody : PTm 3 := qzero
def zeroTable (m : PTm n) : PTm n := table zeroCellBody m m zero
ipra_subst zeroTable [subst_table]

theorem zeroTable_lookup (m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (zeroTable m) i j ≐ qzero := by
  simpa only [zeroTable, zeroCellBody, GaussianRationalHorner.subst_qzero] using
    table_lookup zeroCellBody m m zero i j hi hj

private def stepCellBody : PTm 3 :=
  qadd (cell (fstT (var 2)) (var 0) (var 1)) (qmul (delta (var 0) (var 1)) (sndT (var 2)))

def rightHornerStep (P A H m k : PTm n) : PTm n :=
  table stepCellBody m m (pairT (matrixProduct H A m) (entry P k))
ipra_subst rightHornerStep [subst_table, subst_pairT, subst_matrixProduct]

theorem rightHornerStep_lookup (P A H m k i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (rightHornerStep P A H m k) i j ≐
      qadd (cell (matrixProduct H A m) i j) (qmul (delta i j) (entry P k)) := by
  have e := table_lookup stepCellBody m m (pairT (matrixProduct H A m) (entry P k)) i j hi hj
  simp only [stepCellBody, GaussianRationalHorner.subst_qadd, GaussianRationalHorner.subst_qmul,
    subst_cell, subst_delta, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at e
  exact e.eqTrans (qadd_congr (cell_congr_mat (fst_pair _ _) i j)
    (qmul_congr (.eqRefl _) (snd_pair _ _)))

private def rhInit : PTm 1 := zeroTable (sndT (sndT (var 0)))
private def rhStep : PTm 3 :=
  rightHornerStep (fstT (var 2)) (fstT (sndT (var 2))) (var 1) (sndT (sndT (var 2))) (var 0)
private def rhF : PR 2 := rec2 rhInit rhStep

def rightHorner (P A m r : PTm n) : PTm n := ap2 rhF r (pairT P (pairT A m))
ipra_subst rightHorner [subst_pairT]

theorem rightHorner_zero (P A m : PTm n) :
    Γ ⊢[PRAAx] rightHorner P A m zero ≐ zeroTable m := by
  ipra_eval [rightHorner, rhF, rhInit, subst_zeroTable]

theorem rightHorner_succ (P A m r : PTm n) :
    Γ ⊢[PRAAx] rightHorner P A m (succ r) ≐
      rightHornerStep P A (rightHorner P A m r) m r := by
  ipra_eval [rightHorner, rhF, rhStep, subst_rightHornerStep]

theorem rightHorner_canonical (P A m r i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] canonical (cell (rightHorner P A m r) i j) := by
  ipra_cases (zero_or_succ r) as [hz, hs] with [hi, hj]
  · ipra_rw [hz, rightHorner_zero] using [subst_cell]
    exact GaussianRationalHorner.canonical_congr (zeroTable_lookup m i j hi hj) qzero_canonical
  · ipra_rw [hs, rightHorner_succ] using [subst_cell]
    exact GaussianRationalHorner.canonical_congr
      (rightHornerStep_lookup P A (rightHorner P A m (pred r)) m (pred r) i j hi hj)
      (qadd_canonical _ _)

private def powMulInit : PTm 1 := fstT (sndT (var 0))
private def powMulStep : PTm 3 := matrixProduct (fstT (var 2)) (var 1) (sndT (sndT (var 2)))
private def powMulF : PR 2 := rec2 powMulInit powMulStep

def powMul (A B m t : PTm n) : PTm n := ap2 powMulF t (pairT A (pairT B m))
ipra_subst powMul [subst_pairT]

theorem powMul_zero (A B m : PTm n) : Γ ⊢[PRAAx] powMul A B m zero ≐ B := by
  ipra_eval [powMul, powMulF, powMulInit]

theorem powMul_succ (A B m t : PTm n) :
    Γ ⊢[PRAAx] powMul A B m (succ t) ≐ matrixProduct A (powMul A B m t) m := by
  ipra_eval [powMul, powMulF, powMulStep, subst_matrixProduct]

theorem powMul_congr_exp (A B m : PTm n) {t₁ t₂ : PTm n} (ht : Γ ⊢[PRAAx] t₁ ≐ t₂) :
    Γ ⊢[PRAAx] powMul A B m t₁ ≐ powMul A B m t₂ :=
  congrAp2 powMulF ht (.eqRefl _)

private def colScaleBody' : PTm 2 :=
  qmul (cell (fstT (fstT (var 1))) (var 0) (sndT (fstT (var 1)))) (sndT (var 1))

private theorem rightHornerStep_mul_at (P A H B m k s : PTm n) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] cell (matrixProduct (rightHornerStep P A H m k) B m) s s ≐
      qadd (cell (matrixProduct H (matrixProduct A B m) m) s s)
        (qmul (cell B s s) (entry P k)) := by
  refine (product_lookup _ B m s s hs hs).eqTrans ?_
  have split : Γ ⊢[PRAAx] scalarDot (rightHornerStep P A H m k) B m s s ≐
      qadd (scalarDot (matrixProduct H A m) B m s s)
        (deltaSum colScaleBody' m s (pairT (pairT B s) (entry P k))) := by
    apply sum_add_of
    ipra_enter [hu] with [hs] using
      [subst_scalarData, subst_rightHornerStep, subst_matrixProduct, subst_pairT]
    ipra_scope u sh Δ shifting [P, A, H, B, m, k, s]
    refine (scalar_body_at _ _ _ _ _).eqTrans ?_
    refine (qmul_congr (rightHornerStep_lookup P' A' H' m' k' s' u hs hu) (.eqRefl _)).eqTrans ?_
    refine (distribute_right _ _ _).eqTrans (qadd_congr (scalar_body_at _ _ _ _ _).eqSymm ?_)
    have dbody : Δ ⊢[PRAAx]
        inst2 (GaussianRationalMatrixFiniteSums.deltaBody colScaleBody') u
          (pairT s' (pairT (pairT B' s') (entry P' k'))) ≐
        qmul (delta s' u) (qmul (cell B' u s') (entry P' k')) := by
      refine (GaussianRationalMatrixFiniteSums.delta_body_at colScaleBody' s' u _).eqTrans
        (qmul_congr (.eqRefl _) ?_)
      ipra_eval [colScaleBody']
    have rearr : Δ ⊢[PRAAx] qmul (qmul (delta s' u) (entry P' k')) (cell B' u s') ≐
        qmul (delta s' u) (qmul (cell B' u s') (entry P' k')) :=
      (qmul_associative _ _ _).eqTrans (qmul_congr (.eqRefl _) (qmul_commutative _ _))
    exact rearr.eqTrans dbody.eqSymm
  have fst := (product_lookup (matrixProduct H A m) B m s s hs hs).eqSymm.eqTrans
    (associative_at H A B m s s hs hs)
  have snd : Γ ⊢[PRAAx] deltaSum colScaleBody' m s (pairT (pairT B s) (entry P k)) ≐
      qmul (cell B s s) (entry P k) := by
    refine (GaussianRationalMatrixFiniteSums.sum_delta colScaleBody' m s
      (pairT (pairT B s) (entry P k)) hs).eqTrans ?_
    have ev : Γ ⊢[PRAAx] inst2 colScaleBody' s (pairT (pairT B s) (entry P k)) ≐
        qmul (cell B s s) (entry P k) := by
      ipra_eval [colScaleBody']
    exact (recode_congr ev).eqTrans (recode_eq _ (GaussianRationalHorner.qmul_canonical _ _))
  exact split.eqTrans (qadd_congr fst snd)

private theorem zeroTable_mul_at (B m s : PTm n) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] cell (matrixProduct (zeroTable m) B m) s s ≐ qzero := by
  refine (product_lookup _ B m s s hs hs).eqTrans (sum_zero_of_terms _ _ _ ?_)
  ipra_enter [hu] with [hs] using [subst_scalarData, subst_zeroTable]
  ipra_scope u sh Δ shifting [B, m, s]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (zeroTable_lookup m' s' u hs hu) (.eqRefl _)).eqTrans (qmul_zero_left _))

theorem replacement_diagonal (A B m s j r : PTm n)
    (hs : Γ ⊢[PRAAx] lt s m) (hj : Γ ⊢[PRAAx] le j m) (hr : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] entry (replacement A (powMul A B m (monus j r)) m s) r ≐
      cell (matrixProduct (rightHorner (polynomial A m) A m r)
        (powMul A B m (monus j r)) m) s s := by
  ipra_induct_upto r (trivial) using
    [subst_replacement, subst_powMul, subst_matrixProduct, subst_rightHorner, subst_polynomial]
  · exact (replacement_zero A (powMul A B m (monus j zero)) hs).eqTrans
      ((cell_matrixProduct_congr m s s (rightHorner_zero (polynomial A m) A m) (.eqRefl _)).eqTrans
        (zeroTable_mul_at _ m s hs)).eqSymm
  · ipra_step [ih, hlt] with [hs, hj, hr] using
      [subst_replacement, subst_powMul, subst_matrixProduct, subst_rightHorner, subst_polynomial]
    ipra_scope r sh Δ shifting [A, B, m, s, j]
    have hjt : Δ ⊢[PRAAx] lt r j' := lt_of_lt_of_le hlt hr
    have hmt : Δ ⊢[PRAAx] lt r m' := lt_of_lt_of_le hjt hj
    have hpow : Δ ⊢[PRAAx] powMul A' B' m' (monus j' r) ≐
        matrixProduct A' (powMul A' B' m' (monus j' (succ r))) m' :=
      (powMul_congr_exp A' B' m' (Common.monus_succ_of_lt hjt)).eqTrans (powMul_succ _ _ _ _)
    have ih' := (entry_replacement_congr A' m' s' r hpow).eqSymm.eqTrans
      (ih.eqTrans (cell_matrixProduct_congr m' s' s' (.eqRefl _) hpow))
    have stepR := replacement_coeff_step A' (powMul A' B' m' (monus j' (succ r))) hs hmt
    have stepH := (cell_matrixProduct_congr m' s' s' (rightHorner_succ _ _ _ _) (.eqRefl _)).eqTrans
      (rightHornerStep_mul_at (polynomial A' m') A'
        (rightHorner (polynomial A' m') A' m' r)
        (powMul A' B' m' (monus j' (succ r))) m' r s' hs)
    exact stepR.eqTrans ((qadd_congr ih' (.eqRefl _)).eqTrans stepH.eqSymm)

theorem replacement_eq_rightHorner_dot (A B m s j : PTm n)
    (hs : Γ ⊢[PRAAx] lt s m) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] entry (replacement A B m s) j ≐
      cell (matrixProduct (rightHorner (polynomial A m) A m j) B m) s s := by
  have d := replacement_diagonal A B m s j j hs hj (le_refl j)
  have h0 : Γ ⊢[PRAAx] powMul A B m (monus j j) ≐ B :=
    (powMul_congr_exp A B m (monus_self j)).eqTrans (powMul_zero A B m)
  exact (entry_replacement_congr A m s j h0).eqSymm.eqTrans
    (d.eqTrans (cell_matrixProduct_congr m s s (.eqRefl _) h0))

theorem rightHorner_mul_vanishes (A B m s : PTm n) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] cell (matrixProduct (rightHorner (polynomial A m) A m (succ m)) B m) s s ≐ qzero := by
  have ih := (replacement_eq_rightHorner_dot A (matrixProduct A B m) m s m hs (le_refl m)).eqSymm
  have stepH := (cell_matrixProduct_congr m s s
    (rightHorner_succ (polynomial A m) A m m) (.eqRefl B)).eqTrans
    (rightHornerStep_mul_at (polynomial A m) A
      (rightHorner (polynomial A m) A m m) B m m s hs)
  exact stepH.eqTrans ((qadd_congr ih (.eqRefl _)).eqTrans (replacement_terminal A B hs))

private def unitCellBody : PTm 3 :=
  qmul (delta (var 0) (fstT (var 2))) (delta (var 1) (sndT (var 2)))
def unitTable (l s m : PTm n) : PTm n := table unitCellBody m m (pairT l s)
ipra_subst unitTable [subst_table, subst_pairT]

theorem unitTable_lookup (l s m i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (unitTable l s m) i j ≐ qmul (delta i l) (delta j s) := by
  have e := table_lookup unitCellBody m m (pairT l s) i j hi hj
  simp only [unitCellBody, GaussianRationalHorner.subst_qmul, subst_delta, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at e
  exact e.eqTrans (qmul_congr (delta_congr_right i (fst_pair _ _)) (delta_congr_right j (snd_pair _ _)))

private def rowPickBody : PTm 2 := cell (fstT (var 1)) (sndT (var 1)) (var 0)

theorem unitTable_mul_at (X l s m : PTm n) (hl : Γ ⊢[PRAAx] lt l m) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] cell (matrixProduct X (unitTable l s m) m) s s ≐ recode (cell X s l) := by
  refine (product_lookup X (unitTable l s m) m s s hs hs).eqTrans ?_
  have eqD : Γ ⊢[PRAAx] scalarDot X (unitTable l s m) m s s ≐
      deltaSum rowPickBody m l (pairT X s) := by
    ipra_qsum_congr [hu] with [hs] using [scalarDot, subst_scalarData, deltaSum, subst_unitTable]
    ipra_scope u sh Δ shifting [X, l, s, m]
    have ucol := (unitTable_lookup l' s' m' u s' hu hs).eqTrans
      ((qmul_congr (.eqRefl _) (delta_equal s' s' (.eqRefl _))).eqTrans
        (qmul_one_right _ (GaussianRationalFiberVandermonde.delta_canonical _ _)))
    have hdelta := GaussianScalarDeterminantRowRank.swap_delta (Γ := Δ) u l'
    have hrow : Δ ⊢[PRAAx] inst2 rowPickBody u (pairT X' s') ≐ cell X' s' u := by
      ipra_eval [rowPickBody, subst_cell]
    exact (scalar_body_at _ _ _ _ _).eqTrans
      ((qmul_commutative _ _).eqTrans
        (qmul_congr (ucol.eqTrans hdelta) hrow.eqSymm))
  have hev : Γ ⊢[PRAAx] inst2 rowPickBody l (pairT X s) ≐ cell X s l := by
    ipra_eval [rowPickBody, subst_cell]
  exact eqD.eqTrans
    ((GaussianRationalMatrixFiniteSums.sum_delta rowPickBody m l (pairT X s) hl).eqTrans
      (recode_congr hev))

/-- Variable-size Cayley–Hamilton over `ℚ(i)`: every entry `(s, l)` (`s, l < m`)
of the right-Horner evaluation of `det(zI - A)` at `A` vanishes. -/
theorem cayley_hamilton_cell (A m s l : PTm n)
    (hs : Γ ⊢[PRAAx] lt s m) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] cell (rightHorner (polynomial A m) A m (succ m)) s l ≐ qzero := by
  have hc := rightHorner_canonical (polynomial A m) A m (succ m) s l hs hl
  exact (recode_eq _ hc).eqSymm.eqTrans
    ((unitTable_mul_at _ l s m hl hs).eqSymm.eqTrans
      (rightHorner_mul_vanishes A (unitTable l s m) m s hs))

#print axioms zeroTable_lookup
#print axioms rightHornerStep_lookup
#print axioms rightHorner_zero
#print axioms rightHorner_succ
#print axioms rightHorner_canonical
#print axioms powMul_zero
#print axioms powMul_succ
#print axioms replacement_diagonal
#print axioms replacement_eq_rightHorner_dot
#print axioms rightHorner_mul_vanishes
#print axioms unitTable_lookup
#print axioms unitTable_mul_at
#print axioms cayley_hamilton_cell

end LeanProofs.IPRA.Analysis.GaussianCharacteristicVariation
