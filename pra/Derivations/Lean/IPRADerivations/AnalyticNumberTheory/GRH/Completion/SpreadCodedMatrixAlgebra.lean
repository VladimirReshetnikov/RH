import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPullAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarIdentityDeterminant
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Variable-rank matrix algebra (`matAdd`, `matSub`, `matScale`, `matId`)
over coded Gaussian rational tables of arbitrary dimensions `M × N`, with
bounded matrix equality reflection (`sameBit`), `rightMap` bilinearity,
two-sided identity laws, and adjoint/self-adjointness closure. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedReflection (allB all_cases all_elim all_intro eqb_cases one_ne_zero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_add point_sub point_mul point_zero point_one point_congr
  point_canonical subst_point)
open GaussianRationalFiberVandermonde (table subst_table table_lookup delta delta_canonical subst_delta)
open GaussianRationalHorner (qzero qadd qmul canonical qadd_canonical qmul_canonical subst_qadd subst_qmul)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalMetric (qsub subst_qsub qsub_canonical)
open GaussianRationalRightInverseRank (identityCells identityRow subst_identityRow subst_identityCells identity_dot)
open GaussianRationalRightMapComposition (columnVector column_vector_at dot_column)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_canonical qadd_congr qmul_congr qsub_congr)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarIdentityDeterminant (identityTable subst_identityTable identity_lookup)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq)
open SpreadMatrixTrace (same row subst_same subst_row read flip chain pre post assoc star reverse_product)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at involution)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Definitions and Substitution Rules -/

private def matAddBody : PTm 3 :=
  qadd (cell (fstT (var 2)) (var 0) (var 1)) (cell (sndT (var 2)) (var 0) (var 1))

private def matSubBody : PTm 3 :=
  qsub (cell (fstT (var 2)) (var 0) (var 1)) (cell (sndT (var 2)) (var 0) (var 1))

private def matScaleBody : PTm 3 :=
  qmul (fstT (var 2)) (cell (sndT (var 2)) (var 0) (var 1))

def matAdd (A B M N : PTm n) : PTm n := table matAddBody M N (pairT A B)
def matSub (A B M N : PTm n) : PTm n := table matSubBody M N (pairT A B)
def matScale (c A M N : PTm n) : PTm n := table matScaleBody M N (pairT c A)
def matId (N : PTm n) : PTm n := identityTable N

ipra_subst matAdd
ipra_subst matSub
ipra_subst matScale
ipra_subst matId

def canonicalRow (A N i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ canonical (cell (Syn.shift A) (Syn.shift i) (var 0)))

def canonicalCells (A M N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶ canonicalRow (Syn.shift A) (Syn.shift N) (var 0))

ipra_subst canonicalRow [Syn.subst_shift, Syn.shift_subst, GaussianRationalHorner.subst_canonical]
ipra_subst canonicalCells [Syn.subst_shift, Syn.shift_subst]

private def cellSameBody : PTm 2 :=
  eqb (cell (fstT (fstT (var 1))) (sndT (var 1)) (var 0))
      (cell (sndT (fstT (var 1))) (sndT (var 1)) (var 0))

def rowSameBit (A B N i : PTm n) : PTm n := allB cellSameBody N (pairT (pairT A B) i)

private def rowSameBody : PTm 2 :=
  rowSameBit (fstT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (var 1)) (var 0)

def sameBit (A B M N : PTm n) : PTm n := allB rowSameBody M (pairT (pairT A B) N)

ipra_subst rowSameBit [allB]
ipra_subst sameBit [allB]

/-! ## Entry Lookups, Congruence & Canonicality -/

theorem same_refl (A M N : PTm n) : Γ ⊢[PRAAx] same A A M N := by
  unfold same row
  ipra_enter [hi,hj]
  exact .eqRefl _

theorem matAdd_at (A B M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (matAdd A B M N) i j ≐ qadd (cell A i j) (cell B i j) := by
  refine (table_lookup matAddBody M N (pairT A B) i j hi hj).eqTrans ?_
  simp only [matAddBody,subst_qadd,subst_cell,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  exact qadd_congr (cell_congr (fst_pair _ _) (.eqRefl _) (.eqRefl _))
    (cell_congr (snd_pair _ _) (.eqRefl _) (.eqRefl _))

theorem matSub_at (A B M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (matSub A B M N) i j ≐ qsub (cell A i j) (cell B i j) := by
  refine (table_lookup matSubBody M N (pairT A B) i j hi hj).eqTrans ?_
  simp only [matSubBody,subst_qsub,subst_cell,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  exact qsub_congr (cell_congr (fst_pair _ _) (.eqRefl _) (.eqRefl _))
    (cell_congr (snd_pair _ _) (.eqRefl _) (.eqRefl _))

theorem matScale_at (c A M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (matScale c A M N) i j ≐ qmul c (cell A i j) := by
  refine (table_lookup matScaleBody M N (pairT c A) i j hi hj).eqTrans ?_
  simp only [matScaleBody,subst_qmul,subst_cell,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  exact qmul_congr (fst_pair _ _) (cell_congr (snd_pair _ _) (.eqRefl _) (.eqRefl _))

theorem matId_at (N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (matId N) i j ≐ delta i j :=
  identity_lookup N i j hi hj

theorem matAdd_canonical (A B M N : PTm n) : Γ ⊢[PRAAx] canonicalCells (matAdd A B M N) M N := by
  unfold canonicalCells canonicalRow
  ipra_enter [hi,hj] using [subst_matAdd]
  exact GaussianRationalHorner.canonical_congr (matAdd_at _ _ _ _ _ _ hi hj) (qadd_canonical _ _)

theorem matSub_canonical (A B M N : PTm n) : Γ ⊢[PRAAx] canonicalCells (matSub A B M N) M N := by
  unfold canonicalCells canonicalRow
  ipra_enter [hi,hj] using [subst_matSub]
  exact GaussianRationalHorner.canonical_congr (matSub_at _ _ _ _ _ _ hi hj) (qsub_canonical _ _)

theorem matScale_canonical (c A M N : PTm n) : Γ ⊢[PRAAx] canonicalCells (matScale c A M N) M N := by
  unfold canonicalCells canonicalRow
  ipra_enter [hi,hj] using [subst_matScale]
  exact GaussianRationalHorner.canonical_congr (matScale_at _ _ _ _ _ _ hi hj) (qmul_canonical _ _)

theorem matId_canonical (N : PTm n) : Γ ⊢[PRAAx] canonicalCells (matId N) N N := by
  unfold canonicalCells canonicalRow
  ipra_enter [hi,hj] using [subst_matId]
  exact GaussianRationalHorner.canonical_congr (matId_at _ _ _ hi hj) (delta_canonical _ _)

theorem rightMap_canonical (A B M K N : PTm n) :
    Γ ⊢[PRAAx] canonicalCells (rightMap A B M K N) M N := by
  unfold canonicalCells canonicalRow
  ipra_enter [hi,hj] using [subst_rightMap]
  exact GaussianRationalHorner.canonical_congr (right_map_cell _ _ _ _ _ _ _ hi hj)
    (GaussianRationalFiniteSum.sum_canonical _ _ _)

theorem adjoint_canonical (A M N : PTm n) : Γ ⊢[PRAAx] canonicalCells (adjoint A M N) N M := by
  unfold canonicalCells canonicalRow
  ipra_enter [hi,hj] using [subst_adjoint]
  exact GaussianRationalHorner.canonical_congr (adjoint_at _ _ _ _ _ hj hi) (point_canonical _)

theorem canonical_at {A M N i j : PTm n} (h : Γ ⊢[PRAAx] canonicalCells A M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] canonical (cell A i j) := by
  have r : Γ ⊢[PRAAx] canonicalRow A N i := by ipra_elim h at i with [hi] using [canonicalCells,subst_canonicalRow]
  ipra_elim r at j with [hj] using [canonicalRow,subst_cell]

theorem canonical_of_same {A B M N : PTm n} (hab : Γ ⊢[PRAAx] same A B M N)
    (hb : Γ ⊢[PRAAx] canonicalCells B M N) : Γ ⊢[PRAAx] canonicalCells A M N := by
  unfold canonicalCells canonicalRow
  ipra_enter [hi,hj] with [hab,hb] using [subst_same,subst_canonicalCells]
  exact GaussianRationalHorner.canonical_congr (read hab hi hj) (canonical_at hb hi hj)

theorem canonical_of_self_adjoint {T N : PTm n} (h : Γ ⊢[PRAAx] same (adjoint T N N) T N N) :
    Γ ⊢[PRAAx] canonicalCells T N N :=
  canonical_of_same (flip h) (adjoint_canonical T N N)

theorem matAdd_congr {A A' B B' M N : PTm n} (ha : Γ ⊢[PRAAx] same A A' M N)
    (hb : Γ ⊢[PRAAx] same B B' M N) : Γ ⊢[PRAAx] same (matAdd A B M N) (matAdd A' B' M N) M N := by
  unfold same row
  ipra_enter [hi,hj] with [ha,hb] using [subst_same,subst_matAdd]
  exact (matAdd_at _ _ _ _ _ _ hi hj).eqTrans
    ((qadd_congr (read ha hi hj) (read hb hi hj)).eqTrans (matAdd_at _ _ _ _ _ _ hi hj).eqSymm)

theorem matSub_congr {A A' B B' M N : PTm n} (ha : Γ ⊢[PRAAx] same A A' M N)
    (hb : Γ ⊢[PRAAx] same B B' M N) : Γ ⊢[PRAAx] same (matSub A B M N) (matSub A' B' M N) M N := by
  unfold same row
  ipra_enter [hi,hj] with [ha,hb] using [subst_same,subst_matSub]
  exact (matSub_at _ _ _ _ _ _ hi hj).eqTrans
    ((qsub_congr (read ha hi hj) (read hb hi hj)).eqTrans (matSub_at _ _ _ _ _ _ hi hj).eqSymm)

theorem matScale_congr {c c' A A' M N : PTm n} (hc : Γ ⊢[PRAAx] c ≐ c')
    (ha : Γ ⊢[PRAAx] same A A' M N) :
    Γ ⊢[PRAAx] same (matScale c A M N) (matScale c' A' M N) M N := by
  unfold same row
  ipra_enter [hi,hj] with [hc,ha] using [subst_same,subst_matScale]
  exact (matScale_at _ _ _ _ _ _ hi hj).eqTrans
    ((qmul_congr hc (read ha hi hj)).eqTrans (matScale_at _ _ _ _ _ _ hi hj).eqSymm)

/-! ## Same-Bit Reflection for Induction -/

private theorem cellSameBody_at (A B i j : PTm n) :
    Γ ⊢[PRAAx] inst2 cellSameBody j (pairT (pairT A B) i) ≐ eqb (cell A i j) (cell B i j) := by
  let d := pairT (pairT A B) i
  have pA : Γ ⊢[PRAAx] fstT (fstT d) ≐ A := (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
  have pB : Γ ⊢[PRAAx] sndT (fstT d) ≐ B := (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
  have pi : Γ ⊢[PRAAx] sndT d ≐ i := snd_pair _ _
  change Γ ⊢[PRAAx] inst2 cellSameBody j d ≐ eqb (cell A i j) (cell B i j)
  simp only [cellSameBody,inst2,subst_eqb,subst_cell,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (eqb (cell (var 0) (var 2) (var 3)) (cell (var 1) (var 2) (var 3)) : PTm 4)
    with [pA, pB, pi, .eqRefl j]

private theorem rowSameBody_at (A B N i : PTm n) :
    Γ ⊢[PRAAx] inst2 rowSameBody i (pairT (pairT A B) N) ≐ rowSameBit A B N i := by
  let d := pairT (pairT A B) N
  have pA : Γ ⊢[PRAAx] fstT (fstT d) ≐ A := (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)
  have pB : Γ ⊢[PRAAx] sndT (fstT d) ≐ B := (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)
  have pN : Γ ⊢[PRAAx] sndT d ≐ N := snd_pair _ _
  change Γ ⊢[PRAAx] inst2 rowSameBody i d ≐ rowSameBit A B N i
  simp only [rowSameBody,inst2,subst_rowSameBit,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (rowSameBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [pA, pB, pN, .eqRefl i] using [subst_rowSameBit]

theorem row_of_rowSameBit {A B N i : PTm n} (h : Γ ⊢[PRAAx] rowSameBit A B N i ≐ one) :
    Γ ⊢[PRAAx] row A B N i := by
  unfold row
  ipra_enter [hj] with [h] using [subst_rowSameBit]
  have ne0 := all_elim (f := cellSameBody) h hj
  refine .orE (eqb_cases (cell _ _ (var 0)) (cell _ _ (var 0)))
    (.botE _ (.impE ne0.wk ((cellSameBody_at _ _ _ _).eqTrans Prf.hyp0)))
    (Foundations.BoundedReflection.eq_of_eqb Prf.hyp0)

theorem rowSameBit_of_row {A B N i : PTm n} (h : Γ ⊢[PRAAx] row A B N i) :
    Γ ⊢[PRAAx] rowSameBit A B N i ≐ one := by
  refine all_intro (f := cellSameBody) ?_
  ipra_enter [hj]
  have hcell : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      cell (Syn.shift A) (Syn.shift i) (var 0) ≐ cell (Syn.shift B) (Syn.shift i) (var 0) :=
    h.allOpen.wk.impE hj
  have e1 := (cellSameBody_at (Syn.shift A) (Syn.shift B) (Syn.shift i) (var 0)).eqTrans
    (eqb_of_eq hcell)
  exact .impI (one_ne_zero _ (e1.wk.eqSymm.eqTrans Prf.hyp0))

theorem same_of_sameBit {A B M N : PTm n} (h : Γ ⊢[PRAAx] sameBit A B M N ≐ one) :
    Γ ⊢[PRAAx] same A B M N := by
  unfold same
  ipra_enter [hi] with [h] using [subst_sameBit]
  have ne0 := all_elim (f := rowSameBody) h hi
  exact row_of_rowSameBit (.orE (all_cases cellSameBody _ _)
    (.botE _ (.impE ne0.wk ((rowSameBody_at _ _ _ _).eqTrans Prf.hyp0))) Prf.hyp0)

theorem sameBit_of_same {A B M N : PTm n} (h : Γ ⊢[PRAAx] same A B M N) :
    Γ ⊢[PRAAx] sameBit A B M N ≐ one := by
  refine all_intro (f := rowSameBody) ?_
  ipra_enter [hi]
  have hr : (lt (var 0) (Syn.shift M) :: Γ.map Fm.shift) ⊢[PRAAx]
      row (Syn.shift A) (Syn.shift B) (Syn.shift N) (var 0) :=
    h.allOpen.wk.impE hi
  have e1 := (rowSameBody_at (Syn.shift A) (Syn.shift B) (Syn.shift N) (var 0)).eqTrans
    (rowSameBit_of_row hr)
  exact .impI (one_ne_zero _ (e1.wk.eqSymm.eqTrans Prf.hyp0))

#print axioms same_of_sameBit
#print axioms sameBit_of_same

/-! ## Entrywise Algebraic Laws -/

theorem matAdd_comm (A B M N : PTm n) :
    Γ ⊢[PRAAx] same (matAdd A B M N) (matAdd B A M N) M N := by
  unfold same row
  ipra_enter [hi,hj] using [subst_matAdd]
  refine (matAdd_at _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (matAdd_at _ _ _ _ _ _ hi hj).eqSymm)
  ipra_gauss_eq

theorem matAdd_assoc (A B C M N : PTm n) :
    Γ ⊢[PRAAx] same (matAdd (matAdd A B M N) C M N) (matAdd A (matAdd B C M N) M N) M N := by
  unfold same row
  ipra_enter [hi,hj] using [subst_matAdd]
  refine (matAdd_at _ _ _ _ _ _ hi hj).eqTrans ((qadd_congr (matAdd_at _ _ _ _ _ _ hi hj) (.eqRefl _)).eqTrans ?_)
  refine Prf.eqTrans ?_ ((qadd_congr (.eqRefl _) (matAdd_at _ _ _ _ _ _ hi hj).eqSymm).eqTrans
    (matAdd_at _ _ _ _ _ _ hi hj).eqSymm)
  ipra_gauss_eq

theorem matScale_add (c A B M N : PTm n) :
    Γ ⊢[PRAAx] same (matScale c (matAdd A B M N) M N)
      (matAdd (matScale c A M N) (matScale c B M N) M N) M N := by
  unfold same row
  ipra_enter [hi,hj] using [subst_matScale,subst_matAdd]
  refine (matScale_at _ _ _ _ _ _ hi hj).eqTrans ((qmul_congr (.eqRefl _) (matAdd_at _ _ _ _ _ _ hi hj)).eqTrans ?_)
  refine Prf.eqTrans ?_ ((qadd_congr (matScale_at _ _ _ _ _ _ hi hj).eqSymm
    (matScale_at _ _ _ _ _ _ hi hj).eqSymm).eqTrans (matAdd_at _ _ _ _ _ _ hi hj).eqSymm)
  ipra_gauss_eq

theorem matScale_sub (c A B M N : PTm n) :
    Γ ⊢[PRAAx] same (matScale c (matSub A B M N) M N)
      (matSub (matScale c A M N) (matScale c B M N) M N) M N := by
  unfold same row
  ipra_enter [hi,hj] using [subst_matScale,subst_matSub]
  refine (matScale_at _ _ _ _ _ _ hi hj).eqTrans ((qmul_congr (.eqRefl _) (matSub_at _ _ _ _ _ _ hi hj)).eqTrans ?_)
  refine Prf.eqTrans ?_ ((qsub_congr (matScale_at _ _ _ _ _ _ hi hj).eqSymm
    (matScale_at _ _ _ _ _ _ hi hj).eqSymm).eqTrans (matSub_at _ _ _ _ _ _ hi hj).eqSymm)
  ipra_gauss_eq

theorem matScale_mul (c d A M N : PTm n) :
    Γ ⊢[PRAAx] same (matScale c (matScale d A M N) M N)
      (matScale (qmul c d) A M N) M N := by
  unfold same row
  ipra_enter [hi,hj] using [subst_matScale]
  refine (matScale_at _ _ _ _ _ _ hi hj).eqTrans ((qmul_congr (.eqRefl _) (matScale_at _ _ _ _ _ _ hi hj)).eqTrans ?_)
  refine Prf.eqTrans ?_ (matScale_at _ _ _ _ _ _ hi hj).eqSymm
  ipra_gauss_eq

theorem matScale_one (A M N : PTm n) (hA : Γ ⊢[PRAAx] canonicalCells A M N) :
    Γ ⊢[PRAAx] same (matScale qone A M N) A M N := by
  unfold same row
  ipra_enter [hi,hj] with [hA] using [subst_matScale,subst_canonicalCells]
  have hc := canonical_at hA hi hj
  exact (matScale_at _ _ _ _ _ _ hi hj).eqTrans (by ipra_gauss_eq with [hc])

/-! ## Finite Sum Helpers & RightMap Bilinearity -/

def subBody (t u : PTm 2) : PTm 2 := qsub t u

@[simp] theorem inst2_subBody (t u : PTm 2) (i x : PTm n) :
    inst2 (subBody t u) i x = qsub (inst2 t i x) (inst2 u i x) := by
  simp [inst2,subBody]

private def subLaw (t u : PTm 2) (m x : PTm n) : Fm PTm n :=
  GaussianRationalFiniteSum.sum (subBody t u) m x ≐
    qsub (GaussianRationalFiniteSum.sum t m x) (GaussianRationalFiniteSum.sum u m x)

ipra_subst subLaw [GaussianRationalFiniteSum.subst_sum]

private theorem sub_zero (t u : PTm 2) (x : PTm n) : Γ ⊢[PRAAx] subLaw t u zero x := by
  refine (GaussianRationalFiniteSum.sum_zero _ _).eqTrans (Prf.eqTrans ?_
    (qsub_congr (GaussianRationalFiniteSum.sum_zero t x) (GaussianRationalFiniteSum.sum_zero u x)).eqSymm)
  ipra_gauss_eq

private theorem sub_step (t u : PTm 2) (m x : PTm n) (h : Γ ⊢[PRAAx] subLaw t u m x) :
    Γ ⊢[PRAAx] subLaw t u (succ m) x := by
  have actual := GaussianRationalFiniteSum.sum_succ (Γ := Γ) (subBody t u) m x
  rw [inst2_subBody] at actual
  refine actual.eqTrans ((qadd_congr h (.eqRefl _)).eqTrans (Prf.eqTrans ?_
    (qsub_congr (GaussianRationalFiniteSum.sum_succ t m x).eqSymm
      (GaussianRationalFiniteSum.sum_succ u m x).eqSymm)))
  ipra_gauss_eq

theorem sum_sub (t u : PTm 2) (m x : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (subBody t u) m x ≐
      qsub (GaussianRationalFiniteSum.sum t m x) (GaussianRationalFiniteSum.sum u m x) := by
  have all : Γ ⊢[PRAAx] .all (subLaw t u (var 0) (Syn.shift x)) := by
    ipra_qfind [subst_subLaw]
    · exact sub_zero t u x
    · exact sub_step t u _ _ Prf.hyp0
  change Γ ⊢[PRAAx] subLaw t u m x
  simpa only [subst_subLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE m

private def fstDataBody (t : PTm 2) : PTm 2 := Syn.subst ![var 0, fstT (var 1)] t
private def sndDataBody (t : PTm 2) : PTm 2 := Syn.subst ![var 0, sndT (var 1)] t

private theorem inst2_fstDataBody (t : PTm 2) (i p q : PTm n) :
    Γ ⊢[PRAAx] inst2 (fstDataBody t) i (pairT p q) ≐ inst2 t i p := by
  have e : Syn.subst ![i, pairT p q] (Syn.subst ![var 0, fstT (var 1)] t) =
      inst2 t i (fstT (pairT p q)) := by
    simp only [inst2,Syn.subst_subst]
    congr 1
    funext j
    fin_cases j <;> simp
  rw [fstDataBody,inst2,e]
  exact congrInst2 t (.eqRefl _) (fst_pair _ _)

private theorem inst2_sndDataBody (t : PTm 2) (i p q : PTm n) :
    Γ ⊢[PRAAx] inst2 (sndDataBody t) i (pairT p q) ≐ inst2 t i q := by
  have e : Syn.subst ![i, pairT p q] (Syn.subst ![var 0, sndT (var 1)] t) =
      inst2 t i (sndT (pairT p q)) := by
    simp only [inst2,Syn.subst_subst]
    congr 1
    funext j
    fin_cases j <;> simp
  rw [sndDataBody,inst2,e]
  exact congrInst2 t (.eqRefl _) (snd_pair _ _)

private theorem sum_add_eq (v t u : PTm 2) (m z p q : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      inst2 v (var 0) (Syn.shift z) ≐
        qadd (inst2 t (var 0) (Syn.shift p)) (inst2 u (var 0) (Syn.shift q)))) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum v m z ≐
      qadd (GaussianRationalFiniteSum.sum t m p) (GaussianRationalFiniteSum.sum u m q) := by
  let L := fstDataBody t
  let R := sndDataBody u
  have h1 : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum v m z ≐
      GaussianRationalFiniteSum.sum (GaussianRationalFiniteSum.addBody L R) m (pairT p q) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded v (GaussianRationalFiniteSum.addBody L R) m z (pairT p q) ?_
    ipra_enter [hk]
    have hAt := h.allOpen.wk.impE hk
    exact hAt.eqTrans (qadd_congr (inst2_fstDataBody _ _ _ _).eqSymm (inst2_sndDataBody _ _ _ _).eqSymm)
  have h2 : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum L m (pairT p q) ≐ GaussianRationalFiniteSum.sum t m p := by
    refine GaussianRationalFiniteSum.sum_congr_bounded L t m (pairT p q) p ?_
    ipra_enter [_hk]
    exact inst2_fstDataBody _ _ _ _
  have h3 : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum R m (pairT p q) ≐ GaussianRationalFiniteSum.sum u m q := by
    refine GaussianRationalFiniteSum.sum_congr_bounded R u m (pairT p q) q ?_
    ipra_enter [_hk]
    exact inst2_sndDataBody _ _ _ _
  exact h1.eqTrans ((GaussianRationalFiniteSum.sum_add L R m (pairT p q)).eqTrans (qadd_congr h2 h3))

private theorem sum_sub_eq (v t u : PTm 2) (m z p q : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      inst2 v (var 0) (Syn.shift z) ≐
        qsub (inst2 t (var 0) (Syn.shift p)) (inst2 u (var 0) (Syn.shift q)))) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum v m z ≐
      qsub (GaussianRationalFiniteSum.sum t m p) (GaussianRationalFiniteSum.sum u m q) := by
  let L := fstDataBody t
  let R := sndDataBody u
  have h1 : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum v m z ≐
      GaussianRationalFiniteSum.sum (subBody L R) m (pairT p q) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded v (subBody L R) m z (pairT p q) ?_
    ipra_enter [hk]
    have hAt := h.allOpen.wk.impE hk
    exact hAt.eqTrans (qsub_congr (inst2_fstDataBody _ _ _ _).eqSymm (inst2_sndDataBody _ _ _ _).eqSymm)
  have h2 : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum L m (pairT p q) ≐ GaussianRationalFiniteSum.sum t m p := by
    refine GaussianRationalFiniteSum.sum_congr_bounded L t m (pairT p q) p ?_
    ipra_enter [_hk]
    exact inst2_fstDataBody _ _ _ _
  have h3 : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum R m (pairT p q) ≐ GaussianRationalFiniteSum.sum u m q := by
    refine GaussianRationalFiniteSum.sum_congr_bounded R u m (pairT p q) q ?_
    ipra_enter [_hk]
    exact inst2_sndDataBody _ _ _ _
  exact h1.eqTrans ((sum_sub L R m (pairT p q)).eqTrans (qsub_congr h2 h3))

private theorem sum_scale_eq (v t : PTm 2) (c m z p : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      inst2 v (var 0) (Syn.shift z) ≐ qmul (Syn.shift c) (inst2 t (var 0) (Syn.shift p)))) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum v m z ≐ qmul c (GaussianRationalFiniteSum.sum t m p) := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded v (GaussianRationalFiniteSum.multiplyBody t)
    m z (pairT c p) ?_).eqTrans (GaussianRationalFiniteSum.sum_multiply t c m p)
  ipra_enter [hk]
  exact (h.allOpen.wk.impE hk).eqTrans (GaussianRationalFiniteSum.multiply_body_at t _ _ _).eqSymm

theorem rightMap_add_left (A B X M N K : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (matAdd A B M N) X M N K)
      (matAdd (rightMap A X M N K) (rightMap B X M N K) M K) M K := by
  unfold same row
  ipra_enter [hi,hj] using [subst_rightMap,subst_matAdd]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((qadd_congr (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm
      (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm).eqTrans (matAdd_at _ _ _ _ _ _ hi hj).eqSymm))
  refine sum_add_eq _ _ _ _ _ _ _ ?_
  ipra_enter [hk] with [hi,hj] using [subst_scalarData,subst_matAdd]
  refine (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (matAdd_at _ _ _ _ _ _ hi hk) (.eqRefl _)).eqTrans ?_)
  exact (by ipra_gauss_eq : _ ⊢[PRAAx] qmul (qadd (cell _ _ _) (cell _ _ _)) (cell _ _ _) ≐
    qadd (qmul (cell _ _ _) (cell _ _ _)) (qmul (cell _ _ _) (cell _ _ _))).eqTrans
      (qadd_congr (scalar_body_at _ _ _ _ _).eqSymm (scalar_body_at _ _ _ _ _).eqSymm)

theorem rightMap_add_right (X A B M N K : PTm n) :
    Γ ⊢[PRAAx] same (rightMap X (matAdd A B N K) M N K)
      (matAdd (rightMap X A M N K) (rightMap X B M N K) M K) M K := by
  unfold same row
  ipra_enter [hi,hj] using [subst_rightMap,subst_matAdd]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((qadd_congr (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm
      (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm).eqTrans (matAdd_at _ _ _ _ _ _ hi hj).eqSymm))
  refine sum_add_eq _ _ _ _ _ _ _ ?_
  ipra_enter [hk] with [hi,hj] using [subst_scalarData,subst_matAdd]
  refine (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) (matAdd_at _ _ _ _ _ _ hk hj)).eqTrans ?_)
  exact (by ipra_gauss_eq : _ ⊢[PRAAx] qmul (cell _ _ _) (qadd (cell _ _ _) (cell _ _ _)) ≐
    qadd (qmul (cell _ _ _) (cell _ _ _)) (qmul (cell _ _ _) (cell _ _ _))).eqTrans
      (qadd_congr (scalar_body_at _ _ _ _ _).eqSymm (scalar_body_at _ _ _ _ _).eqSymm)

theorem rightMap_sub_left (A B X M N K : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (matSub A B M N) X M N K)
      (matSub (rightMap A X M N K) (rightMap B X M N K) M K) M K := by
  unfold same row
  ipra_enter [hi,hj] using [subst_rightMap,subst_matSub]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((qsub_congr (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm
      (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm).eqTrans (matSub_at _ _ _ _ _ _ hi hj).eqSymm))
  refine sum_sub_eq _ _ _ _ _ _ _ ?_
  ipra_enter [hk] with [hi,hj] using [subst_scalarData,subst_matSub]
  refine (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (matSub_at _ _ _ _ _ _ hi hk) (.eqRefl _)).eqTrans ?_)
  exact (by ipra_gauss_eq : _ ⊢[PRAAx] qmul (qsub (cell _ _ _) (cell _ _ _)) (cell _ _ _) ≐
    qsub (qmul (cell _ _ _) (cell _ _ _)) (qmul (cell _ _ _) (cell _ _ _))).eqTrans
      (qsub_congr (scalar_body_at _ _ _ _ _).eqSymm (scalar_body_at _ _ _ _ _).eqSymm)

theorem rightMap_sub_right (X A B M N K : PTm n) :
    Γ ⊢[PRAAx] same (rightMap X (matSub A B N K) M N K)
      (matSub (rightMap X A M N K) (rightMap X B M N K) M K) M K := by
  unfold same row
  ipra_enter [hi,hj] using [subst_rightMap,subst_matSub]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((qsub_congr (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm
      (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm).eqTrans (matSub_at _ _ _ _ _ _ hi hj).eqSymm))
  refine sum_sub_eq _ _ _ _ _ _ _ ?_
  ipra_enter [hk] with [hi,hj] using [subst_scalarData,subst_matSub]
  refine (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) (matSub_at _ _ _ _ _ _ hk hj)).eqTrans ?_)
  exact (by ipra_gauss_eq : _ ⊢[PRAAx] qmul (cell _ _ _) (qsub (cell _ _ _) (cell _ _ _)) ≐
    qsub (qmul (cell _ _ _) (cell _ _ _)) (qmul (cell _ _ _) (cell _ _ _))).eqTrans
      (qsub_congr (scalar_body_at _ _ _ _ _).eqSymm (scalar_body_at _ _ _ _ _).eqSymm)

theorem rightMap_scale_left (c A X M N K : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (matScale c A M N) X M N K)
      (matScale c (rightMap A X M N K) M K) M K := by
  unfold same row
  ipra_enter [hi,hj] using [subst_rightMap,subst_matScale]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((qmul_congr (.eqRefl _) (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm).eqTrans
      (matScale_at _ _ _ _ _ _ hi hj).eqSymm))
  refine sum_scale_eq _ _ _ _ _ _ ?_
  ipra_enter [hk] with [hi,hj] using [subst_scalarData,subst_matScale]
  refine (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (matScale_at _ _ _ _ _ _ hi hk) (.eqRefl _)).eqTrans ?_)
  exact (by ipra_gauss_eq : _ ⊢[PRAAx] qmul (qmul _ (cell _ _ _)) (cell _ _ _) ≐
    qmul _ (qmul (cell _ _ _) (cell _ _ _))).eqTrans
      (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _).eqSymm)

theorem rightMap_scale_right (c X A M N K : PTm n) :
    Γ ⊢[PRAAx] same (rightMap X (matScale c A N K) M N K)
      (matScale c (rightMap X A M N K) M K) M K := by
  unfold same row
  ipra_enter [hi,hj] using [subst_rightMap,subst_matScale]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((qmul_congr (.eqRefl _) (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm).eqTrans
      (matScale_at _ _ _ _ _ _ hi hj).eqSymm))
  refine sum_scale_eq _ _ _ _ _ _ ?_
  ipra_enter [hk] with [hi,hj] using [subst_scalarData,subst_matScale]
  refine (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) (matScale_at _ _ _ _ _ _ hk hj)).eqTrans ?_)
  exact (by ipra_gauss_eq : _ ⊢[PRAAx] qmul (cell _ _ _) (qmul _ (cell _ _ _)) ≐
    qmul _ (qmul (cell _ _ _) (cell _ _ _))).eqTrans
      (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _).eqSymm)

/-! ## Identity Laws -/

theorem matId_identityCells (N : PTm n) : Γ ⊢[PRAAx] identityCells (matId N) N := by
  unfold identityCells identityRow
  ipra_enter [hi,hj] using [subst_matId]
  exact (recode_congr (matId_at _ _ _ hi hj)).eqTrans (recode_eq _ (delta_canonical _ _))

theorem adjoint_id (N : PTm n) : Γ ⊢[PRAAx] same (adjoint (matId N) N N) (matId N) N N := by
  unfold same row
  ipra_enter [hi,hj] using [subst_adjoint,subst_matId]
  refine (adjoint_at _ _ _ _ _ hj hi).eqTrans ((point_congr (matId_at _ _ _ hj hi)).eqTrans
    (Prf.eqTrans ?_ (matId_at _ _ _ hi hj).eqSymm))
  refine .orE (eq_or_ne (var 0) (var 1)) ?_ ?_
  · exact (point_congr (delta_equal (var 0) (var 1) Prf.hyp0)).eqTrans
      (point_one.eqTrans (delta_equal (var 1) (var 0) Prf.hyp0.eqSymm).eqSymm)
  · exact (point_congr (delta_unequal (var 0) (var 1) Prf.hyp0)).eqTrans
      (point_zero.eqTrans (delta_unequal (var 1) (var 0) (.impI (.impE Prf.hyp0.wk Prf.hyp0.eqSymm))).eqSymm)

theorem rightMap_id_left_at (A M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rightMap (matId M) A M M N) i j ≐ recode (cell A i j) :=
  (right_map_cell (matId M) A M M N i j hi hj).eqTrans
    ((dot_column (matId M) A M i j).eqSymm.eqTrans
      ((identity_dot (matId M) M (columnVector A M j) i (matId_identityCells M) hi).eqTrans
        (recode_congr (column_vector_at A M i j hi))))

theorem rightMap_id_right_at (A M N i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rightMap A (matId N) M N N) i j ≐ recode (cell A i j) := by
  let R := rightMap A (matId N) M N N
  have hR : Γ ⊢[PRAAx] recode (cell R i j) ≐ cell R i j :=
    recode_eq _ (canonical_at (rightMap_canonical A (matId N) M N N) hi hj)
  have rev := chain (reverse_product (Γ := Γ) A (matId N) M N N) (post (adjoint A M N) M (adjoint_id N))
  have step1 := read rev hj hi
  have step2 := rightMap_id_left_at (adjoint A M N) N M j i hj hi
  have step3 : Γ ⊢[PRAAx] recode (cell (adjoint A M N) j i) ≐ point (cell A i j) :=
    (recode_eq _ (canonical_at (adjoint_canonical A M N) hj hi)).eqTrans (adjoint_at A M N i j hi hj)
  have stepAll : Γ ⊢[PRAAx] cell (adjoint R M N) j i ≐ point (cell A i j) :=
    step1.eqTrans (step2.eqTrans step3)
  have double1 : Γ ⊢[PRAAx] point (cell (adjoint R M N) j i) ≐ recode (cell R i j) :=
    (point_congr (adjoint_at R M N i j hi hj)).eqTrans (involution _)
  exact hR.eqSymm.eqTrans (double1.eqSymm.eqTrans ((point_congr stepAll).eqTrans (involution _)))

theorem rightMap_id_left (A M N : PTm n) (hA : Γ ⊢[PRAAx] canonicalCells A M N) :
    Γ ⊢[PRAAx] same (rightMap (matId M) A M M N) A M N := by
  unfold same row
  ipra_enter [hi,hj] with [hA] using [subst_rightMap,subst_matId,subst_canonicalCells]
  exact (rightMap_id_left_at _ _ _ _ _ hi hj).eqTrans (recode_eq _ (canonical_at hA hi hj))

theorem rightMap_id_right (A M N : PTm n) (hA : Γ ⊢[PRAAx] canonicalCells A M N) :
    Γ ⊢[PRAAx] same (rightMap A (matId N) M N N) A M N := by
  unfold same row
  ipra_enter [hi,hj] with [hA] using [subst_rightMap,subst_matId,subst_canonicalCells]
  exact (rightMap_id_right_at _ _ _ _ _ hi hj).eqTrans (recode_eq _ (canonical_at hA hi hj))

/-! ## Adjoint & Self-Adjoint Closure -/

theorem adjoint_add (A B M N : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (matAdd A B M N) M N)
      (matAdd (adjoint A M N) (adjoint B M N) N M) N M := by
  unfold same row
  ipra_enter [hi,hj] using [subst_adjoint,subst_matAdd]
  exact (adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr (matAdd_at _ _ _ _ _ _ hj hi)).eqTrans
      ((point_add _ _).eqTrans
        ((qadd_congr (adjoint_at _ _ _ _ _ hj hi).eqSymm (adjoint_at _ _ _ _ _ hj hi).eqSymm).eqTrans
          (matAdd_at _ _ _ _ _ _ hi hj).eqSymm)))

theorem adjoint_sub (A B M N : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (matSub A B M N) M N)
      (matSub (adjoint A M N) (adjoint B M N) N M) N M := by
  unfold same row
  ipra_enter [hi,hj] using [subst_adjoint,subst_matSub]
  exact (adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr (matSub_at _ _ _ _ _ _ hj hi)).eqTrans
      ((point_sub _ _).eqTrans
        ((qsub_congr (adjoint_at _ _ _ _ _ hj hi).eqSymm (adjoint_at _ _ _ _ _ hj hi).eqSymm).eqTrans
          (matSub_at _ _ _ _ _ _ hi hj).eqSymm)))

theorem adjoint_scale (c A M N : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (matScale c A M N) M N)
      (matScale (point c) (adjoint A M N) N M) N M := by
  unfold same row
  ipra_enter [hi,hj] using [subst_adjoint,subst_matScale,subst_point]
  exact (adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr (matScale_at _ _ _ _ _ _ hj hi)).eqTrans
      ((point_mul _ _).eqTrans
        ((qmul_congr (.eqRefl _) (adjoint_at _ _ _ _ _ hj hi).eqSymm).eqTrans
          (matScale_at _ _ _ _ _ _ hi hj).eqSymm)))

theorem self_adjoint_add {A B N : PTm n}
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hB : Γ ⊢[PRAAx] same (adjoint B N N) B N N) :
    Γ ⊢[PRAAx] same (adjoint (matAdd A B N N) N N) (matAdd A B N N) N N :=
  chain (adjoint_add A B N N) (matAdd_congr hA hB)

theorem self_adjoint_sub {A B N : PTm n}
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hB : Γ ⊢[PRAAx] same (adjoint B N N) B N N) :
    Γ ⊢[PRAAx] same (adjoint (matSub A B N N) N N) (matSub A B N N) N N :=
  chain (adjoint_sub A B N N) (matSub_congr hA hB)

theorem self_adjoint_scale {c A N : PTm n}
    (hc : Γ ⊢[PRAAx] point c ≐ c) (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N) :
    Γ ⊢[PRAAx] same (adjoint (matScale c A N N) N N) (matScale c A N N) N N :=
  chain (adjoint_scale c A N N) (matScale_congr hc hA)

theorem self_adjoint_sandwich {A E N : PTm n}
    (hA : Γ ⊢[PRAAx] same (adjoint A N N) A N N)
    (hE : Γ ⊢[PRAAx] same (adjoint E N N) E N N) :
    Γ ⊢[PRAAx] same (adjoint (rightMap E (rightMap A E N N N) N N N) N N)
      (rightMap E (rightMap A E N N N) N N N) N N := by
  have step1 := reverse_product (Γ := Γ) E (rightMap A E N N N) N N N
  have step2 := pre (adjoint (rightMap A E N N N) N N) N hE
  have step3 := post E N (chain (reverse_product A E N N N) (chain (post (adjoint A N N) N hE) (pre E N hA)))
  exact chain step1 (chain step2 (chain step3 (assoc E A E N N N N)))

#print axioms rightMap_add_left
#print axioms rightMap_sub_right
#print axioms rightMap_scale_left
#print axioms rightMap_id_right
#print axioms self_adjoint_sandwich

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra
