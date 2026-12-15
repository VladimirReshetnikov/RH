import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra

/-!
# Elementary Rational Matrices (`swapMat`, `rowElimMat`, `colElimMat`, Frobenius)

General-purpose IPRA formalization of elementary permutation and elimination
matrices, their left and right multiplication actions on rectangular rational
matrices, `p`-integrality, and `p`-local unimodularity (`unimodular`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalElementaryMatrices

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence
  sequence_decode)
open GaussianPolynomialDeterminantTerms (cell subst_cell one_mul_canonical)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalMatrixFiniteSums
  (scalarDot scalarData subst_scalarData scalarBody scalar_body_at)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalGaussianEmbedding
  (scalarZero scalarOne embed subst_embed embed_eq_iff embed_congr embed_zero
    embed_one embed_add embed_multiply embed_canonical)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision
  (rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_of_eq rationalEq_recode
    subtract_self add_zero_left add_zero_right multiply_zero_left multiply_zero_right
    multiply_one_left multiply_one_right add_rationalEq_congr)
open RationalArithmetic (add multiply negative)
open RationalAlgebra (add_congr multiply_congr negative_congr add_commutative)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem rationalEq_add_zero_right (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (add a scalarZero) a :=
  rationalEq_trans (rationalEq_of_eq (add_zero_right a)) (rationalEq_recode a)

private theorem rationalEq_multiply_one_right (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply a scalarOne) a :=
  rationalEq_trans (rationalEq_of_eq (multiply_one_right a)) (rationalEq_recode a)

private theorem rationalEq_multiply_one_left (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply scalarOne a) a :=
  rationalEq_trans (rationalEq_of_eq (multiply_one_left a)) (rationalEq_recode a)

private theorem rationalEq_neg_add_self (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (add (negative a) a) scalarZero :=
  rationalEq_of_eq ((add_commutative (negative a) a).eqTrans (subtract_self a))

/-! ## Section 1: Swap Indices and Permutation Matrices -/

def swapIdx (r s i : PTm n) : PTm n :=
  condVal (isEq i r) s (condVal (isEq i s) r i)

ipra_subst swapIdx

theorem swapIdx_congr {r r' s s' i i' : PTm n} (hr : Γ ⊢[PRAAx] r ≐ r')
    (hs : Γ ⊢[PRAAx] s ≐ s') (hi : Γ ⊢[PRAAx] i ≐ i') :
    Γ ⊢[PRAAx] swapIdx r s i ≐ swapIdx r' s' i' := by
  ipra_congr (swapIdx (var 0) (var 1) (var 2) : PTm 3) with [hr, hs, hi]

theorem swapIdx_r (r s i : PTm n) (h : Γ ⊢[PRAAx] i ≐ r) :
    Γ ⊢[PRAAx] swapIdx r s i ≐ s :=
  condVal_one (isEq_of_eq h)

theorem swapIdx_s (r s i : PTm n) (hne : Γ ⊢[PRAAx] neg (i ≐ r)) (h : Γ ⊢[PRAAx] i ≐ s) :
    Γ ⊢[PRAAx] swapIdx r s i ≐ r :=
  (condVal_zero (isEq_of_ne hne)).eqTrans (condVal_one (isEq_of_eq h))

theorem swapIdx_other (r s i : PTm n) (h1 : Γ ⊢[PRAAx] neg (i ≐ r))
    (h2 : Γ ⊢[PRAAx] neg (i ≐ s)) :
    Γ ⊢[PRAAx] swapIdx r s i ≐ i :=
  (condVal_zero (isEq_of_ne h1)).eqTrans (condVal_zero (isEq_of_ne h2))

theorem swapIdx_lt (r s i m : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] lt s m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] lt (swapIdx r s i) m := by
  refine .orE (eq_or_ne i r) ?_ ?_
  · exact lt_congr (swapIdx_r r s i Prf.hyp0).eqSymm (.eqRefl m) hs.wk
  · refine .orE (eq_or_ne i s) ?_ ?_
    · exact lt_congr (swapIdx_s r s i Prf.hyp1 Prf.hyp0).eqSymm (.eqRefl m) hr.wk.wk
    · exact lt_congr (swapIdx_other r s i Prf.hyp1 Prf.hyp0).eqSymm (.eqRefl m) hi.wk.wk

theorem swapIdx_invol (r s i : PTm n) :
    Γ ⊢[PRAAx] swapIdx r s (swapIdx r s i) ≐ i := by
  refine .orE (eq_or_ne i r) ?_ ?_
  · have e1 : ((i ≐ r) :: Γ) ⊢[PRAAx] swapIdx r s i ≐ s := swapIdx_r r s i Prf.hyp0
    refine .orE (eq_or_ne s r) ?_ ?_
    · exact (swapIdx_congr (.eqRefl r) (.eqRefl s) e1.wk).eqTrans
        ((swapIdx_r r s s Prf.hyp0).eqTrans (Prf.hyp0.eqTrans Prf.hyp1.eqSymm))
    · exact (swapIdx_congr (.eqRefl r) (.eqRefl s) e1.wk).eqTrans
        ((swapIdx_s r s s Prf.hyp0 (.eqRefl s)).eqTrans Prf.hyp1.eqSymm)
  · refine .orE (eq_or_ne i s) ?_ ?_
    · have e1 : ((i ≐ s) :: neg (i ≐ r) :: Γ) ⊢[PRAAx] swapIdx r s i ≐ r :=
        swapIdx_s r s i Prf.hyp1 Prf.hyp0
      exact (swapIdx_congr (.eqRefl r) (.eqRefl s) e1).eqTrans
        ((swapIdx_r r s r (.eqRefl r)).eqTrans Prf.hyp0.eqSymm)
    · have e1 : (neg (i ≐ s) :: neg (i ≐ r) :: Γ) ⊢[PRAAx] swapIdx r s i ≐ i :=
        swapIdx_other r s i Prf.hyp1 Prf.hyp0
      exact (swapIdx_congr (.eqRefl r) (.eqRefl s) e1).eqTrans
        (swapIdx_other r s i Prf.hyp1 Prf.hyp0)

private def swapBody : PTm 3 :=
  condVal (isEq (swapIdx (fstT (var 2)) (sndT (var 2)) (var 0)) (var 1)) scalarOne scalarZero

def swapMat (m r s : PTm n) : PTm n := table swapBody m m (pairT r s)

ipra_subst swapMat [subst_table, subst_pairT]

theorem swapMat_at (m r s i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (swapMat m r s) i j ≐ condVal (isEq (swapIdx r s i) j) scalarOne scalarZero := by
  refine (table_lookup swapBody m m (pairT r s) i j hi hj).eqTrans ?_
  simp only [swapBody, inst3, subst_condVal, subst_isEq, subst_swapIdx, subst_fstT, subst_sndT,
    RationalGaussianEmbedding.subst_scalarOne, RationalGaussianEmbedding.subst_scalarZero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact condVal_congr (isEq_congr (swapIdx_congr (fst_pair r s) (snd_pair r s) (.eqRefl i)) (.eqRefl j))
    (.eqRefl _) (.eqRefl _)

theorem swapMat_hit (m r s i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (he : Γ ⊢[PRAAx] swapIdx r s i ≐ j) :
    Γ ⊢[PRAAx] cell (swapMat m r s) i j ≐ scalarOne :=
  (swapMat_at m r s i j hi hj).eqTrans (condVal_one (isEq_of_eq he))

theorem swapMat_miss (m r s i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (hne : Γ ⊢[PRAAx] neg (swapIdx r s i ≐ j)) :
    Γ ⊢[PRAAx] cell (swapMat m r s) i j ≐ scalarZero :=
  (swapMat_at m r s i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))

theorem integralRect_swapMat (p m r s : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p) :
    Γ ⊢[PRAAx] integralRect p (swapMat m r s) m m := by
  refine integralRect_intro p (swapMat m r s) m m ?_
  simp only [Syn.shift, subst_swapMat]
  let p₂ := Syn.shift (Syn.shift p)
  let m₂ := Syn.shift (Syn.shift m)
  let r₂ := Syn.shift (Syn.shift r)
  let s₂ := Syn.shift (Syn.shift s)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, Function.comp_apply, List.map_map,
      AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.shift.wk.wk
  refine .orE (eq_or_ne (swapIdx r₂ s₂ (var 1)) (var 0)) ?_ ?_
  · exact integral_congr (.eqRefl p₂)
      (swapMat_hit m₂ r₂ s₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqSymm
      (integral_one p₂ hp₂.wk)
  · exact integral_congr (.eqRefl p₂)
      (swapMat_miss m₂ r₂ s₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqSymm
      (integral_zero p₂ hp₂.wk)

theorem matMul_swap_left (A M N r s i j : PTm n) (hr : Γ ⊢[PRAAx] lt r M)
    (hs : Γ ⊢[PRAAx] lt s M) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (swapMat M r s) A M M N) i j) (cell A (swapIdx r s i) j) := by
  let c := swapIdx r s i
  have hc : Γ ⊢[PRAAx] lt c M := swapIdx_lt r s i M hr hs hi
  have hit : Γ ⊢[PRAAx] inst2 scalarBody c
      (scalarData (matrix (swapMat M r s) M M) (matrix A M N) i j) ≐
      embed (cell A c j) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix (swapMat M r s) M M) (matrix A M N) i j c
    have hS := (matrix_lookup (swapMat M r s) M M i c hi hc).eqTrans
      ((embed_congr (swapMat_hit M r s i c hi hc (.eqRefl c))).eqTrans embed_one)
    have hA := matrix_lookup A M N c j hc hj
    exact hbody.eqTrans ((qmul_congr hS hA).eqTrans (one_mul_canonical _ (embed_canonical _)))
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶ neg (var 0 ≐ Syn.shift c) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix (swapMat M r s) M M) (matrix A M N) i j)) ≐ qzero) := by
    ipra_enter [hk]
    refine .impI ?_
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let r₁ := Syn.shift r
    let s₁ := Syn.shift s
    let i₁ := Syn.shift i
    let j₁ := Syn.shift j
    let k : PTm (n + 1) := var 0
    let Δ := neg (k ≐ Syn.shift c) :: lt k M₁ :: Γ.map Fm.shift
    have hi₁ : Δ ⊢[PRAAx] lt i₁ M₁ := by
      simpa only [Δ, i₁, M₁, Fm.shift, subst_lt, Syn.shift] using hi.shift.wk.wk
    have hne : Δ ⊢[PRAAx] neg (swapIdx r₁ s₁ i₁ ≐ k) := by
      refine .impI (.impE (Prf.hyp0 : Δ ⊢[PRAAx] neg (k ≐ Syn.shift c)).wk ?_)
      simpa only [c, r₁, s₁, i₁, Syn.shift, subst_swapIdx] using Prf.hyp0.eqSymm
    have hS : Δ ⊢[PRAAx] cell (matrix (swapMat M₁ r₁ s₁) M₁ M₁) i₁ k ≐ qzero :=
      (matrix_lookup (swapMat M₁ r₁ s₁) M₁ M₁ i₁ k hi₁ Prf.hyp1).eqTrans
        ((embed_congr (swapMat_miss M₁ r₁ s₁ i₁ k hi₁ Prf.hyp1 hne)).eqTrans embed_zero)
    have hbody := scalar_body_at (Γ := Δ) (matrix (swapMat M₁ r₁ s₁) M₁ M₁) (matrix A₁ M₁ N₁) i₁ j₁ k
    simpa only [Δ, A₁, M₁, N₁, r₁, s₁, i₁, j₁, k, Syn.shift] using
      hbody.eqTrans ((qmul_congr hS (.eqRefl _)).eqTrans (qmul_zero_left _))
  have hsum := qsum_single_term scalarBody M c
    (scalarData (matrix (swapMat M r s) M M) (matrix A M N) i j)
    (embed (cell A c j)) hc (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp ((matMul_cell_embedding (swapMat M r s) A M M N i j hi hj).eqTrans hsum)

theorem matMul_swap_right (A M N r s i j : PTm n) (hr : Γ ⊢[PRAAx] lt r N)
    (hs : Γ ⊢[PRAAx] lt s N) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (swapMat N r s) M N N) i j) (cell A i (swapIdx r s j)) := by
  let c := swapIdx r s j
  have hc : Γ ⊢[PRAAx] lt c N := swapIdx_lt r s j N hr hs hj
  have hit : Γ ⊢[PRAAx] inst2 scalarBody c
      (scalarData (matrix A M N) (matrix (swapMat N r s) N N) i j) ≐
      embed (cell A i c) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix A M N) (matrix (swapMat N r s) N N) i j c
    have hA := matrix_lookup A M N i c hi hc
    have hS := (matrix_lookup (swapMat N r s) N N c j hc hj).eqTrans
      ((embed_congr (swapMat_hit N r s c j hc hj (swapIdx_invol r s j))).eqTrans embed_one)
    exact hbody.eqTrans ((qmul_congr hA hS).eqTrans (qmul_one_right _ (embed_canonical _)))
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift c) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix A M N) (matrix (swapMat N r s) N N) i j)) ≐ qzero) := by
    ipra_enter [hk]
    refine .impI ?_
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let r₁ := Syn.shift r
    let s₁ := Syn.shift s
    let i₁ := Syn.shift i
    let j₁ := Syn.shift j
    let k : PTm (n + 1) := var 0
    let Δ := neg (k ≐ Syn.shift c) :: lt k N₁ :: Γ.map Fm.shift
    have hj₁ : Δ ⊢[PRAAx] lt j₁ N₁ := by
      simpa only [Δ, j₁, N₁, Fm.shift, subst_lt, Syn.shift] using hj.shift.wk.wk
    have hne : Δ ⊢[PRAAx] neg (swapIdx r₁ s₁ k ≐ j₁) := by
      refine .impI (.impE (Prf.hyp0 : Δ ⊢[PRAAx] neg (k ≐ Syn.shift c)).wk ?_)
      have e : ((swapIdx r₁ s₁ k ≐ j₁) :: Δ) ⊢[PRAAx] k ≐ swapIdx r₁ s₁ j₁ :=
        (swapIdx_invol r₁ s₁ k).eqSymm.eqTrans
          (swapIdx_congr (.eqRefl r₁) (.eqRefl s₁) Prf.hyp0)
      simpa only [c, r₁, s₁, j₁, Syn.shift, subst_swapIdx] using e
    have hS : Δ ⊢[PRAAx] cell (matrix (swapMat N₁ r₁ s₁) N₁ N₁) k j₁ ≐ qzero :=
      (matrix_lookup (swapMat N₁ r₁ s₁) N₁ N₁ k j₁ Prf.hyp1 hj₁).eqTrans
        ((embed_congr (swapMat_miss N₁ r₁ s₁ k j₁ Prf.hyp1 hj₁ hne)).eqTrans embed_zero)
    have hbody := scalar_body_at (Γ := Δ) (matrix A₁ M₁ N₁) (matrix (swapMat N₁ r₁ s₁) N₁ N₁) i₁ j₁ k
    simpa only [Δ, A₁, M₁, N₁, r₁, s₁, i₁, j₁, k, Syn.shift] using
      hbody.eqTrans ((qmul_congr (.eqRefl _) hS).eqTrans (qmul_zero_right _))
  have hsum := qsum_single_term scalarBody N c
    (scalarData (matrix A M N) (matrix (swapMat N r s) N N) i j)
    (embed (cell A i c)) hc (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp ((matMul_cell_embedding A (swapMat N r s) M N N i j hi hj).eqTrans hsum)

theorem unimodular_swap (p m r s : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] lt s m) :
    Γ ⊢[PRAAx] unimodular p (swapMat m r s) (swapMat m r s) m := by
  have hmul : Γ ⊢[PRAAx] matEq (matMul (swapMat m r s) (swapMat m r s) m m m) (identityMat m) m m := by
    refine matEq_intro _ _ _ _ ?_
    simp only [Syn.shift, subst_matMul, subst_swapMat, subst_identityMat]
    let m₂ := Syn.shift (Syn.shift m)
    let r₂ := Syn.shift (Syn.shift r)
    let s₂ := Syn.shift (Syn.shift s)
    let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
    have hr₂ : Δ ⊢[PRAAx] lt r₂ m₂ := by
      simpa only [Δ, r₂, m₂, Fm.shift, Function.comp_apply, List.map_map, subst_lt,
        Syn.shift] using hr.shift.shift.wk.wk
    have hs₂ : Δ ⊢[PRAAx] lt s₂ m₂ := by
      simpa only [Δ, s₂, m₂, Fm.shift, Function.comp_apply, List.map_map, subst_lt,
        Syn.shift] using hs.shift.shift.wk.wk
    have hi : Δ ⊢[PRAAx] lt (var 1) m₂ := Prf.hyp1
    have hj : Δ ⊢[PRAAx] lt (var 0) m₂ := Prf.hyp0
    have hsw : Δ ⊢[PRAAx] rationalEq (cell (matMul (swapMat m₂ r₂ s₂) (swapMat m₂ r₂ s₂) m₂ m₂ m₂)
        (var 1) (var 0)) (cell (swapMat m₂ r₂ s₂) (swapIdx r₂ s₂ (var 1)) (var 0)) :=
      matMul_swap_left (swapMat m₂ r₂ s₂) m₂ m₂ r₂ s₂ (var 1) (var 0) hr₂ hs₂ hi hj
    have hc : Δ ⊢[PRAAx] lt (swapIdx r₂ s₂ (var 1)) m₂ := swapIdx_lt r₂ s₂ (var 1) m₂ hr₂ hs₂ hi
    have eqc : Δ ⊢[PRAAx] cell (swapMat m₂ r₂ s₂) (swapIdx r₂ s₂ (var 1)) (var 0) ≐
        cell (identityMat m₂) (var 1) (var 0) :=
      (swapMat_at m₂ r₂ s₂ (swapIdx r₂ s₂ (var 1)) (var 0) hc hj).eqTrans
        ((condVal_congr (isEq_congr (swapIdx_invol r₂ s₂ (var 1)) (.eqRefl (var 0)))
          (.eqRefl _) (.eqRefl _)).eqTrans (identityMat_at m₂ (var 1) (var 0) hi hj).eqSymm)
    exact rationalEq_trans hsw (rationalEq_of_eq eqc)
  exact .andI (integralRect_swapMat p m r s hp)
    (.andI (integralRect_swapMat p m r s hp) (.andI hmul hmul))

/-! ## Section 2: Elementary Row and Column Elimination Matrices -/

private def rowElimBody : PTm 3 :=
  condVal (isEq (var 0) (var 1)) scalarOne
    (condVal (isEq (var 0) (fstT (var 2)) * isEq (var 1) (fstT (sndT (var 2))))
      (sndT (sndT (var 2))) scalarZero)

def rowElimMat (m dst src c : PTm n) : PTm n :=
  table rowElimBody m m (pairT dst (pairT src c))

ipra_subst rowElimMat [subst_table, subst_pairT]

theorem rowElimMat_at (m dst src c i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (rowElimMat m dst src c) i j ≐
      condVal (isEq i j) scalarOne (condVal (isEq i dst * isEq j src) c scalarZero) := by
  refine (table_lookup rowElimBody m m (pairT dst (pairT src c)) i j hi hj).eqTrans ?_
  simp only [rowElimBody, inst3, subst_condVal, subst_isEq, PTm.subst_mul, subst_fstT, subst_sndT,
    RationalGaussianEmbedding.subst_scalarOne, RationalGaussianEmbedding.subst_scalarZero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hd : Γ ⊢[PRAAx] fstT (pairT dst (pairT src c)) ≐ dst := fst_pair _ _
  have hs := (snd_pair (Γ := Γ) dst (pairT src c)).fstE
  have hc := (snd_pair (Γ := Γ) dst (pairT src c)).sndE
  exact condVal_congr (.eqRefl _) (.eqRefl _)
    (condVal_congr (congrMul (isEq_congr (.eqRefl i) hd) (isEq_congr (.eqRefl j) hs)) hc (.eqRefl _))

theorem rowElimMat_diag (m dst src c i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hij : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] cell (rowElimMat m dst src c) i j ≐ scalarOne :=
  (rowElimMat_at m dst src c i j hi hj).eqTrans (condVal_one (isEq_of_eq hij))

theorem rowElimMat_off_hit (m dst src c i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hne : Γ ⊢[PRAAx] neg (i ≐ j))
    (hid : Γ ⊢[PRAAx] i ≐ dst) (hjs : Γ ⊢[PRAAx] j ≐ src) :
    Γ ⊢[PRAAx] cell (rowElimMat m dst src c) i j ≐ c := by
  have b0 := (rowElimMat_at m dst src c i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))
  have b1 : Γ ⊢[PRAAx] isEq i dst * isEq j src ≐ one :=
    (congrMul (isEq_of_eq hid) (isEq_of_eq hjs)).eqTrans (one_mul one)
  exact b0.eqTrans (condVal_one b1)

theorem rowElimMat_off_miss (m dst src c i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hne : Γ ⊢[PRAAx] neg (i ≐ j))
    (hmiss : Γ ⊢[PRAAx] neg (i ≐ dst) ⋎ neg (j ≐ src)) :
    Γ ⊢[PRAAx] cell (rowElimMat m dst src c) i j ≐ scalarZero := by
  have b0 := (rowElimMat_at m dst src c i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))
  have bZero : Γ ⊢[PRAAx] isEq i dst * isEq j src ≐ zero := by
    refine .orE hmiss ?_ ?_
    · exact (congrMul (isEq_of_ne Prf.hyp0) (.eqRefl _)).eqTrans (zero_mul _)
    · exact (congrMul (.eqRefl _) (isEq_of_ne Prf.hyp0)).eqTrans (mul_zero _)
  exact b0.eqTrans (condVal_zero bZero)

theorem integralRect_rowElimMat (p m dst src c : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hc : Γ ⊢[PRAAx] integral p c) :
    Γ ⊢[PRAAx] integralRect p (rowElimMat m dst src c) m m := by
  refine integralRect_intro p (rowElimMat m dst src c) m m ?_
  simp only [Syn.shift, subst_rowElimMat]
  let p₂ := Syn.shift (Syn.shift p)
  let m₂ := Syn.shift (Syn.shift m)
  let d₂ := Syn.shift (Syn.shift dst)
  let s₂ := Syn.shift (Syn.shift src)
  let c₂ := Syn.shift (Syn.shift c)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, Function.comp_apply, List.map_map,
      AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.shift.wk.wk
  have hc₂ : Δ ⊢[PRAAx] integral p₂ c₂ := by
    simpa only [Δ, p₂, c₂, Fm.shift, Function.comp_apply, List.map_map,
      subst_integral, Syn.shift] using hc.shift.shift.wk.wk
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · exact integral_congr (.eqRefl p₂)
      (rowElimMat_diag m₂ d₂ s₂ c₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqSymm
      (integral_one p₂ hp₂.wk)
  · refine .orE (eq_or_ne (var 1) d₂) ?_ ?_
    · refine .orE (eq_or_ne (var 0) s₂) ?_ ?_
      · exact integral_congr (.eqRefl p₂)
          (rowElimMat_off_hit m₂ d₂ s₂ c₂ (var 1) (var 0) Prf.hyp1.wk.wk.wk Prf.hyp0.wk.wk.wk
            Prf.hyp1.wk Prf.hyp1 Prf.hyp0).eqSymm hc₂.wk.wk.wk
      · exact integral_congr (.eqRefl p₂)
          (rowElimMat_off_miss m₂ d₂ s₂ c₂ (var 1) (var 0) Prf.hyp1.wk.wk.wk Prf.hyp0.wk.wk.wk
            Prf.hyp1.wk (.orI₂ Prf.hyp0)).eqSymm (integral_zero p₂ hp₂.wk.wk.wk)
    · exact integral_congr (.eqRefl p₂)
        (rowElimMat_off_miss m₂ d₂ s₂ c₂ (var 1) (var 0) Prf.hyp1.wk.wk Prf.hyp0.wk.wk
          Prf.hyp1 (.orI₁ Prf.hyp0)).eqSymm (integral_zero p₂ hp₂.wk.wk)

theorem matMul_rowElim_left_hit (A M N dst src c i j : PTm n)
    (hdst : Γ ⊢[PRAAx] lt dst M) (hsrc : Γ ⊢[PRAAx] lt src M)
    (hne : Γ ⊢[PRAAx] neg (dst ≐ src)) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (hid : Γ ⊢[PRAAx] i ≐ dst) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (rowElimMat M dst src c) A M M N) i j)
      (add (cell A dst j) (multiply c (cell A src j))) := by
  have h1 : Γ ⊢[PRAAx] inst2 scalarBody dst
      (scalarData (matrix (rowElimMat M dst src c) M M) (matrix A M N) i j) ≐
      embed (cell A dst j) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix (rowElimMat M dst src c) M M) (matrix A M N) i j dst
    have hR := (matrix_lookup (rowElimMat M dst src c) M M i dst hi hdst).eqTrans
      ((embed_congr (rowElimMat_diag M dst src c i dst hi hdst hid)).eqTrans embed_one)
    have hA := matrix_lookup A M N dst j hdst hj
    exact hbody.eqTrans ((qmul_congr hR hA).eqTrans (one_mul_canonical _ (embed_canonical _)))
  have h2 : Γ ⊢[PRAAx] inst2 scalarBody src
      (scalarData (matrix (rowElimMat M dst src c) M M) (matrix A M N) i j) ≐
      embed (multiply c (cell A src j)) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix (rowElimMat M dst src c) M M) (matrix A M N) i j src
    have his : Γ ⊢[PRAAx] neg (i ≐ src) := .impI (.impE hne.wk (hid.wk.eqSymm.eqTrans Prf.hyp0))
    have hR := (matrix_lookup (rowElimMat M dst src c) M M i src hi hsrc).eqTrans
      (embed_congr (rowElimMat_off_hit M dst src c i src hi hsrc his hid (.eqRefl src)))
    have hA := matrix_lookup A M N src j hsrc hj
    exact hbody.eqTrans ((qmul_congr hR hA).eqTrans (embed_multiply c (cell A src j)).eqSymm)
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶ neg (var 0 ≐ Syn.shift dst) ⟶
      neg (var 0 ≐ Syn.shift src) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix (rowElimMat M dst src c) M M) (matrix A M N) i j)) ≐ qzero) := by
    ipra_enter [hk]
    refine .impI (.impI ?_)
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let d₁ := Syn.shift dst
    let s₁ := Syn.shift src
    let c₁ := Syn.shift c
    let i₁ := Syn.shift i
    let j₁ := Syn.shift j
    let k : PTm (n + 1) := var 0
    let Δ := neg (k ≐ s₁) :: neg (k ≐ d₁) :: lt k M₁ :: Γ.map Fm.shift
    have hi₁ : Δ ⊢[PRAAx] lt i₁ M₁ := by
      simpa only [Δ, i₁, M₁, Fm.shift, subst_lt, Syn.shift] using hi.shift.wk.wk.wk
    have hid₁ : Δ ⊢[PRAAx] i₁ ≐ d₁ := by
      simpa only [Δ, i₁, d₁, Fm.shift, Fm.subst_eq, Syn.shift] using hid.shift.wk.wk.wk
    have hneid : Δ ⊢[PRAAx] neg (i₁ ≐ k) :=
      .impI (.impE (Prf.hyp1 : Δ ⊢[PRAAx] neg (k ≐ d₁)).wk (Prf.hyp0.eqSymm.eqTrans hid₁.wk))
    have hR : Δ ⊢[PRAAx] cell (matrix (rowElimMat M₁ d₁ s₁ c₁) M₁ M₁) i₁ k ≐ qzero :=
      (matrix_lookup (rowElimMat M₁ d₁ s₁ c₁) M₁ M₁ i₁ k hi₁ Prf.hyp1.wk).eqTrans
        ((embed_congr (rowElimMat_off_miss M₁ d₁ s₁ c₁ i₁ k hi₁ Prf.hyp1.wk hneid (.orI₂ Prf.hyp0))).eqTrans
          embed_zero)
    have hbody := scalar_body_at (Γ := Δ) (matrix (rowElimMat M₁ d₁ s₁ c₁) M₁ M₁)
      (matrix A₁ M₁ N₁) i₁ j₁ k
    simpa only [Δ, A₁, M₁, N₁, d₁, s₁, c₁, i₁, j₁, k, Syn.shift] using
      hbody.eqTrans ((qmul_congr hR (.eqRefl _)).eqTrans (qmul_zero_left _))
  have hsum := qsum_two_terms scalarBody M dst src
    (scalarData (matrix (rowElimMat M dst src c) M M) (matrix A M N) i j)
    (embed (cell A dst j)) (embed (multiply c (cell A src j)))
    hdst hsrc hne (embed_canonical _) (embed_canonical _) h1 h2 hzero
  exact (embed_eq_iff _ _).iffMp
    ((matMul_cell_embedding (rowElimMat M dst src c) A M M N i j hi hj).eqTrans
      (hsum.eqTrans (embed_add _ _).eqSymm))

theorem matMul_rowElim_left_miss (A M N dst src c i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) (hnid : Γ ⊢[PRAAx] neg (i ≐ dst)) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (rowElimMat M dst src c) A M M N) i j) (cell A i j) := by
  have hit : Γ ⊢[PRAAx] inst2 scalarBody i
      (scalarData (matrix (rowElimMat M dst src c) M M) (matrix A M N) i j) ≐
      embed (cell A i j) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix (rowElimMat M dst src c) M M) (matrix A M N) i j i
    have hR := (matrix_lookup (rowElimMat M dst src c) M M i i hi hi).eqTrans
      ((embed_congr (rowElimMat_diag M dst src c i i hi hi (.eqRefl i))).eqTrans embed_one)
    have hA := matrix_lookup A M N i j hi hj
    exact hbody.eqTrans ((qmul_congr hR hA).eqTrans (one_mul_canonical _ (embed_canonical _)))
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶ neg (var 0 ≐ Syn.shift i) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix (rowElimMat M dst src c) M M) (matrix A M N) i j)) ≐ qzero) := by
    ipra_enter [hk]
    refine .impI ?_
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let d₁ := Syn.shift dst
    let s₁ := Syn.shift src
    let c₁ := Syn.shift c
    let i₁ := Syn.shift i
    let j₁ := Syn.shift j
    let k : PTm (n + 1) := var 0
    let Δ := neg (k ≐ i₁) :: lt k M₁ :: Γ.map Fm.shift
    have hi₁ : Δ ⊢[PRAAx] lt i₁ M₁ := by
      simpa only [Δ, i₁, M₁, Fm.shift, subst_lt, Syn.shift] using hi.shift.wk.wk
    have hnid₁ : Δ ⊢[PRAAx] neg (i₁ ≐ d₁) := by
      simpa only [Δ, i₁, d₁, Fm.shift, neg, Fm.subst_imp, Fm.subst_eq, Fm.subst_bot, Syn.shift] using
        hnid.shift.wk.wk
    have hne : Δ ⊢[PRAAx] neg (i₁ ≐ k) :=
      .impI (.impE (Prf.hyp0 : Δ ⊢[PRAAx] neg (k ≐ i₁)).wk Prf.hyp0.eqSymm)
    have hR : Δ ⊢[PRAAx] cell (matrix (rowElimMat M₁ d₁ s₁ c₁) M₁ M₁) i₁ k ≐ qzero :=
      (matrix_lookup (rowElimMat M₁ d₁ s₁ c₁) M₁ M₁ i₁ k hi₁ Prf.hyp1).eqTrans
        ((embed_congr (rowElimMat_off_miss M₁ d₁ s₁ c₁ i₁ k hi₁ Prf.hyp1 hne (.orI₁ hnid₁))).eqTrans
          embed_zero)
    have hbody := scalar_body_at (Γ := Δ) (matrix (rowElimMat M₁ d₁ s₁ c₁) M₁ M₁)
      (matrix A₁ M₁ N₁) i₁ j₁ k
    simpa only [Δ, A₁, M₁, N₁, d₁, s₁, c₁, i₁, j₁, k, Syn.shift] using
      hbody.eqTrans ((qmul_congr hR (.eqRefl _)).eqTrans (qmul_zero_left _))
  have hsum := qsum_single_term scalarBody M i
    (scalarData (matrix (rowElimMat M dst src c) M M) (matrix A M N) i j)
    (embed (cell A i j)) hi (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp ((matMul_cell_embedding (rowElimMat M dst src c) A M M N i j hi hj).eqTrans hsum)

def colElimMat (m dst src c : PTm n) : PTm n := rowElimMat m src dst c

ipra_subst colElimMat [subst_rowElimMat]

theorem matMul_colElim_right_hit (A M N dst src c i j : PTm n)
    (hdst : Γ ⊢[PRAAx] lt dst N) (hsrc : Γ ⊢[PRAAx] lt src N)
    (hne : Γ ⊢[PRAAx] neg (dst ≐ src)) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (hjd : Γ ⊢[PRAAx] j ≐ dst) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (colElimMat N dst src c) M N N) i j)
      (add (cell A i dst) (multiply (cell A i src) c)) := by
  have h1 : Γ ⊢[PRAAx] inst2 scalarBody dst
      (scalarData (matrix A M N) (matrix (rowElimMat N src dst c) N N) i j) ≐
      embed (cell A i dst) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix A M N) (matrix (rowElimMat N src dst c) N N) i j dst
    have hA := matrix_lookup A M N i dst hi hdst
    have hR := (matrix_lookup (rowElimMat N src dst c) N N dst j hdst hj).eqTrans
      ((embed_congr (rowElimMat_diag N src dst c dst j hdst hj hjd.eqSymm)).eqTrans embed_one)
    exact hbody.eqTrans ((qmul_congr hA hR).eqTrans (qmul_one_right _ (embed_canonical _)))
  have h2 : Γ ⊢[PRAAx] inst2 scalarBody src
      (scalarData (matrix A M N) (matrix (rowElimMat N src dst c) N N) i j) ≐
      embed (multiply (cell A i src) c) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix A M N) (matrix (rowElimMat N src dst c) N N) i j src
    have hA := matrix_lookup A M N i src hi hsrc
    have hsj : Γ ⊢[PRAAx] neg (src ≐ j) := .impI (.impE hne.wk (hjd.wk.eqSymm.eqTrans Prf.hyp0.eqSymm))
    have hR := (matrix_lookup (rowElimMat N src dst c) N N src j hsrc hj).eqTrans
      (embed_congr (rowElimMat_off_hit N src dst c src j hsrc hj hsj (.eqRefl src) hjd))
    exact hbody.eqTrans ((qmul_congr hA hR).eqTrans (embed_multiply (cell A i src) c).eqSymm)
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift dst) ⟶
      neg (var 0 ≐ Syn.shift src) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix A M N) (matrix (rowElimMat N src dst c) N N) i j)) ≐ qzero) := by
    ipra_enter [hk]
    refine .impI (.impI ?_)
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let d₁ := Syn.shift dst
    let s₁ := Syn.shift src
    let c₁ := Syn.shift c
    let i₁ := Syn.shift i
    let j₁ := Syn.shift j
    let k : PTm (n + 1) := var 0
    let Δ := neg (k ≐ s₁) :: neg (k ≐ d₁) :: lt k N₁ :: Γ.map Fm.shift
    have hj₁ : Δ ⊢[PRAAx] lt j₁ N₁ := by
      simpa only [Δ, j₁, N₁, Fm.shift, subst_lt, Syn.shift] using hj.shift.wk.wk.wk
    have hne_kj : Δ ⊢[PRAAx] neg (k ≐ j₁) := by
      have hjd₁ : Δ ⊢[PRAAx] j₁ ≐ d₁ := by
        simpa only [Δ, j₁, d₁, Fm.shift, Fm.subst_eq, Syn.shift] using hjd.shift.wk.wk.wk
      exact .impI (.impE (Prf.hyp1 : Δ ⊢[PRAAx] neg (k ≐ d₁)).wk (Prf.hyp0.eqTrans hjd₁.wk))
    have hR : Δ ⊢[PRAAx] cell (matrix (rowElimMat N₁ s₁ d₁ c₁) N₁ N₁) k j₁ ≐ qzero :=
      (matrix_lookup (rowElimMat N₁ s₁ d₁ c₁) N₁ N₁ k j₁ Prf.hyp1.wk hj₁).eqTrans
        ((embed_congr (rowElimMat_off_miss N₁ s₁ d₁ c₁ k j₁ Prf.hyp1.wk hj₁ hne_kj (.orI₁ Prf.hyp0))).eqTrans
          embed_zero)
    have hbody := scalar_body_at (Γ := Δ) (matrix A₁ M₁ N₁)
      (matrix (rowElimMat N₁ s₁ d₁ c₁) N₁ N₁) i₁ j₁ k
    simpa only [Δ, A₁, M₁, N₁, d₁, s₁, c₁, i₁, j₁, k, Syn.shift] using
      hbody.eqTrans ((qmul_congr (.eqRefl _) hR).eqTrans (qmul_zero_right _))
  have hsum := qsum_two_terms scalarBody N dst src
    (scalarData (matrix A M N) (matrix (rowElimMat N src dst c) N N) i j)
    (embed (cell A i dst)) (embed (multiply (cell A i src) c))
    hdst hsrc hne (embed_canonical _) (embed_canonical _) h1 h2 hzero
  exact (embed_eq_iff _ _).iffMp
    ((matMul_cell_embedding A (colElimMat N dst src c) M N N i j hi hj).eqTrans
      (hsum.eqTrans (embed_add _ _).eqSymm))

theorem matMul_colElim_right_miss (A M N dst src c i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) (hnjd : Γ ⊢[PRAAx] neg (j ≐ dst)) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (colElimMat N dst src c) M N N) i j) (cell A i j) := by
  have hit : Γ ⊢[PRAAx] inst2 scalarBody j
      (scalarData (matrix A M N) (matrix (rowElimMat N src dst c) N N) i j) ≐
      embed (cell A i j) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix A M N) (matrix (rowElimMat N src dst c) N N) i j j
    have hA := matrix_lookup A M N i j hi hj
    have hR := (matrix_lookup (rowElimMat N src dst c) N N j j hj hj).eqTrans
      ((embed_congr (rowElimMat_diag N src dst c j j hj hj (.eqRefl j))).eqTrans embed_one)
    exact hbody.eqTrans ((qmul_congr hA hR).eqTrans (qmul_one_right _ (embed_canonical _)))
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix A M N) (matrix (rowElimMat N src dst c) N N) i j)) ≐ qzero) := by
    ipra_enter [hk]
    refine .impI ?_
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let d₁ := Syn.shift dst
    let s₁ := Syn.shift src
    let c₁ := Syn.shift c
    let i₁ := Syn.shift i
    let j₁ := Syn.shift j
    let k : PTm (n + 1) := var 0
    let Δ := neg (k ≐ j₁) :: lt k N₁ :: Γ.map Fm.shift
    have hj₁ : Δ ⊢[PRAAx] lt j₁ N₁ := by
      simpa only [Δ, j₁, N₁, Fm.shift, subst_lt, Syn.shift] using hj.shift.wk.wk
    have hnjd₁ : Δ ⊢[PRAAx] neg (j₁ ≐ d₁) := by
      simpa only [Δ, j₁, d₁, Fm.shift, neg, Fm.subst_imp, Fm.subst_eq, Fm.subst_bot, Syn.shift] using
        hnjd.shift.wk.wk
    have hR : Δ ⊢[PRAAx] cell (matrix (rowElimMat N₁ s₁ d₁ c₁) N₁ N₁) k j₁ ≐ qzero :=
      (matrix_lookup (rowElimMat N₁ s₁ d₁ c₁) N₁ N₁ k j₁ Prf.hyp1 hj₁).eqTrans
        ((embed_congr (rowElimMat_off_miss N₁ s₁ d₁ c₁ k j₁ Prf.hyp1 hj₁ Prf.hyp0 (.orI₂ hnjd₁))).eqTrans
          embed_zero)
    have hbody := scalar_body_at (Γ := Δ) (matrix A₁ M₁ N₁)
      (matrix (rowElimMat N₁ s₁ d₁ c₁) N₁ N₁) i₁ j₁ k
    simpa only [Δ, A₁, M₁, N₁, d₁, s₁, c₁, i₁, j₁, k, Syn.shift] using
      hbody.eqTrans ((qmul_congr (.eqRefl _) hR).eqTrans (qmul_zero_right _))
  have hsum := qsum_single_term scalarBody N j
    (scalarData (matrix A M N) (matrix (rowElimMat N src dst c) N N) i j)
    (embed (cell A i j)) hj (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp ((matMul_cell_embedding A (colElimMat N dst src c) M N N i j hi hj).eqTrans hsum)

private theorem rowElim_prod_cancel (m dst src c1 c2 : PTm n)
    (hdst : Γ ⊢[PRAAx] lt dst m) (hsrc : Γ ⊢[PRAAx] lt src m)
    (hne : Γ ⊢[PRAAx] neg (dst ≐ src)) (hc : Γ ⊢[PRAAx] rationalEq (add c1 c2) scalarZero) :
    Γ ⊢[PRAAx] matEq (matMul (rowElimMat m dst src c1) (rowElimMat m dst src c2) m m m)
      (identityMat m) m m := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matMul, subst_rowElimMat, subst_identityMat]
  let m₂ := Syn.shift (Syn.shift m)
  let d₂ := Syn.shift (Syn.shift dst)
  let s₂ := Syn.shift (Syn.shift src)
  let c1₂ := Syn.shift (Syn.shift c1)
  let c2₂ := Syn.shift (Syn.shift c2)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hd₂ : Δ ⊢[PRAAx] lt d₂ m₂ := by
    simpa only [Δ, d₂, m₂, Fm.shift, Function.comp_apply, List.map_map, subst_lt,
      Syn.shift] using hdst.shift.shift.wk.wk
  have hs₂ : Δ ⊢[PRAAx] lt s₂ m₂ := by
    simpa only [Δ, s₂, m₂, Fm.shift, Function.comp_apply, List.map_map, subst_lt,
      Syn.shift] using hsrc.shift.shift.wk.wk
  have hne₂ : Δ ⊢[PRAAx] neg (d₂ ≐ s₂) := by
    simpa only [Δ, d₂, s₂, Fm.shift, Function.comp_apply, List.map_map, neg, Fm.subst_imp,
      Fm.subst_eq, Fm.subst_bot, Syn.shift] using hne.shift.shift.wk.wk
  have hc₂ : Δ ⊢[PRAAx] rationalEq (add c1₂ c2₂) scalarZero := by
    simpa only [Δ, c1₂, c2₂, Fm.shift, Function.comp_apply, List.map_map, subst_rationalEq,
      RationalArithmetic.subst_add, RationalGaussianEmbedding.subst_scalarZero, Syn.shift] using
      hc.shift.shift.wk.wk
  let B := rowElimMat m₂ d₂ s₂ c2₂
  have hi : Δ ⊢[PRAAx] lt (var 1) m₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) m₂ := Prf.hyp0
  refine .orE (eq_or_ne (var 1) d₂) ?_ ?_
  · have hhit := matMul_rowElim_left_hit B m₂ m₂ d₂ s₂ c1₂ (var 1) (var 0)
      hd₂.wk hs₂.wk hne₂.wk hi.wk hj.wk Prf.hyp0
    refine .orE (eq_or_ne (var 0) s₂) ?_ ?_
    · have h0s : ((var 0 ≐ s₂) :: (var 1 ≐ d₂) :: Δ) ⊢[PRAAx] var 0 ≐ s₂ := Prf.hyp0
      have h1d : ((var 0 ≐ s₂) :: (var 1 ≐ d₂) :: Δ) ⊢[PRAAx] var 1 ≐ d₂ := Prf.hyp1
      have his : ((var 0 ≐ s₂) :: (var 1 ≐ d₂) :: Δ) ⊢[PRAAx] neg (d₂ ≐ var 0) :=
        .impI (.impE hne₂.wk.wk.wk (Prf.hyp0.eqTrans h0s.wk))
      have hBds : ((var 0 ≐ s₂) :: (var 1 ≐ d₂) :: Δ) ⊢[PRAAx] cell B d₂ (var 0) ≐ c2₂ :=
        rowElimMat_off_hit m₂ d₂ s₂ c2₂ d₂ (var 0) hd₂.wk.wk hj.wk.wk his (.eqRefl d₂) h0s
      have hBss : ((var 0 ≐ s₂) :: (var 1 ≐ d₂) :: Δ) ⊢[PRAAx] cell B s₂ (var 0) ≐ scalarOne :=
        rowElimMat_diag m₂ d₂ s₂ c2₂ s₂ (var 0) hs₂.wk.wk hj.wk.wk h0s.eqSymm
      have hmul : ((var 0 ≐ s₂) :: (var 1 ≐ d₂) :: Δ) ⊢[PRAAx]
          rationalEq (multiply c1₂ (cell B s₂ (var 0))) c1₂ :=
        rationalEq_trans (rationalEq_of_eq (multiply_congr (.eqRefl c1₂) hBss))
          (rationalEq_multiply_one_right c1₂)
      have hsum : ((var 0 ≐ s₂) :: (var 1 ≐ d₂) :: Δ) ⊢[PRAAx]
          add (cell B d₂ (var 0)) (multiply c1₂ (cell B s₂ (var 0))) ≐ add c1₂ c2₂ :=
        (add_rationalEq_congr (rationalEq_of_eq hBds) hmul).eqTrans (add_commutative c2₂ c1₂)
      have hId : ((var 0 ≐ s₂) :: (var 1 ≐ d₂) :: Δ) ⊢[PRAAx]
          cell (identityMat m₂) (var 1) (var 0) ≐ scalarZero :=
        identityMat_off m₂ (var 1) (var 0) hi.wk.wk hj.wk.wk
          (.impI (.impE hne₂.wk.wk.wk (h1d.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans h0s.wk))))
      exact rationalEq_trans hhit.wk (rationalEq_trans (rationalEq_of_eq hsum)
        (rationalEq_trans hc₂.wk.wk (rationalEq_of_eq hId.eqSymm)))
    · have hnes : (neg (var 0 ≐ s₂) :: (var 1 ≐ d₂) :: Δ) ⊢[PRAAx] neg (s₂ ≐ var 0) :=
        .impI (.impE (Prf.hyp0 : _ ⊢[PRAAx] neg (var 0 ≐ s₂)).wk Prf.hyp0.eqSymm)
      have hnsd : (neg (var 0 ≐ s₂) :: (var 1 ≐ d₂) :: Δ) ⊢[PRAAx] neg (s₂ ≐ d₂) :=
        .impI (.impE hne₂.wk.wk.wk Prf.hyp0.eqSymm)
      have hBss : (neg (var 0 ≐ s₂) :: (var 1 ≐ d₂) :: Δ) ⊢[PRAAx] cell B s₂ (var 0) ≐ scalarZero :=
        rowElimMat_off_miss m₂ d₂ s₂ c2₂ s₂ (var 0) hs₂.wk.wk hj.wk.wk hnes (.orI₁ hnsd)
      have hmulZ : (neg (var 0 ≐ s₂) :: (var 1 ≐ d₂) :: Δ) ⊢[PRAAx]
          multiply c1₂ (cell B s₂ (var 0)) ≐ scalarZero :=
        (multiply_congr (.eqRefl c1₂) hBss).eqTrans (multiply_zero_right c1₂)
      have hBmiss : (neg (var 0 ≐ s₂) :: (var 1 ≐ d₂) :: Δ) ⊢[PRAAx]
          cell B d₂ (var 0) ≐ cell (identityMat m₂) (var 1) (var 0) := by
        refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
        · exact (rowElimMat_diag m₂ d₂ s₂ c2₂ d₂ (var 0) hd₂.wk.wk.wk hj.wk.wk.wk
            (Prf.hyp1.wk.eqSymm.eqTrans Prf.hyp0)).eqTrans
              (identityMat_diag m₂ (var 1) (var 0) hi.wk.wk.wk hj.wk.wk.wk Prf.hyp0).eqSymm
        · have hndj : (neg (var 1 ≐ var 0) :: neg (var 0 ≐ s₂) :: (var 1 ≐ d₂) :: Δ) ⊢[PRAAx]
              neg (d₂ ≐ var 0) :=
            .impI (.impE Prf.hyp0.wk (Prf.hyp1.wk.wk.eqTrans Prf.hyp0))
          exact (rowElimMat_off_miss m₂ d₂ s₂ c2₂ d₂ (var 0) hd₂.wk.wk.wk hj.wk.wk.wk
            hndj (.orI₂ Prf.hyp1)).eqTrans
              (identityMat_off m₂ (var 1) (var 0) hi.wk.wk.wk hj.wk.wk.wk Prf.hyp0).eqSymm
      have hsum : (neg (var 0 ≐ s₂) :: (var 1 ≐ d₂) :: Δ) ⊢[PRAAx]
          rationalEq (add (cell B d₂ (var 0)) (multiply c1₂ (cell B s₂ (var 0)))) (cell B d₂ (var 0)) :=
        rationalEq_trans (rationalEq_of_eq (add_congr (.eqRefl _) hmulZ))
          (rationalEq_add_zero_right _)
      exact rationalEq_trans hhit.wk (rationalEq_trans hsum (rationalEq_of_eq hBmiss))
  · have hmiss := matMul_rowElim_left_miss B m₂ m₂ d₂ s₂ c1₂ (var 1) (var 0)
      hi.wk hj.wk Prf.hyp0
    have hBid : (neg (var 1 ≐ d₂) :: Δ) ⊢[PRAAx] cell B (var 1) (var 0) ≐
        cell (identityMat m₂) (var 1) (var 0) := by
      refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
      · exact (rowElimMat_diag m₂ d₂ s₂ c2₂ (var 1) (var 0) hi.wk.wk hj.wk.wk Prf.hyp0).eqTrans
          (identityMat_diag m₂ (var 1) (var 0) hi.wk.wk hj.wk.wk Prf.hyp0).eqSymm
      · exact (rowElimMat_off_miss m₂ d₂ s₂ c2₂ (var 1) (var 0) hi.wk.wk hj.wk.wk
          Prf.hyp0 (.orI₁ Prf.hyp1)).eqTrans
          (identityMat_off m₂ (var 1) (var 0) hi.wk.wk hj.wk.wk Prf.hyp0).eqSymm
    exact rationalEq_trans hmiss (rationalEq_of_eq hBid)

theorem unimodular_rowElim (p m dst src c : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hdst : Γ ⊢[PRAAx] lt dst m) (hsrc : Γ ⊢[PRAAx] lt src m)
    (hne : Γ ⊢[PRAAx] neg (dst ≐ src)) (hc : Γ ⊢[PRAAx] integral p c) :
    Γ ⊢[PRAAx] unimodular p (rowElimMat m dst src c) (rowElimMat m dst src (negative c)) m := by
  have hiNeg : Γ ⊢[PRAAx] integral p (negative c) :=
    RationalDeterminantPrimeIntegral.integral_negative p c hp hc
  have h1 := rowElim_prod_cancel m dst src c (negative c) hdst hsrc hne
    (rationalEq_of_eq (subtract_self c))
  have h2 := rowElim_prod_cancel m dst src (negative c) c hdst hsrc hne
    (rationalEq_neg_add_self c)
  exact .andI (integralRect_rowElimMat p m dst src c hp hc)
    (.andI (integralRect_rowElimMat p m dst src (negative c) hp hiNeg) (.andI h1 h2))

theorem unimodular_colElim (p m dst src c : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hdst : Γ ⊢[PRAAx] lt dst m) (hsrc : Γ ⊢[PRAAx] lt src m)
    (hne : Γ ⊢[PRAAx] neg (dst ≐ src)) (hc : Γ ⊢[PRAAx] integral p c) :
    Γ ⊢[PRAAx] unimodular p (colElimMat m dst src c) (colElimMat m dst src (negative c)) m :=
  unimodular_rowElim p m src dst c hp hsrc hdst (.impI (.impE hne.wk Prf.hyp0.eqSymm)) hc

/-! ## Section 3: Frobenius First-Column and First-Row Elimination Matrices -/

private def negVecBody : PTm 2 := negative (entry (var 1) (var 0))

def negVec (m v : PTm n) : PTm n := sequence negVecBody m v

ipra_subst negVec [subst_sequence]

theorem negVec_at (m v i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (negVec m v) i ≐ negative (entry v i) := by
  refine (sequence_decode negVecBody hi).eqTrans ?_
  simp only [negVecBody, inst2, RationalArithmetic.subst_negative, subst_entry,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact .eqRefl _

private def firstColElimBody : PTm 3 :=
  condVal (isEq (var 0) (var 1)) scalarOne
    (condVal (isLt zero (var 0) * isEq (var 1) zero) (entry (var 2) (var 0)) scalarZero)

def firstColElimMat (m v : PTm n) : PTm n := table firstColElimBody m m v

ipra_subst firstColElimMat [subst_table]

theorem firstColElimMat_at (m v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (firstColElimMat m v) i j ≐
      condVal (isEq i j) scalarOne (condVal (isLt zero i * isEq j zero) (entry v i) scalarZero) := by
  refine (table_lookup firstColElimBody m m v i j hi hj).eqTrans ?_
  simp only [firstColElimBody, inst3, subst_condVal, subst_isEq, subst_isLt, PTm.subst_mul,
    ConciseIPRA.PTm.subst_zero, subst_entry, RationalGaussianEmbedding.subst_scalarOne,
    RationalGaussianEmbedding.subst_scalarZero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact .eqRefl _

theorem firstColElimMat_diag (m v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hij : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] cell (firstColElimMat m v) i j ≐ scalarOne :=
  (firstColElimMat_at m v i j hi hj).eqTrans (condVal_one (isEq_of_eq hij))

theorem firstColElimMat_succ_zero (m v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hipos : Γ ⊢[PRAAx] lt zero i) (hjz : Γ ⊢[PRAAx] j ≐ zero) :
    Γ ⊢[PRAAx] cell (firstColElimMat m v) i j ≐ entry v i := by
  have hne : Γ ⊢[PRAAx] neg (i ≐ j) :=
    .impI (lt_irrefl zero Fm.bot (lt_congr (.eqRefl zero) (Prf.hyp0.eqTrans hjz.wk) hipos.wk))
  have b0 := (firstColElimMat_at m v i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))
  have b1 : Γ ⊢[PRAAx] isLt zero i * isEq j zero ≐ one :=
    (congrMul (isLt_of_lt hipos) (isEq_of_eq hjz)).eqTrans (one_mul one)
  exact b0.eqTrans (condVal_one b1)

theorem firstColElimMat_off_zero (m v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hne : Γ ⊢[PRAAx] neg (i ≐ j))
    (hmiss : Γ ⊢[PRAAx] (i ≐ zero) ⋎ neg (j ≐ zero)) :
    Γ ⊢[PRAAx] cell (firstColElimMat m v) i j ≐ scalarZero := by
  have b0 := (firstColElimMat_at m v i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))
  have bZ : Γ ⊢[PRAAx] isLt zero i * isEq j zero ≐ zero := by
    refine .orE hmiss ?_ ?_
    · exact (congrMul (isLt_of_le (le_congr Prf.hyp0.eqSymm (.eqRefl zero) (le_refl zero))) (.eqRefl _)).eqTrans
        (zero_mul _)
    · exact (congrMul (.eqRefl _) (isEq_of_ne Prf.hyp0)).eqTrans (mul_zero _)
  exact b0.eqTrans (condVal_zero bZ)

theorem integralRect_firstColElimMat (p m v : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hv : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt zero (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift v) (var 0)))) :
    Γ ⊢[PRAAx] integralRect p (firstColElimMat m v) m m := by
  refine integralRect_intro p (firstColElimMat m v) m m ?_
  simp only [Syn.shift, subst_firstColElimMat]
  let p₂ := Syn.shift (Syn.shift p)
  let m₂ := Syn.shift (Syn.shift m)
  let v₂ := Syn.shift (Syn.shift v)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, Function.comp_apply, List.map_map,
      AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.shift.wk.wk
  have hv₂ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₂) ⟶ lt zero (var 0) ⟶
      integral (Syn.shift p₂) (entry (Syn.shift v₂) (var 0))) := by
    simpa only [Δ, p₂, m₂, v₂, Fm.shift, Function.comp_apply, List.map_map, Fm.subst_all,
      Fm.subst_imp, subst_lt, ConciseIPRA.PTm.subst_zero, subst_integral, subst_entry,
      Syn.subst_var, Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hv.shift.shift.wk.wk
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · exact integral_congr (.eqRefl p₂)
      (firstColElimMat_diag m₂ v₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqSymm
      (integral_one p₂ hp₂.wk)
  · refine .orE (eq_or_ne (var 1) zero) ?_ ?_
    · exact integral_congr (.eqRefl p₂)
        (firstColElimMat_off_zero m₂ v₂ (var 1) (var 0) Prf.hyp1.wk.wk Prf.hyp0.wk.wk
          Prf.hyp1 (.orI₁ Prf.hyp0)).eqSymm (integral_zero p₂ hp₂.wk.wk)
    · refine .orE (eq_or_ne (var 0) zero) ?_ ?_
      · have hipos : ((var 0 ≐ zero) :: neg (var 1 ≐ zero) :: neg (var 1 ≐ var 0) :: Δ) ⊢[PRAAx]
            lt zero (var 1) :=
          Order.lt_of_le_of_ne (zero_le (var 1))
            (.impI (.impE Prf.hyp1.wk Prf.hyp0.eqSymm))
        have hint : ((var 0 ≐ zero) :: neg (var 1 ≐ zero) :: neg (var 1 ≐ var 0) :: Δ) ⊢[PRAAx]
            integral p₂ (entry v₂ (var 1)) := by
          have ru : Δ ⊢[PRAAx] lt (var 1) m₂ ⟶ lt zero (var 1) ⟶
              integral p₂ (entry v₂ (var 1)) := by
            simpa only [Fm.subst_imp, subst_lt, ConciseIPRA.PTm.subst_zero, subst_integral, subst_entry,
              Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hv₂.allE (var 1)
          exact (ru.wk.wk.wk.impE Prf.hyp1.wk.wk.wk).impE hipos
        exact integral_congr (.eqRefl p₂)
          (firstColElimMat_succ_zero m₂ v₂ (var 1) (var 0) Prf.hyp1.wk.wk.wk Prf.hyp0.wk.wk.wk
            hipos Prf.hyp0).eqSymm hint
      · exact integral_congr (.eqRefl p₂)
          (firstColElimMat_off_zero m₂ v₂ (var 1) (var 0) Prf.hyp1.wk.wk.wk Prf.hyp0.wk.wk.wk
            Prf.hyp1.wk (.orI₂ Prf.hyp0)).eqSymm (integral_zero p₂ hp₂.wk.wk.wk)

theorem matMul_firstColElim_left_zero (A M N v j : PTm n) (hM : Γ ⊢[PRAAx] lt zero M)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (firstColElimMat M v) A M M N) zero j) (cell A zero j) := by
  have hit : Γ ⊢[PRAAx] inst2 scalarBody zero
      (scalarData (matrix (firstColElimMat M v) M M) (matrix A M N) zero j) ≐
      embed (cell A zero j) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix (firstColElimMat M v) M M) (matrix A M N) zero j zero
    have hF := (matrix_lookup (firstColElimMat M v) M M zero zero hM hM).eqTrans
      ((embed_congr (firstColElimMat_diag M v zero zero hM hM (.eqRefl zero))).eqTrans embed_one)
    have hA := matrix_lookup A M N zero j hM hj
    exact hbody.eqTrans ((qmul_congr hF hA).eqTrans (one_mul_canonical _ (embed_canonical _)))
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶ neg (var 0 ≐ Syn.shift zero) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix (firstColElimMat M v) M M) (matrix A M N) zero j)) ≐ qzero) := by
    ipra_enter [hk]
    refine .impI ?_
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let v₁ := Syn.shift v
    let j₁ := Syn.shift j
    let k : PTm (n + 1) := var 0
    let Δ := neg (k ≐ zero) :: lt k M₁ :: Γ.map Fm.shift
    have hM₁ : Δ ⊢[PRAAx] lt zero M₁ := by
      simpa only [Δ, M₁, Fm.shift, subst_lt, ConciseIPRA.PTm.subst_zero, Syn.shift] using hM.shift.wk.wk
    have hne : Δ ⊢[PRAAx] neg (zero ≐ k) :=
      .impI (.impE (Prf.hyp0 : Δ ⊢[PRAAx] neg (k ≐ zero)).wk Prf.hyp0.eqSymm)
    have hF : Δ ⊢[PRAAx] cell (matrix (firstColElimMat M₁ v₁) M₁ M₁) zero k ≐ qzero :=
      (matrix_lookup (firstColElimMat M₁ v₁) M₁ M₁ zero k hM₁ Prf.hyp1).eqTrans
        ((embed_congr (firstColElimMat_off_zero M₁ v₁ zero k hM₁ Prf.hyp1 hne
          (.orI₁ (.eqRefl zero)))).eqTrans embed_zero)
    have hbody := scalar_body_at (Γ := Δ) (matrix (firstColElimMat M₁ v₁) M₁ M₁)
      (matrix A₁ M₁ N₁) zero j₁ k
    simpa only [Δ, A₁, M₁, N₁, v₁, j₁, k, ConciseIPRA.PTm.subst_zero, Syn.shift] using
      hbody.eqTrans ((qmul_congr hF (.eqRefl _)).eqTrans (qmul_zero_left _))
  have hsum := qsum_single_term scalarBody M zero
    (scalarData (matrix (firstColElimMat M v) M M) (matrix A M N) zero j)
    (embed (cell A zero j)) hM (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp ((matMul_cell_embedding (firstColElimMat M v) A M M N zero j hM hj).eqTrans hsum)

theorem matMul_firstColElim_left_pos (A M N v i j : PTm n) (hM : Γ ⊢[PRAAx] lt zero M)
    (hi : Γ ⊢[PRAAx] lt i M) (hipos : Γ ⊢[PRAAx] lt zero i) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (firstColElimMat M v) A M M N) i j)
      (add (cell A i j) (multiply (entry v i) (cell A zero j))) := by
  have hne : Γ ⊢[PRAAx] neg (i ≐ zero) :=
    .impI (lt_irrefl zero Fm.bot (lt_congr (.eqRefl zero) Prf.hyp0 hipos.wk))
  have h1 : Γ ⊢[PRAAx] inst2 scalarBody i
      (scalarData (matrix (firstColElimMat M v) M M) (matrix A M N) i j) ≐
      embed (cell A i j) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix (firstColElimMat M v) M M) (matrix A M N) i j i
    have hF := (matrix_lookup (firstColElimMat M v) M M i i hi hi).eqTrans
      ((embed_congr (firstColElimMat_diag M v i i hi hi (.eqRefl i))).eqTrans embed_one)
    have hA := matrix_lookup A M N i j hi hj
    exact hbody.eqTrans ((qmul_congr hF hA).eqTrans (one_mul_canonical _ (embed_canonical _)))
  have h2 : Γ ⊢[PRAAx] inst2 scalarBody zero
      (scalarData (matrix (firstColElimMat M v) M M) (matrix A M N) i j) ≐
      embed (multiply (entry v i) (cell A zero j)) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix (firstColElimMat M v) M M) (matrix A M N) i j zero
    have hF := (matrix_lookup (firstColElimMat M v) M M i zero hi hM).eqTrans
      (embed_congr (firstColElimMat_succ_zero M v i zero hi hM hipos (.eqRefl zero)))
    have hA := matrix_lookup A M N zero j hM hj
    exact hbody.eqTrans ((qmul_congr hF hA).eqTrans (embed_multiply (entry v i) (cell A zero j)).eqSymm)
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶ neg (var 0 ≐ Syn.shift i) ⟶
      neg (var 0 ≐ Syn.shift zero) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix (firstColElimMat M v) M M) (matrix A M N) i j)) ≐ qzero) := by
    ipra_enter [hk]
    refine .impI (.impI ?_)
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let v₁ := Syn.shift v
    let i₁ := Syn.shift i
    let j₁ := Syn.shift j
    let k : PTm (n + 1) := var 0
    let Δ := neg (k ≐ zero) :: neg (k ≐ i₁) :: lt k M₁ :: Γ.map Fm.shift
    have hi₁ : Δ ⊢[PRAAx] lt i₁ M₁ := by
      simpa only [Δ, i₁, M₁, Fm.shift, subst_lt, Syn.shift] using hi.shift.wk.wk.wk
    have hne_ik : Δ ⊢[PRAAx] neg (i₁ ≐ k) :=
      .impI (.impE (Prf.hyp1 : Δ ⊢[PRAAx] neg (k ≐ i₁)).wk Prf.hyp0.eqSymm)
    have hF : Δ ⊢[PRAAx] cell (matrix (firstColElimMat M₁ v₁) M₁ M₁) i₁ k ≐ qzero :=
      (matrix_lookup (firstColElimMat M₁ v₁) M₁ M₁ i₁ k hi₁ Prf.hyp1.wk).eqTrans
        ((embed_congr (firstColElimMat_off_zero M₁ v₁ i₁ k hi₁ Prf.hyp1.wk hne_ik
          (.orI₂ Prf.hyp0))).eqTrans embed_zero)
    have hbody := scalar_body_at (Γ := Δ) (matrix (firstColElimMat M₁ v₁) M₁ M₁)
      (matrix A₁ M₁ N₁) i₁ j₁ k
    simpa only [Δ, A₁, M₁, N₁, v₁, i₁, j₁, k, ConciseIPRA.PTm.subst_zero, Syn.shift] using
      hbody.eqTrans ((qmul_congr hF (.eqRefl _)).eqTrans (qmul_zero_left _))
  have hsum := qsum_two_terms scalarBody M i zero
    (scalarData (matrix (firstColElimMat M v) M M) (matrix A M N) i j)
    (embed (cell A i j)) (embed (multiply (entry v i) (cell A zero j)))
    hi hM hne (embed_canonical _) (embed_canonical _) h1 h2 hzero
  exact (embed_eq_iff _ _).iffMp
    ((matMul_cell_embedding (firstColElimMat M v) A M M N i j hi hj).eqTrans
      (hsum.eqTrans (embed_add _ _).eqSymm))

private def firstRowElimBody : PTm 3 :=
  condVal (isEq (var 0) (var 1)) scalarOne
    (condVal (isEq (var 0) zero * isLt zero (var 1)) (entry (var 2) (var 1)) scalarZero)

def firstRowElimMat (m v : PTm n) : PTm n := table firstRowElimBody m m v

ipra_subst firstRowElimMat [subst_table]

theorem firstRowElimMat_at (m v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (firstRowElimMat m v) i j ≐
      condVal (isEq i j) scalarOne (condVal (isEq i zero * isLt zero j) (entry v j) scalarZero) := by
  refine (table_lookup firstRowElimBody m m v i j hi hj).eqTrans ?_
  simp only [firstRowElimBody, inst3, subst_condVal, subst_isEq, subst_isLt, PTm.subst_mul,
    ConciseIPRA.PTm.subst_zero, subst_entry, RationalGaussianEmbedding.subst_scalarOne,
    RationalGaussianEmbedding.subst_scalarZero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact .eqRefl _

theorem firstRowElimMat_diag (m v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hij : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] cell (firstRowElimMat m v) i j ≐ scalarOne :=
  (firstRowElimMat_at m v i j hi hj).eqTrans (condVal_one (isEq_of_eq hij))

theorem firstRowElimMat_zero_succ (m v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hiz : Γ ⊢[PRAAx] i ≐ zero) (hjpos : Γ ⊢[PRAAx] lt zero j) :
    Γ ⊢[PRAAx] cell (firstRowElimMat m v) i j ≐ entry v j := by
  have hne : Γ ⊢[PRAAx] neg (i ≐ j) :=
    .impI (lt_irrefl zero Fm.bot (lt_congr (.eqRefl zero) (Prf.hyp0.eqSymm.eqTrans hiz.wk) hjpos.wk))
  have b0 := (firstRowElimMat_at m v i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))
  have b1 : Γ ⊢[PRAAx] isEq i zero * isLt zero j ≐ one :=
    (congrMul (isEq_of_eq hiz) (isLt_of_lt hjpos)).eqTrans (one_mul one)
  exact b0.eqTrans (condVal_one b1)

theorem firstRowElimMat_off_zero (m v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) (hne : Γ ⊢[PRAAx] neg (i ≐ j))
    (hmiss : Γ ⊢[PRAAx] neg (i ≐ zero) ⋎ (j ≐ zero)) :
    Γ ⊢[PRAAx] cell (firstRowElimMat m v) i j ≐ scalarZero := by
  have b0 := (firstRowElimMat_at m v i j hi hj).eqTrans (condVal_zero (isEq_of_ne hne))
  have bZ : Γ ⊢[PRAAx] isEq i zero * isLt zero j ≐ zero := by
    refine .orE hmiss ?_ ?_
    · exact (congrMul (isEq_of_ne Prf.hyp0) (.eqRefl _)).eqTrans (zero_mul _)
    · exact (congrMul (.eqRefl _) (isLt_of_le (le_congr Prf.hyp0.eqSymm (.eqRefl zero) (le_refl zero)))).eqTrans
        (mul_zero _)
  exact b0.eqTrans (condVal_zero bZ)

theorem integralRect_firstRowElimMat (p m v : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hv : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt zero (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift v) (var 0)))) :
    Γ ⊢[PRAAx] integralRect p (firstRowElimMat m v) m m := by
  refine integralRect_intro p (firstRowElimMat m v) m m ?_
  simp only [Syn.shift, subst_firstRowElimMat]
  let p₂ := Syn.shift (Syn.shift p)
  let m₂ := Syn.shift (Syn.shift m)
  let v₂ := Syn.shift (Syn.shift v)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hp₂ : Δ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p₂ := by
    simpa only [Δ, p₂, Fm.shift, Function.comp_apply, List.map_map,
      AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.shift.wk.wk
  have hv₂ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₂) ⟶ lt zero (var 0) ⟶
      integral (Syn.shift p₂) (entry (Syn.shift v₂) (var 0))) := by
    simpa only [Δ, p₂, m₂, v₂, Fm.shift, Function.comp_apply, List.map_map, Fm.subst_all,
      Fm.subst_imp, subst_lt, ConciseIPRA.PTm.subst_zero, subst_integral, subst_entry,
      Syn.subst_var, Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hv.shift.shift.wk.wk
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · exact integral_congr (.eqRefl p₂)
      (firstRowElimMat_diag m₂ v₂ (var 1) (var 0) Prf.hyp1.wk Prf.hyp0.wk Prf.hyp0).eqSymm
      (integral_one p₂ hp₂.wk)
  · refine .orE (eq_or_ne (var 0) zero) ?_ ?_
    · exact integral_congr (.eqRefl p₂)
        (firstRowElimMat_off_zero m₂ v₂ (var 1) (var 0) Prf.hyp1.wk.wk Prf.hyp0.wk.wk
          Prf.hyp1 (.orI₂ Prf.hyp0)).eqSymm (integral_zero p₂ hp₂.wk.wk)
    · refine .orE (eq_or_ne (var 1) zero) ?_ ?_
      · have hjpos : ((var 1 ≐ zero) :: neg (var 0 ≐ zero) :: neg (var 1 ≐ var 0) :: Δ) ⊢[PRAAx]
            lt zero (var 0) :=
          Order.lt_of_le_of_ne (zero_le (var 0))
            (.impI (.impE Prf.hyp1.wk Prf.hyp0.eqSymm))
        have hint : ((var 1 ≐ zero) :: neg (var 0 ≐ zero) :: neg (var 1 ≐ var 0) :: Δ) ⊢[PRAAx]
            integral p₂ (entry v₂ (var 0)) := by
          have ru : Δ ⊢[PRAAx] lt (var 0) m₂ ⟶ lt zero (var 0) ⟶
              integral p₂ (entry v₂ (var 0)) := by
            simpa only [Fm.subst_imp, subst_lt, ConciseIPRA.PTm.subst_zero, subst_integral, subst_entry,
              Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hv₂.allE (var 0)
          exact (ru.wk.wk.wk.impE Prf.hyp0.wk.wk.wk).impE hjpos
        exact integral_congr (.eqRefl p₂)
          (firstRowElimMat_zero_succ m₂ v₂ (var 1) (var 0) Prf.hyp1.wk.wk.wk Prf.hyp0.wk.wk.wk
            Prf.hyp0 hjpos).eqSymm hint
      · exact integral_congr (.eqRefl p₂)
          (firstRowElimMat_off_zero m₂ v₂ (var 1) (var 0) Prf.hyp1.wk.wk.wk Prf.hyp0.wk.wk.wk
            Prf.hyp1.wk (.orI₁ Prf.hyp0)).eqSymm (integral_zero p₂ hp₂.wk.wk.wk)

theorem matMul_firstRowElim_right_zero (A M N v i : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hN : Γ ⊢[PRAAx] lt zero N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (firstRowElimMat N v) M N N) i zero) (cell A i zero) := by
  have hit : Γ ⊢[PRAAx] inst2 scalarBody zero
      (scalarData (matrix A M N) (matrix (firstRowElimMat N v) N N) i zero) ≐
      embed (cell A i zero) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix A M N) (matrix (firstRowElimMat N v) N N) i zero zero
    have hA := matrix_lookup A M N i zero hi hN
    have hF := (matrix_lookup (firstRowElimMat N v) N N zero zero hN hN).eqTrans
      ((embed_congr (firstRowElimMat_diag N v zero zero hN hN (.eqRefl zero))).eqTrans embed_one)
    exact hbody.eqTrans ((qmul_congr hA hF).eqTrans (qmul_one_right _ (embed_canonical _)))
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift zero) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix A M N) (matrix (firstRowElimMat N v) N N) i zero)) ≐ qzero) := by
    ipra_enter [hk]
    refine .impI ?_
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let v₁ := Syn.shift v
    let i₁ := Syn.shift i
    let k : PTm (n + 1) := var 0
    let Δ := neg (k ≐ zero) :: lt k N₁ :: Γ.map Fm.shift
    have hN₁ : Δ ⊢[PRAAx] lt zero N₁ := by
      simpa only [Δ, N₁, Fm.shift, subst_lt, ConciseIPRA.PTm.subst_zero, Syn.shift] using hN.shift.wk.wk
    have hF : Δ ⊢[PRAAx] cell (matrix (firstRowElimMat N₁ v₁) N₁ N₁) k zero ≐ qzero :=
      (matrix_lookup (firstRowElimMat N₁ v₁) N₁ N₁ k zero Prf.hyp1 hN₁).eqTrans
        ((embed_congr (firstRowElimMat_off_zero N₁ v₁ k zero Prf.hyp1 hN₁ Prf.hyp0
          (.orI₂ (.eqRefl zero)))).eqTrans embed_zero)
    have hbody := scalar_body_at (Γ := Δ) (matrix A₁ M₁ N₁)
      (matrix (firstRowElimMat N₁ v₁) N₁ N₁) i₁ zero k
    simpa only [Δ, A₁, M₁, N₁, v₁, i₁, k, ConciseIPRA.PTm.subst_zero, Syn.shift] using
      hbody.eqTrans ((qmul_congr (.eqRefl _) hF).eqTrans (qmul_zero_right _))
  have hsum := qsum_single_term scalarBody N zero
    (scalarData (matrix A M N) (matrix (firstRowElimMat N v) N N) i zero)
    (embed (cell A i zero)) hN (embed_canonical _) hit hzero
  exact (embed_eq_iff _ _).iffMp ((matMul_cell_embedding A (firstRowElimMat N v) M N N i zero hi hN).eqTrans hsum)

theorem matMul_firstRowElim_right_pos (A M N v i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (hN : Γ ⊢[PRAAx] lt zero N) (hj : Γ ⊢[PRAAx] lt j N) (hjpos : Γ ⊢[PRAAx] lt zero j) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul A (firstRowElimMat N v) M N N) i j)
      (add (cell A i j) (multiply (cell A i zero) (entry v j))) := by
  have hne : Γ ⊢[PRAAx] neg (j ≐ zero) :=
    .impI (lt_irrefl zero Fm.bot (lt_congr (.eqRefl zero) Prf.hyp0 hjpos.wk))
  have h1 : Γ ⊢[PRAAx] inst2 scalarBody j
      (scalarData (matrix A M N) (matrix (firstRowElimMat N v) N N) i j) ≐
      embed (cell A i j) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix A M N) (matrix (firstRowElimMat N v) N N) i j j
    have hA := matrix_lookup A M N i j hi hj
    have hF := (matrix_lookup (firstRowElimMat N v) N N j j hj hj).eqTrans
      ((embed_congr (firstRowElimMat_diag N v j j hj hj (.eqRefl j))).eqTrans embed_one)
    exact hbody.eqTrans ((qmul_congr hA hF).eqTrans (qmul_one_right _ (embed_canonical _)))
  have h2 : Γ ⊢[PRAAx] inst2 scalarBody zero
      (scalarData (matrix A M N) (matrix (firstRowElimMat N v) N N) i j) ≐
      embed (multiply (cell A i zero) (entry v j)) := by
    have hbody := scalar_body_at (Γ := Γ) (matrix A M N) (matrix (firstRowElimMat N v) N N) i j zero
    have hA := matrix_lookup A M N i zero hi hN
    have hF := (matrix_lookup (firstRowElimMat N v) N N zero j hN hj).eqTrans
      (embed_congr (firstRowElimMat_zero_succ N v zero j hN hj (.eqRefl zero) hjpos))
    exact hbody.eqTrans ((qmul_congr hA hF).eqTrans (embed_multiply (cell A i zero) (entry v j)).eqSymm)
  have hzero : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      neg (var 0 ≐ Syn.shift zero) ⟶
      inst2 scalarBody (var 0)
        (Syn.shift (scalarData (matrix A M N) (matrix (firstRowElimMat N v) N N) i j)) ≐ qzero) := by
    ipra_enter [hk]
    refine .impI (.impI ?_)
    let A₁ := Syn.shift A
    let M₁ := Syn.shift M
    let N₁ := Syn.shift N
    let v₁ := Syn.shift v
    let i₁ := Syn.shift i
    let j₁ := Syn.shift j
    let k : PTm (n + 1) := var 0
    let Δ := neg (k ≐ zero) :: neg (k ≐ j₁) :: lt k N₁ :: Γ.map Fm.shift
    have hj₁ : Δ ⊢[PRAAx] lt j₁ N₁ := by
      simpa only [Δ, j₁, N₁, Fm.shift, subst_lt, Syn.shift] using hj.shift.wk.wk.wk
    have hF : Δ ⊢[PRAAx] cell (matrix (firstRowElimMat N₁ v₁) N₁ N₁) k j₁ ≐ qzero :=
      (matrix_lookup (firstRowElimMat N₁ v₁) N₁ N₁ k j₁ Prf.hyp1.wk hj₁).eqTrans
        ((embed_congr (firstRowElimMat_off_zero N₁ v₁ k j₁ Prf.hyp1.wk hj₁ Prf.hyp1
          (.orI₁ Prf.hyp0))).eqTrans embed_zero)
    have hbody := scalar_body_at (Γ := Δ) (matrix A₁ M₁ N₁)
      (matrix (firstRowElimMat N₁ v₁) N₁ N₁) i₁ j₁ k
    simpa only [Δ, A₁, M₁, N₁, v₁, i₁, j₁, k, ConciseIPRA.PTm.subst_zero, Syn.shift] using
      hbody.eqTrans ((qmul_congr (.eqRefl _) hF).eqTrans (qmul_zero_right _))
  have hsum := qsum_two_terms scalarBody N j zero
    (scalarData (matrix A M N) (matrix (firstRowElimMat N v) N N) i j)
    (embed (cell A i j)) (embed (multiply (cell A i zero) (entry v j)))
    hj hN hne (embed_canonical _) (embed_canonical _) h1 h2 hzero
  exact (embed_eq_iff _ _).iffMp
    ((matMul_cell_embedding A (firstRowElimMat N v) M N N i j hi hj).eqTrans
      (hsum.eqTrans (embed_add _ _).eqSymm))

private theorem firstColElim_prod_cancel (m v w : PTm n)
    (hc : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt zero (var 0) ⟶
      rationalEq (add (entry (Syn.shift w) (var 0)) (entry (Syn.shift v) (var 0))) scalarZero)) :
    Γ ⊢[PRAAx] matEq (matMul (firstColElimMat m v) (firstColElimMat m w) m m m)
      (identityMat m) m m := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matMul, subst_firstColElimMat, subst_identityMat]
  let m₂ := Syn.shift (Syn.shift m)
  let v₂ := Syn.shift (Syn.shift v)
  let w₂ := Syn.shift (Syn.shift w)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hc₂ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₂) ⟶ lt zero (var 0) ⟶
      rationalEq (add (entry (Syn.shift w₂) (var 0)) (entry (Syn.shift v₂) (var 0))) scalarZero) := by
    simpa only [Δ, m₂, v₂, w₂, Fm.shift, Function.comp_apply, List.map_map, Fm.subst_all,
      Fm.subst_imp, subst_lt, ConciseIPRA.PTm.subst_zero, subst_rationalEq,
      RationalArithmetic.subst_add, subst_entry, RationalGaussianEmbedding.subst_scalarZero,
      Syn.subst_var, Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hc.shift.shift.wk.wk
  let B := firstColElimMat m₂ w₂
  have hi : Δ ⊢[PRAAx] lt (var 1) m₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) m₂ := Prf.hyp0
  have hM : Δ ⊢[PRAAx] lt zero m₂ := le_trans (Order.lt_succ_of_le (zero_le (var 0))) hj
  refine .orE (eq_or_ne (var 1) zero) ?_ ?_
  · have hleft : ((var 1 ≐ zero) :: Δ) ⊢[PRAAx]
        rationalEq (cell (matMul (firstColElimMat m₂ v₂) B m₂ m₂ m₂) zero (var 0)) (cell B zero (var 0)) :=
      matMul_firstColElim_left_zero B m₂ m₂ v₂ (var 0) hM.wk hj.wk
    have hiz : ((var 1 ≐ zero) :: Δ) ⊢[PRAAx]
        cell B zero (var 0) ≐ cell (identityMat m₂) (var 1) (var 0) := by
      refine .orE (eq_or_ne (var 0) zero) ?_ ?_
      · exact (firstColElimMat_diag m₂ w₂ zero (var 0) hM.wk.wk hj.wk.wk Prf.hyp0.eqSymm).eqTrans
          (identityMat_diag m₂ (var 1) (var 0) hi.wk.wk hj.wk.wk (Prf.hyp1.eqTrans Prf.hyp0.eqSymm)).eqSymm
      · have hne0 : (neg (var 0 ≐ zero) :: (var 1 ≐ zero) :: Δ) ⊢[PRAAx] neg (zero ≐ var 0) :=
          .impI (.impE Prf.hyp0.wk Prf.hyp0.eqSymm)
        have hneij : (neg (var 0 ≐ zero) :: (var 1 ≐ zero) :: Δ) ⊢[PRAAx] neg (var 1 ≐ var 0) :=
          .impI (.impE Prf.hyp0.wk (Prf.hyp0.eqSymm.eqTrans Prf.hyp1.wk))
        exact (firstColElimMat_off_zero m₂ w₂ zero (var 0) hM.wk.wk hj.wk.wk hne0 (.orI₁ (.eqRefl zero))).eqTrans
          (identityMat_off m₂ (var 1) (var 0) hi.wk.wk hj.wk.wk hneij).eqSymm
    have hmul : ((var 1 ≐ zero) :: Δ) ⊢[PRAAx]
        rationalEq (cell (matMul (firstColElimMat m₂ v₂) B m₂ m₂ m₂) (var 1) (var 0))
          (cell B zero (var 0)) :=
      rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl _) Prf.hyp0 (.eqRefl _))) hleft
    exact rationalEq_trans hmul (rationalEq_of_eq hiz)
  · have hipos : (neg (var 1 ≐ zero) :: Δ) ⊢[PRAAx] lt zero (var 1) :=
      Order.lt_of_le_of_ne (zero_le (var 1)) (.impI (.impE Prf.hyp0.wk Prf.hyp0.eqSymm))
    have hpos := matMul_firstColElim_left_pos B m₂ m₂ v₂ (var 1) (var 0) hM.wk hi.wk hipos hj.wk
    refine .orE (eq_or_ne (var 0) zero) ?_ ?_
    · have h0z : ((var 0 ≐ zero) :: neg (var 1 ≐ zero) :: Δ) ⊢[PRAAx] var 0 ≐ zero := Prf.hyp0
      have h1nz : ((var 0 ≐ zero) :: neg (var 1 ≐ zero) :: Δ) ⊢[PRAAx] neg (var 1 ≐ zero) := Prf.hyp1
      have hB1 : ((var 0 ≐ zero) :: neg (var 1 ≐ zero) :: Δ) ⊢[PRAAx] cell B (var 1) (var 0) ≐ entry w₂ (var 1) :=
        firstColElimMat_succ_zero m₂ w₂ (var 1) (var 0) hi.wk.wk hj.wk.wk hipos.wk h0z
      have hB0 : ((var 0 ≐ zero) :: neg (var 1 ≐ zero) :: Δ) ⊢[PRAAx] cell B zero (var 0) ≐ scalarOne :=
        firstColElimMat_diag m₂ w₂ zero (var 0) hM.wk.wk hj.wk.wk h0z.eqSymm
      have hmul : ((var 0 ≐ zero) :: neg (var 1 ≐ zero) :: Δ) ⊢[PRAAx]
          rationalEq (multiply (entry v₂ (var 1)) (cell B zero (var 0))) (entry v₂ (var 1)) :=
        rationalEq_trans (rationalEq_of_eq (multiply_congr (.eqRefl _) hB0))
          (rationalEq_multiply_one_right _)
      have hsum : ((var 0 ≐ zero) :: neg (var 1 ≐ zero) :: Δ) ⊢[PRAAx]
          rationalEq (add (cell B (var 1) (var 0)) (multiply (entry v₂ (var 1)) (cell B zero (var 0))))
            (add (entry w₂ (var 1)) (entry v₂ (var 1))) :=
        rationalEq_of_eq (add_rationalEq_congr (rationalEq_of_eq hB1) hmul)
      have hru : ((var 0 ≐ zero) :: neg (var 1 ≐ zero) :: Δ) ⊢[PRAAx]
          rationalEq (add (entry w₂ (var 1)) (entry v₂ (var 1))) scalarZero := by
        have r0 : Δ ⊢[PRAAx] lt (var 1) m₂ ⟶ lt zero (var 1) ⟶
            rationalEq (add (entry w₂ (var 1)) (entry v₂ (var 1))) scalarZero := by
          simpa only [Fm.subst_imp, subst_lt, ConciseIPRA.PTm.subst_zero, subst_rationalEq,
            RationalArithmetic.subst_add, subst_entry, RationalGaussianEmbedding.subst_scalarZero,
            Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hc₂.allE (var 1)
        exact (r0.wk.wk.impE hi.wk.wk).impE hipos.wk
      have hId : ((var 0 ≐ zero) :: neg (var 1 ≐ zero) :: Δ) ⊢[PRAAx]
          cell (identityMat m₂) (var 1) (var 0) ≐ scalarZero :=
        identityMat_off m₂ (var 1) (var 0) hi.wk.wk hj.wk.wk
          (.impI (.impE h1nz.wk (Prf.hyp0.eqTrans h0z.wk)))
      exact rationalEq_trans hpos.wk (rationalEq_trans hsum (rationalEq_trans hru (rationalEq_of_eq hId.eqSymm)))
    · have hB0 : (neg (var 0 ≐ zero) :: neg (var 1 ≐ zero) :: Δ) ⊢[PRAAx] cell B zero (var 0) ≐ scalarZero :=
        firstColElimMat_off_zero m₂ w₂ zero (var 0) hM.wk.wk hj.wk.wk
          (.impI (.impE Prf.hyp0.wk Prf.hyp0.eqSymm)) (.orI₁ (.eqRefl zero))
      have hmulZ : (neg (var 0 ≐ zero) :: neg (var 1 ≐ zero) :: Δ) ⊢[PRAAx]
          multiply (entry v₂ (var 1)) (cell B zero (var 0)) ≐ scalarZero :=
        (multiply_congr (.eqRefl _) hB0).eqTrans (multiply_zero_right _)
      have hBid : (neg (var 0 ≐ zero) :: neg (var 1 ≐ zero) :: Δ) ⊢[PRAAx]
          cell B (var 1) (var 0) ≐ cell (identityMat m₂) (var 1) (var 0) := by
        refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
        · exact (firstColElimMat_diag m₂ w₂ (var 1) (var 0) hi.wk.wk.wk hj.wk.wk.wk Prf.hyp0).eqTrans
            (identityMat_diag m₂ (var 1) (var 0) hi.wk.wk.wk hj.wk.wk.wk Prf.hyp0).eqSymm
        · exact (firstColElimMat_off_zero m₂ w₂ (var 1) (var 0) hi.wk.wk.wk hj.wk.wk.wk Prf.hyp0
            (.orI₂ Prf.hyp1)).eqTrans
            (identityMat_off m₂ (var 1) (var 0) hi.wk.wk.wk hj.wk.wk.wk Prf.hyp0).eqSymm
      have hsum : (neg (var 0 ≐ zero) :: neg (var 1 ≐ zero) :: Δ) ⊢[PRAAx]
          rationalEq (add (cell B (var 1) (var 0)) (multiply (entry v₂ (var 1)) (cell B zero (var 0))))
            (cell B (var 1) (var 0)) :=
        rationalEq_trans (rationalEq_of_eq (add_congr (.eqRefl _) hmulZ)) (rationalEq_add_zero_right _)
      exact rationalEq_trans hpos.wk (rationalEq_trans hsum (rationalEq_of_eq hBid))

private theorem firstRowElim_prod_cancel (m v w : PTm n)
    (hc : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt zero (var 0) ⟶
      rationalEq (add (entry (Syn.shift v) (var 0)) (entry (Syn.shift w) (var 0))) scalarZero)) :
    Γ ⊢[PRAAx] matEq (matMul (firstRowElimMat m v) (firstRowElimMat m w) m m m)
      (identityMat m) m m := by
  refine matEq_intro _ _ _ _ ?_
  simp only [Syn.shift, subst_matMul, subst_firstRowElimMat, subst_identityMat]
  let m₂ := Syn.shift (Syn.shift m)
  let v₂ := Syn.shift (Syn.shift v)
  let w₂ := Syn.shift (Syn.shift w)
  let Δ := lt (var 0) m₂ :: lt (var 1) m₂ :: Γ.map (Fm.shift ∘ Fm.shift)
  have hc₂ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₂) ⟶ lt zero (var 0) ⟶
      rationalEq (add (entry (Syn.shift v₂) (var 0)) (entry (Syn.shift w₂) (var 0))) scalarZero) := by
    simpa only [Δ, m₂, v₂, w₂, Fm.shift, Function.comp_apply, List.map_map, Fm.subst_all,
      Fm.subst_imp, subst_lt, ConciseIPRA.PTm.subst_zero, subst_rationalEq,
      RationalArithmetic.subst_add, subst_entry, RationalGaussianEmbedding.subst_scalarZero,
      Syn.subst_var, Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hc.shift.shift.wk.wk
  let A := firstRowElimMat m₂ v₂
  have hi : Δ ⊢[PRAAx] lt (var 1) m₂ := Prf.hyp1
  have hj : Δ ⊢[PRAAx] lt (var 0) m₂ := Prf.hyp0
  have hM : Δ ⊢[PRAAx] lt zero m₂ := le_trans (Order.lt_succ_of_le (zero_le (var 0))) hj
  refine .orE (eq_or_ne (var 0) zero) ?_ ?_
  · have hright : ((var 0 ≐ zero) :: Δ) ⊢[PRAAx]
        rationalEq (cell (matMul A (firstRowElimMat m₂ w₂) m₂ m₂ m₂) (var 1) zero) (cell A (var 1) zero) :=
      matMul_firstRowElim_right_zero A m₂ m₂ w₂ (var 1) hi.wk hM.wk
    have hmul : ((var 0 ≐ zero) :: Δ) ⊢[PRAAx]
        rationalEq (cell (matMul A (firstRowElimMat m₂ w₂) m₂ m₂ m₂) (var 1) (var 0)) (cell A (var 1) zero) :=
      rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl _) (.eqRefl _) Prf.hyp0)) hright
    have hA0 : ((var 0 ≐ zero) :: Δ) ⊢[PRAAx]
        cell A (var 1) zero ≐ cell (identityMat m₂) (var 1) (var 0) := by
      refine .orE (eq_or_ne (var 1) zero) ?_ ?_
      · exact (firstRowElimMat_diag m₂ v₂ (var 1) zero hi.wk.wk hM.wk.wk Prf.hyp0).eqTrans
          (identityMat_diag m₂ (var 1) (var 0) hi.wk.wk hj.wk.wk (Prf.hyp0.eqTrans Prf.hyp1.eqSymm)).eqSymm
      · have hne0 : (neg (var 1 ≐ zero) :: (var 0 ≐ zero) :: Δ) ⊢[PRAAx] neg (var 1 ≐ var 0) :=
          .impI (.impE Prf.hyp0.wk (Prf.hyp0.eqTrans Prf.hyp1.wk))
        exact (firstRowElimMat_off_zero m₂ v₂ (var 1) zero hi.wk.wk hM.wk.wk Prf.hyp0 (.orI₂ (.eqRefl zero))).eqTrans
          (identityMat_off m₂ (var 1) (var 0) hi.wk.wk hj.wk.wk hne0).eqSymm
    exact rationalEq_trans hmul (rationalEq_of_eq hA0)
  · have hjpos : (neg (var 0 ≐ zero) :: Δ) ⊢[PRAAx] lt zero (var 0) :=
      Order.lt_of_le_of_ne (zero_le (var 0)) (.impI (.impE Prf.hyp0.wk Prf.hyp0.eqSymm))
    have hpos := matMul_firstRowElim_right_pos A m₂ m₂ w₂ (var 1) (var 0) hi.wk hM.wk hj.wk hjpos
    refine .orE (eq_or_ne (var 1) zero) ?_ ?_
    · have h1z : ((var 1 ≐ zero) :: neg (var 0 ≐ zero) :: Δ) ⊢[PRAAx] var 1 ≐ zero := Prf.hyp0
      have h0nz : ((var 1 ≐ zero) :: neg (var 0 ≐ zero) :: Δ) ⊢[PRAAx] neg (var 0 ≐ zero) := Prf.hyp1
      have hA1 : ((var 1 ≐ zero) :: neg (var 0 ≐ zero) :: Δ) ⊢[PRAAx] cell A (var 1) (var 0) ≐ entry v₂ (var 0) :=
        firstRowElimMat_zero_succ m₂ v₂ (var 1) (var 0) hi.wk.wk hj.wk.wk h1z hjpos.wk
      have hA0 : ((var 1 ≐ zero) :: neg (var 0 ≐ zero) :: Δ) ⊢[PRAAx] cell A (var 1) zero ≐ scalarOne :=
        firstRowElimMat_diag m₂ v₂ (var 1) zero hi.wk.wk hM.wk.wk h1z
      have hmul : ((var 1 ≐ zero) :: neg (var 0 ≐ zero) :: Δ) ⊢[PRAAx]
          rationalEq (multiply (cell A (var 1) zero) (entry w₂ (var 0))) (entry w₂ (var 0)) :=
        rationalEq_trans (rationalEq_of_eq (multiply_congr hA0 (.eqRefl _)))
          (rationalEq_multiply_one_left _)
      have hsum : ((var 1 ≐ zero) :: neg (var 0 ≐ zero) :: Δ) ⊢[PRAAx]
          rationalEq (add (cell A (var 1) (var 0)) (multiply (cell A (var 1) zero) (entry w₂ (var 0))))
            (add (entry v₂ (var 0)) (entry w₂ (var 0))) :=
        rationalEq_of_eq (add_rationalEq_congr (rationalEq_of_eq hA1) hmul)
      have hru : ((var 1 ≐ zero) :: neg (var 0 ≐ zero) :: Δ) ⊢[PRAAx]
          rationalEq (add (entry v₂ (var 0)) (entry w₂ (var 0))) scalarZero := by
        have r0 : Δ ⊢[PRAAx] lt (var 0) m₂ ⟶ lt zero (var 0) ⟶
            rationalEq (add (entry v₂ (var 0)) (entry w₂ (var 0))) scalarZero := by
          simpa only [Fm.subst_imp, subst_lt, ConciseIPRA.PTm.subst_zero, subst_rationalEq,
            RationalArithmetic.subst_add, subst_entry, RationalGaussianEmbedding.subst_scalarZero,
            Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hc₂.allE (var 0)
        exact (r0.wk.wk.impE hj.wk.wk).impE hjpos.wk
      have hId : ((var 1 ≐ zero) :: neg (var 0 ≐ zero) :: Δ) ⊢[PRAAx]
          cell (identityMat m₂) (var 1) (var 0) ≐ scalarZero :=
        identityMat_off m₂ (var 1) (var 0) hi.wk.wk hj.wk.wk
          (.impI (.impE h0nz.wk (Prf.hyp0.eqSymm.eqTrans h1z.wk)))
      exact rationalEq_trans hpos.wk (rationalEq_trans hsum (rationalEq_trans hru (rationalEq_of_eq hId.eqSymm)))
    · have hA0 : (neg (var 1 ≐ zero) :: neg (var 0 ≐ zero) :: Δ) ⊢[PRAAx] cell A (var 1) zero ≐ scalarZero :=
        firstRowElimMat_off_zero m₂ v₂ (var 1) zero hi.wk.wk hM.wk.wk Prf.hyp0 (.orI₁ Prf.hyp0)
      have hmulZ : (neg (var 1 ≐ zero) :: neg (var 0 ≐ zero) :: Δ) ⊢[PRAAx]
          multiply (cell A (var 1) zero) (entry w₂ (var 0)) ≐ scalarZero :=
        (multiply_congr hA0 (.eqRefl _)).eqTrans (multiply_zero_left _)
      have hAid : (neg (var 1 ≐ zero) :: neg (var 0 ≐ zero) :: Δ) ⊢[PRAAx]
          cell A (var 1) (var 0) ≐ cell (identityMat m₂) (var 1) (var 0) := by
        refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
        · exact (firstRowElimMat_diag m₂ v₂ (var 1) (var 0) hi.wk.wk.wk hj.wk.wk.wk Prf.hyp0).eqTrans
            (identityMat_diag m₂ (var 1) (var 0) hi.wk.wk.wk hj.wk.wk.wk Prf.hyp0).eqSymm
        · exact (firstRowElimMat_off_zero m₂ v₂ (var 1) (var 0) hi.wk.wk.wk hj.wk.wk.wk Prf.hyp0
            (.orI₁ Prf.hyp1)).eqTrans
            (identityMat_off m₂ (var 1) (var 0) hi.wk.wk.wk hj.wk.wk.wk Prf.hyp0).eqSymm
      have hsum : (neg (var 1 ≐ zero) :: neg (var 0 ≐ zero) :: Δ) ⊢[PRAAx]
          rationalEq (add (cell A (var 1) (var 0)) (multiply (cell A (var 1) zero) (entry w₂ (var 0))))
            (cell A (var 1) (var 0)) :=
        rationalEq_trans (rationalEq_of_eq (add_congr (.eqRefl _) hmulZ)) (rationalEq_add_zero_right _)
      exact rationalEq_trans hpos.wk (rationalEq_trans hsum (rationalEq_of_eq hAid))

theorem unimodular_firstColElim (p m v : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hv : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt zero (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift v) (var 0)))) :
    Γ ⊢[PRAAx] unimodular p (firstColElimMat m v) (firstColElimMat m (negVec m v)) m := by
  have hnw : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt zero (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift (negVec m v)) (var 0))) := by
    ipra_enter [hi]
    refine .impI ?_
    let p₁ := Syn.shift p
    let m₁ := Syn.shift m
    let v₁ := Syn.shift v
    let Δ := lt zero (var 0) :: lt (var 0) m₁ :: Γ.map Fm.shift
    have hp₁ : Δ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p₁ := by
      simpa only [Δ, p₁, Fm.shift, AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.wk.wk
    have hv₁ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₁) ⟶ lt zero (var 0) ⟶
        integral (Syn.shift p₁) (entry (Syn.shift v₁) (var 0))) := by
      simpa only [Δ, p₁, m₁, v₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
        ConciseIPRA.PTm.subst_zero, subst_integral, subst_entry, Syn.subst_var,
        Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hv.shift.wk.wk
    have r0 : Δ ⊢[PRAAx] lt (var 0) m₁ ⟶ lt zero (var 0) ⟶ integral p₁ (entry v₁ (var 0)) := by
      simpa only [Fm.subst_imp, subst_lt, ConciseIPRA.PTm.subst_zero, subst_integral, subst_entry,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hv₁.allE (var 0)
    have hint := RationalDeterminantPrimeIntegral.integral_negative p₁ (entry v₁ (var 0)) hp₁
      ((r0.impE Prf.hyp1).impE Prf.hyp0)
    simpa only [Δ, p₁, m₁, v₁, Syn.shift, subst_negVec] using
      integral_congr (.eqRefl p₁) (negVec_at m₁ v₁ (var 0) Prf.hyp1).eqSymm hint
  have hc1 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt zero (var 0) ⟶
      rationalEq (add (entry (Syn.shift (negVec m v)) (var 0)) (entry (Syn.shift v) (var 0)))
        scalarZero) := by
    ipra_enter [hi]
    refine .impI ?_
    simpa only [Syn.shift, subst_negVec] using
      rationalEq_trans (rationalEq_of_eq (add_congr
        (negVec_at (Syn.shift m) (Syn.shift v) (var 0) Prf.hyp1) (.eqRefl _)))
        (rationalEq_neg_add_self _)
  have hc2 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt zero (var 0) ⟶
      rationalEq (add (entry (Syn.shift v) (var 0)) (entry (Syn.shift (negVec m v)) (var 0)))
        scalarZero) := by
    ipra_enter [hi]
    refine .impI ?_
    simpa only [Syn.shift, subst_negVec] using
      rationalEq_trans (rationalEq_of_eq (add_congr (.eqRefl _)
        (negVec_at (Syn.shift m) (Syn.shift v) (var 0) Prf.hyp1)))
        (rationalEq_of_eq (subtract_self _))
  exact .andI (integralRect_firstColElimMat p m v hp hv)
    (.andI (integralRect_firstColElimMat p m (negVec m v) hp hnw)
      (.andI (firstColElim_prod_cancel m v (negVec m v) hc1)
        (firstColElim_prod_cancel m (negVec m v) v hc2)))

theorem unimodular_firstRowElim (p m v : PTm n)
    (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p)
    (hv : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt zero (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift v) (var 0)))) :
    Γ ⊢[PRAAx] unimodular p (firstRowElimMat m v) (firstRowElimMat m (negVec m v)) m := by
  have hnw : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt zero (var 0) ⟶
      integral (Syn.shift p) (entry (Syn.shift (negVec m v)) (var 0))) := by
    ipra_enter [hi]
    refine .impI ?_
    let p₁ := Syn.shift p
    let m₁ := Syn.shift m
    let v₁ := Syn.shift v
    let Δ := lt zero (var 0) :: lt (var 0) m₁ :: Γ.map Fm.shift
    have hp₁ : Δ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p₁ := by
      simpa only [Δ, p₁, Fm.shift, AnalyticNumberTheory.Fermat.subst_prime, Syn.shift] using hp.shift.wk.wk
    have hv₁ : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m₁) ⟶ lt zero (var 0) ⟶
        integral (Syn.shift p₁) (entry (Syn.shift v₁) (var 0))) := by
      simpa only [Δ, p₁, m₁, v₁, Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt,
        ConciseIPRA.PTm.subst_zero, subst_integral, subst_entry, Syn.subst_var,
        Syn.up_zero, subst_up_shift, subst_succ_eq_shift] using hv.shift.wk.wk
    have r0 : Δ ⊢[PRAAx] lt (var 0) m₁ ⟶ lt zero (var 0) ⟶ integral p₁ (entry v₁ (var 0)) := by
      simpa only [Fm.subst_imp, subst_lt, ConciseIPRA.PTm.subst_zero, subst_integral, subst_entry,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hv₁.allE (var 0)
    have hint := RationalDeterminantPrimeIntegral.integral_negative p₁ (entry v₁ (var 0)) hp₁
      ((r0.impE Prf.hyp1).impE Prf.hyp0)
    simpa only [Δ, p₁, m₁, v₁, Syn.shift, subst_negVec] using
      integral_congr (.eqRefl p₁) (negVec_at m₁ v₁ (var 0) Prf.hyp1).eqSymm hint
  have hc1 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt zero (var 0) ⟶
      rationalEq (add (entry (Syn.shift v) (var 0)) (entry (Syn.shift (negVec m v)) (var 0)))
        scalarZero) := by
    ipra_enter [hi]
    refine .impI ?_
    simpa only [Syn.shift, subst_negVec] using
      rationalEq_trans (rationalEq_of_eq (add_congr (.eqRefl _)
        (negVec_at (Syn.shift m) (Syn.shift v) (var 0) Prf.hyp1)))
        (rationalEq_of_eq (subtract_self _))
  have hc2 : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶ lt zero (var 0) ⟶
      rationalEq (add (entry (Syn.shift (negVec m v)) (var 0)) (entry (Syn.shift v) (var 0)))
        scalarZero) := by
    ipra_enter [hi]
    refine .impI ?_
    simpa only [Syn.shift, subst_negVec] using
      rationalEq_trans (rationalEq_of_eq (add_congr
        (negVec_at (Syn.shift m) (Syn.shift v) (var 0) Prf.hyp1) (.eqRefl _)))
        (rationalEq_neg_add_self _)
  exact .andI (integralRect_firstRowElimMat p m v hp hv)
    (.andI (integralRect_firstRowElimMat p m (negVec m v) hp hnw)
      (.andI (firstRowElim_prod_cancel m v (negVec m v) hc1)
        (firstRowElim_prod_cancel m (negVec m v) v hc2)))

#print axioms swapMat_at
#print axioms matMul_swap_left
#print axioms matMul_swap_right
#print axioms unimodular_swap
#print axioms matMul_rowElim_left_hit
#print axioms matMul_rowElim_left_miss
#print axioms matMul_colElim_right_hit
#print axioms matMul_colElim_right_miss
#print axioms unimodular_rowElim
#print axioms unimodular_colElim
#print axioms matMul_firstColElim_left_zero
#print axioms matMul_firstColElim_left_pos
#print axioms matMul_firstRowElim_right_zero
#print axioms matMul_firstRowElim_right_pos
#print axioms unimodular_firstColElim
#print axioms unimodular_firstRowElim

end LeanProofs.IPRA.Analysis.RationalElementaryMatrices
