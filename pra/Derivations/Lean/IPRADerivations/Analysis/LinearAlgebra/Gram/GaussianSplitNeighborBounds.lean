import IPRADerivations.Core.Chain
import IPRADerivations.Core.Conjunction
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianShellBounds

/-! # Transport of Gram bounds through split diagonal matrices -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedShellBounds

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalConjugation (point point_canonical point_one subst_point)
open GaussianRationalHorner (qzero qmul canonical_congr subst_qzero subst_qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr qmul_zero_right subst_qone)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open SpreadCodedLatticeGeometry
  (diagSplit diagSplit_at subst_diagSplit splitDiagEntry_eq splitDiagEntry_ne splitDiagVal_lt
   splitDiagVal_mid splitDiagVal_tail diagSplit_canonical adjoint_diagSplit rightMap_diagSplit_left_at)
open SpreadCodedMatrixAlgebra
  (matScale matId matScale_congr canonicalCells rightMap_canonical rightMap_scale_right matId_at
   subst_matId)
open SpreadMatrixTrace (same chain flip pre post assoc reverse_product)
open SpreadNeighborPullAdjoint (self_adjoint_pull)
open SpreadNeighborTraceForm (pull)
open SpreadOrthogonalProjector (adjoint gram subst_adjoint subst_gram)
open SpreadMatrixTrace (subst_same)
open SpreadCodedMatrixAlgebra (same_refl)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem diagSplit_congr_entries {a a' b b' d d' k N : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a')
    (hb : Γ ⊢[PRAAx] b ≐ b')
    (hd : Γ ⊢[PRAAx] d ≐ d') :
    Γ ⊢[PRAAx] same (diagSplit a b d k N) (diagSplit a' b' d' k N) N N := by
  ipra_rw [ha, hb, hd] using [subst_same, subst_diagSplit]
  exact same_refl _ N N

theorem diagSplit_self_adjoint {a b d : PTm n}
    (ha : Γ ⊢[PRAAx] point a ≐ a)
    (hb : Γ ⊢[PRAAx] point b ≐ b)
    (hd : Γ ⊢[PRAAx] point d ≐ d)
    (k N : PTm n) :
    Γ ⊢[PRAAx] same (adjoint (diagSplit a b d k N) N N) (diagSplit a b d k N) N N :=
  chain (adjoint_diagSplit a b d k N) (diagSplit_congr_entries ha hb hd)

theorem diagSplit_mul_inv {a b : PTm n}
    (hab : Γ ⊢[PRAAx] qmul a b ≐ qone)
    (k N : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (diagSplit a b qone k N) (diagSplit b a qone k N) N N N) (matId N) N N := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi, hj] with [hab] using [subst_rightMap, subst_diagSplit, subst_matId, subst_qone, subst_cell]
  let shift (x : PTm n) := Syn.shift (Syn.shift x)
  let B := diagSplit (shift b) (shift a) qone (shift k) (shift N)
  have hCell := rightMap_diagSplit_left_at (shift a) (shift b) qone (shift k) B (shift N) (var 1) (var 0) hi hj
  have hId := matId_at (shift N) (var 1) (var 0) hi hj
  have hB := diagSplit_at (shift b) (shift a) qone (shift k) (shift N) (var 1) (var 0) hi hj
  refine .orE (eq_or_ne (var 1) (var 0)) ?_ ?_
  · have hR := hB.wk.eqTrans (splitDiagEntry_eq _ _ _ _ (var 1) (var 0) Prf.hyp0)
    refine ipra_chain [hCell.wk, qmul_congr (.eqRefl _) hR, ?_,
      (hId.wk.eqTrans (delta_equal (var 1) (var 0) Prf.hyp0)).eqSymm]
    refine .orE (lt_or_le (var 1) (shift k)) ?_ ?_
    · exact (qmul_congr (splitDiagVal_lt _ _ _ _ _ Prf.hyp0) (splitDiagVal_lt _ _ _ _ _ Prf.hyp0)).eqTrans
        hab.wk.wk
    · refine .orE (lt_or_le (var 1) (shift k + shift k)) ?_ ?_
      · exact (qmul_congr (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0)
          (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0)).eqTrans
          ((qmul_commutative _ _).eqTrans hab.wk.wk.wk)
      · exact (qmul_congr (splitDiagVal_tail _ _ _ _ _ Prf.hyp0)
          (splitDiagVal_tail _ _ _ _ _ Prf.hyp0)).eqTrans
          (qmul_one_right qone qone_canonical)
  · have hNe := hB.wk.eqTrans (splitDiagEntry_ne _ _ _ _ (var 1) (var 0) Prf.hyp0)
    exact ipra_chain [hCell.wk, qmul_congr (.eqRefl _) hNe, qmul_zero_right _,
      (hId.wk.eqTrans (delta_unequal _ _ Prf.hyp0)).eqSymm]

theorem split_neighbor_gram_inv {G A F d a b k bRows N : PTm n}
    (ha : Γ ⊢[PRAAx] point a ≐ a)
    (hb : Γ ⊢[PRAAx] point b ≐ b)
    (hab : Γ ⊢[PRAAx] qmul a b ≐ qone)
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    let S := diagSplit a b qone k N
    let Sinv := diagSplit b a qone k N
    let G' := pull G S N
    let A' := pull A Sinv N
    let F' := rightMap F Sinv bRows N N
    Γ ⊢[PRAAx]
      same (adjoint G' N N) G' N N ⋏
      same A' (gram F' bRows N) N N ⋏
      same (rightMap A' G' N N N) (matScale (naturalPoint d) (matId N) N N) N N := by
  intro S Sinv G' A' F'
  have hScan : Γ ⊢[PRAAx] canonicalCells S N N :=
    diagSplit_canonical (canonical_congr ha.eqSymm (point_canonical a))
      (canonical_congr hb.eqSymm (point_canonical b)) qone_canonical k N
  have hSsa := diagSplit_self_adjoint ha hb point_one k N
  have hSinvSa := diagSplit_self_adjoint hb ha point_one k N
  have hSinvS := diagSplit_mul_inv ((qmul_commutative b a).eqTrans hab) k N
  have hG'sa : Γ ⊢[PRAAx] same (adjoint G' N N) G' N N := self_adjoint_pull S hGsa
  have hA'gram : Γ ⊢[PRAAx] same A' (gram F' bRows N) N N := by
    exact flip (ipra_chain chain [post F' N (reverse_product F Sinv bRows N N),
      assoc (adjoint Sinv N N) (adjoint F bRows N) F' N N bRows N,
      pre (adjoint Sinv N N) N (flip (assoc (adjoint F bRows N) F Sinv N bRows N N)),
      pre (adjoint Sinv N N) N (post Sinv N (flip hAgram))])
  have hA'G' : Γ ⊢[PRAAx] same (rightMap A' G' N N N) (matScale (naturalPoint d) (matId N) N N) N N := by
    have pA : Γ ⊢[PRAAx] same A' (rightMap Sinv (rightMap A Sinv N N N) N N N) N N :=
      post (rightMap A Sinv N N N) N hSinvSa
    have pG : Γ ⊢[PRAAx] same G' (rightMap S (rightMap G S N N N) N N N) N N :=
      post (rightMap G S N N N) N hSsa
    let GS := rightMap G S N N N
    let AS := rightMap A Sinv N N N
    have commute : Γ ⊢[PRAAx] same (rightMap AS (rightMap S GS N N N) N N N)
        (matScale (naturalPoint d) S N N) N N :=
      ipra_chain chain [assoc A Sinv (rightMap S GS N N N) N N N N,
        pre A N (GaussianMatrixTransport.cancel_front hSinvS (rightMap_canonical G S N N N)),
        GaussianMatrixTransport.cancel_scaled_front hAG hScan]
    exact ipra_chain chain [post G' N pA, pre (rightMap Sinv AS N N N) N pG,
      assoc Sinv AS (rightMap S GS N N N) N N N N, pre Sinv N commute,
      rightMap_scale_right (naturalPoint d) Sinv S N N N, matScale_congr (.eqRefl _) hSinvS]
  exact ipra_and [hG'sa, hA'gram, hA'G']

theorem split_neighbor_definite {G A F X d a b k bRows N M i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (ha : Γ ⊢[PRAAx] point a ≐ a)
    (hb : Γ ⊢[PRAAx] point b ≐ b)
    (hab : Γ ⊢[PRAAx] qmul a b ≐ qone)
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N M)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j M)
    (hZero : Γ ⊢[PRAAx]
      cell (rightMap (adjoint X N M) (rightMap (pull G (diagSplit a b qone k N) N) X N N M) M N M) j j ≐
        qzero) :
    Γ ⊢[PRAAx] cell X i j ≐ qzero := by
  have hInv := split_neighbor_gram_inv (d := d) (k := k) ha hb hab hGsa hAgram hAG
  exact coded_gram_inv_definite hd hXcan hInv.andE₁ hInv.andE₂.andE₁ hInv.andE₂.andE₂ hi hj hZero

theorem split_neighbor_isometry_bound {G A F X G0 d a b k bRows N i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (ha : Γ ⊢[PRAAx] point a ≐ a)
    (hb : Γ ⊢[PRAAx] point b ≐ b)
    (hab : Γ ⊢[PRAAx] qmul a b ≐ qone)
    (hGsa : Γ ⊢[PRAAx] same (adjoint G N N) G N N)
    (hAgram : Γ ⊢[PRAAx] same A (gram F bRows N) N N)
    (hAG : Γ ⊢[PRAAx] same (rightMap A G N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N N)
    (hIso : Γ ⊢[PRAAx] same (pull (pull G (diagSplit a b qone k N) N) X N) G0 N N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    let Sinv := diagSplit b a qone k N
    let A' := pull A Sinv N
    Γ ⊢[PRAAx]
      positive (qsub (qmul (cell A' i i) (cell G0 j j))
        (qmul (naturalPoint d) (qmul (point (cell X i j)) (cell X i j)))) := by
  have hInv := split_neighbor_gram_inv (d := d) (k := k) ha hb hab hGsa hAgram hAG
  exact coded_isometry_entry_bound_of_gram_inv hd hXcan hInv.andE₁ hInv.andE₂.andE₁ hInv.andE₂.andE₂
    hIso hi hj

#print axioms diagSplit_mul_inv
#print axioms split_neighbor_gram_inv

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedShellBounds
