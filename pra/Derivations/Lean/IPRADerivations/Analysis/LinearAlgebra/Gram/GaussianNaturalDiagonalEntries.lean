import IPRADerivations.Core.Chain
import IPRADerivations.Core.Conjunction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianKroneckerOperations
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianSmallTables
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianLatticeGeometry
import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianIntegerCellBounds
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveDifferences
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianProductCancellation

/-! # Bounds for natural diagonal entries of Gaussian forms

A diagonal element under a split change of basis is multiplied by a square,
a reciprocal square or one. Both directions admit the same upper bound. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedTowerBoxes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open ComplexLogarithmRemainder (oneCode)
open GaussianIntegerCell (natVal intCell_eq_naturalPoint_of_positive isIntCell_natural int_box_of_positive_sub)
open GaussianPolynomialDeterminantTerms (cell one_mul_canonical)
open GaussianPositiveDifferences (natural_order positive_trans)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add positive_multiply positive_one)
open GaussianPositiveCancellation (positive_cancel_natural)
open GaussianProductCancellation (clear_unit_fraction)
open GaussianRationalConjugation (point point_one)
open GaussianRationalDistributivity (qmul_sub)
open GaussianRationalHorner (qmul qmul_canonical canonical canonical_congr ofGaussian ofGaussian_canonical)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalMetric (qsub qsub_canonical)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul)
open GaussianRationalSyntheticDivision (qone qmul_congr qsub_congr)
open GaussianRealPoints (qmul_naturalPoint_ofGaussian_oneCode point_naturalPoint point_ofGaussian_oneCode)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianSmallTables (natural_congr)
open RationalSupMetric (numeratorOf)
open SpreadCodedKroneckerDeterminant (kron)
open SpreadCodedLatticeGeometry
  (diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid splitDiagVal_tail pull_diagSplit_at)
open SpreadNeighborTraceForm (pull)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem positive_naturalPoint (a : PTm n) : Γ ⊢[PRAAx] positive (naturalPoint a) :=
  GaussianPositiveRealArithmetic.positive_natural a

theorem positive_ofGaussian_oneCode {p : PTm n} (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] positive (ofGaussian oneCode p) :=
  GaussianRealPoints.fraction_positive p hp

theorem naturalPoint_inj {a b : PTm n}
    (h : Γ ⊢[PRAAx] naturalPoint a ≐ naturalPoint b) :
    Γ ⊢[PRAAx] a ≐ b :=
  GaussianRationalNaturalScale.natural_point_injective h

theorem natVal_naturalPoint (a : PTm n) : Γ ⊢[PRAAx] natVal (naturalPoint a) ≐ a :=
  naturalPoint_inj
    (intCell_eq_naturalPoint_of_positive (isIntCell_natural a)
      (positive_naturalPoint a)).eqSymm

theorem positive_qsub_naturalPoint_of_le {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint b) (naturalPoint a)) :=
  natural_order a b h

theorem one_le_pw {a : PTm n} (ha : Γ ⊢[PRAAx] le one a) (e : PTm n) :
    Γ ⊢[PRAAx] le one (pw a e) :=
  pw_one_le ha e

theorem kron_quo_lt {i m1 m2 : PTm n}
    (hm2 : Γ ⊢[PRAAx] le one m2) (hi : Γ ⊢[PRAAx] lt i (m1 * m2)) :
    Γ ⊢[PRAAx] lt (quo i m2) m1 :=
  Division.quo_lt_of_lt_mul (Common.pos_of_one_le hm2) (lt_congr (.eqRefl i) (mul_comm m1 m2) hi)

theorem kron_rem_lt {i m2 : PTm n} (hm2 : Γ ⊢[PRAAx] le one m2) :
    Γ ⊢[PRAAx] lt (rem i m2) m2 :=
  (div_mod_at (x := i) (Common.pos_of_one_le hm2)).andE₂

theorem kron_diag_at (A B m1 m2 i : PTm n) (hi : Γ ⊢[PRAAx] lt i (m1 * m2)) :
    Γ ⊢[PRAAx] cell (kron A B m1 m1 m2 m2) i i ≐
      qmul (cell A (quo i m2) (quo i m2)) (cell B (rem i m2) (rem i m2)) :=
  GaussianKroneckerOperations.kron_at hi hi

theorem positive_qsub_naturalPoint_mul_invSq {p a : PTm n} (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx]
      positive (qsub (naturalPoint (p * p * a))
        (qmul (ofGaussian oneCode p) (qmul (naturalPoint a) (ofGaussian oneCode p)))) := by
  have hp2 : Γ ⊢[PRAAx] le one (p * p) := Common.one_le_mul _ _ hp hp
  let u := ofGaussian oneCode p
  let z := qmul (naturalPoint a) u
  have clear : Γ ⊢[PRAAx] qmul (naturalPoint (p * p)) (qmul u z) ≐ naturalPoint a :=
    ipra_chain [qmul_congr (natural_point_mul p p).eqSymm (.eqRefl _),
      qmul_associative (naturalPoint p) (naturalPoint p) (qmul u z),
      qmul_congr (.eqRefl _) (qmul_roundtrip _ _ z (qmul_naturalPoint_ofGaussian_oneCode hp)
        (qmul_canonical _ _)), clear_unit_fraction hp (ofGaussian_canonical _ _ (le_refl one))]
  have hScale := (qmul_sub (naturalPoint (p * p)) (naturalPoint (p * p * a)) (qmul u z)).eqTrans
    (qsub_congr (natural_point_mul _ _) clear)
  have hLe : Γ ⊢[PRAAx] le a (p * p * (p * p * a)) :=
    le_congr (one_mul a) (by ipra_ring) (mul_le_mul_right a (Common.one_le_mul _ _ hp2 hp2))
  exact positive_cancel_natural hp2 (qsub_canonical _ _)
    (positive_congr hScale.eqSymm (positive_qsub_naturalPoint_of_le hLe))

private theorem split_neighbor_diag_upper_core {G B a0 b0 p k N j : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j N)
    (hDiagEq : Γ ⊢[PRAAx] cell G j j ≐ naturalPoint (natVal (cell G j j)))
    (hDiagLe : Γ ⊢[PRAAx] le (natVal (cell G j j)) B)
    (ha0 : Γ ⊢[PRAAx] point a0 ≐ a0)
    (hb0 : Γ ⊢[PRAAx] point b0 ≐ b0)
    (hBranchA : Γ ⊢[PRAAx]
      (qmul a0 (qmul (naturalPoint (natVal (cell G j j))) a0) ≐
          naturalPoint (p * p * natVal (cell G j j))) ⋎
      (qmul a0 (qmul (naturalPoint (natVal (cell G j j))) a0) ≐
          qmul (ofGaussian oneCode p) (qmul (naturalPoint (natVal (cell G j j))) (ofGaussian oneCode p))))
    (hBranchB : Γ ⊢[PRAAx]
      (qmul b0 (qmul (naturalPoint (natVal (cell G j j))) b0) ≐
          naturalPoint (p * p * natVal (cell G j j))) ⋎
      (qmul b0 (qmul (naturalPoint (natVal (cell G j j))) b0) ≐
          qmul (ofGaussian oneCode p) (qmul (naturalPoint (natVal (cell G j j))) (ofGaussian oneCode p))))
    (hPosA : Γ ⊢[PRAAx] positive a0) (hPosB : Γ ⊢[PRAAx] positive b0) :
    let G' := pull G (diagSplit a0 b0 qone k N) N
    Γ ⊢[PRAAx]
      positive (qsub (naturalPoint (p * p * B)) (cell G' j j)) ⋏
      canonical (cell G' j j) ⋏
      positive (cell G' j j) := by
  intro G'
  let nVal := natVal (cell G j j)
  have hp2 : Γ ⊢[PRAAx] le one (p * p) := Common.one_le_mul _ _ hp hp
  have hLeB : Γ ⊢[PRAAx] le (p * p * nVal) (p * p * B) := mul_le_mul_left (p * p) hDiagLe
  have hBranchPos : ∀ {u : PTm n},
      (Γ ⊢[PRAAx]
        (u ≐ naturalPoint (p * p * nVal)) ⋎
        (u ≐ qmul (ofGaussian oneCode p) (qmul (naturalPoint nVal) (ofGaussian oneCode p)))) →
      (Γ ⊢[PRAAx] positive (qsub (naturalPoint (p * p * B)) u)) := by
    intro u hU
    refine .orE hU ?_ ?_
    · exact positive_congr (qsub_congr (.eqRefl _) Prf.hyp0.eqSymm)
        (positive_qsub_naturalPoint_of_le hLeB.wk)
    · exact positive_congr (qsub_congr (.eqRefl _) Prf.hyp0.eqSymm)
        (positive_trans (positive_qsub_naturalPoint_of_le hLeB.wk)
          (positive_qsub_naturalPoint_mul_invSq hp.wk))
  have hCell := (pull_diagSplit_at (k := k) ha0 hb0 point_one hj hj).eqTrans
    (qmul_congr (.eqRefl _) (qmul_congr hDiagEq (.eqRefl _)))
  have hCap : Γ ⊢[PRAAx] positive (qsub (naturalPoint (p * p * B)) (cell G' j j)) := by
    refine .orE (lt_or_le j k) ?_ ?_
    · have hEq : (lt j k :: Γ) ⊢[PRAAx] cell G' j j ≐ qmul a0 (qmul (naturalPoint nVal) a0) :=
        hCell.wk.eqTrans (qmul_congr (splitDiagVal_lt _ _ _ _ _ Prf.hyp0)
          (qmul_congr (.eqRefl _) (splitDiagVal_lt _ _ _ _ _ Prf.hyp0)))
      exact positive_congr (qsub_congr (.eqRefl _) hEq.eqSymm) (hBranchPos hBranchA).wk
    · refine .orE (lt_or_le j (k + k)) ?_ ?_
      · have hEq : (lt j (k + k) :: le k j :: Γ) ⊢[PRAAx]
            cell G' j j ≐ qmul b0 (qmul (naturalPoint nVal) b0) :=
          hCell.wk.wk.eqTrans (qmul_congr (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0)
            (qmul_congr (.eqRefl _) (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0)))
        exact positive_congr (qsub_congr (.eqRefl _) hEq.eqSymm) (hBranchPos hBranchB).wk.wk
      · have hEq : (le (k + k) j :: le k j :: Γ) ⊢[PRAAx] cell G' j j ≐ naturalPoint nVal :=
          hCell.wk.wk.eqTrans
            ((qmul_congr (splitDiagVal_tail _ _ _ _ _ Prf.hyp0)
              (qmul_congr (.eqRefl _) (splitDiagVal_tail _ _ _ _ _ Prf.hyp0))).eqTrans
              ((qmul_congr (.eqRefl _) (qmul_one_right _ (ofGaussian_canonical _ _ (le_refl one)))).eqTrans
                (one_mul_canonical _ (ofGaussian_canonical _ _ (le_refl one)))))
        have hLeTail : Γ ⊢[PRAAx] le nVal (p * p * B) :=
          le_trans hDiagLe (le_congr (one_mul B) (.eqRefl _) (mul_le_mul_right B hp2))
        exact positive_congr (qsub_congr (.eqRefl _) hEq.eqSymm)
          (positive_qsub_naturalPoint_of_le hLeTail.wk.wk)
  have hCan : Γ ⊢[PRAAx] canonical (cell G' j j) :=
    canonical_congr hCell (qmul_canonical _ _)
  have hD : Γ ⊢[PRAAx] positive (splitDiagVal a0 b0 qone k j) := by
    refine .orE (lt_or_le j k) ?_ ?_
    · exact positive_congr (splitDiagVal_lt _ _ _ _ _ Prf.hyp0).eqSymm hPosA.wk
    · refine .orE (lt_or_le j (k + k)) ?_ ?_
      · exact positive_congr (splitDiagVal_mid _ _ _ _ _ Prf.hyp1 Prf.hyp0).eqSymm hPosB.wk.wk
      · exact positive_congr (splitDiagVal_tail _ _ _ _ _ Prf.hyp0).eqSymm positive_one
  have hPos := positive_congr hCell.eqSymm
    (positive_multiply _ _ hD (positive_multiply _ _ (positive_naturalPoint _) hD))
  exact ipra_and [hCap, hCan, hPos]

private theorem split_mul_p_branch {p x : PTm n} :
    Γ ⊢[PRAAx] qmul (naturalPoint p) (qmul (naturalPoint x) (naturalPoint p)) ≐
      naturalPoint (p * p * x) :=
  ipra_chain [qmul_congr (.eqRefl _) (natural_point_mul x p),
    natural_point_mul p (x * p), natural_congr (by ipra_ring)]

theorem split_neighbor_diag_upper_S {G B p k N j : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j N)
    (hDiagEq : Γ ⊢[PRAAx] cell G j j ≐ naturalPoint (natVal (cell G j j)))
    (hDiagLe : Γ ⊢[PRAAx] le (natVal (cell G j j)) B) :
    let S := diagSplit (naturalPoint p) (ofGaussian oneCode p) qone k N
    let G' := pull G S N
    Γ ⊢[PRAAx]
      positive (qsub (naturalPoint (p * p * B)) (cell G' j j)) ⋏
      canonical (cell G' j j) ⋏
      positive (cell G' j j) :=
  split_neighbor_diag_upper_core hp hj hDiagEq hDiagLe
    (point_naturalPoint p) (point_ofGaussian_oneCode hp)
    (.orI₁ split_mul_p_branch) (.orI₂ (.eqRefl _))
    (positive_naturalPoint p) (positive_ofGaussian_oneCode hp)

theorem split_neighbor_diag_upper_Sinv {G B p k N j : PTm n}
    (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j N)
    (hDiagEq : Γ ⊢[PRAAx] cell G j j ≐ naturalPoint (natVal (cell G j j)))
    (hDiagLe : Γ ⊢[PRAAx] le (natVal (cell G j j)) B) :
    let Sinv := diagSplit (ofGaussian oneCode p) (naturalPoint p) qone k N
    let G' := pull G Sinv N
    Γ ⊢[PRAAx]
      positive (qsub (naturalPoint (p * p * B)) (cell G' j j)) ⋏
      canonical (cell G' j j) ⋏
      positive (cell G' j j) :=
  split_neighbor_diag_upper_core hp hj hDiagEq hDiagLe
    (point_ofGaussian_oneCode hp) (point_naturalPoint p)
    (.orI₂ (.eqRefl _)) (.orI₁ split_mul_p_branch)
    (positive_ofGaussian_oneCode hp) (positive_naturalPoint p)

theorem int_box_of_diag_caps {Ba Bg d a g x : PTm n}
    (hIntX : Γ ⊢[PRAAx] SpreadCodedKroneckerDeterminant.isIntCell x)
    (hPa : Γ ⊢[PRAAx] positive a)
    (hBa : Γ ⊢[PRAAx] positive (qsub (naturalPoint Ba) a))
    (hBg : Γ ⊢[PRAAx] positive (qsub (naturalPoint Bg) g))
    (hBound : Γ ⊢[PRAAx] positive (qsub (qmul a g) (qmul (naturalPoint d) (qmul (point x) x)))) :
    Γ ⊢[PRAAx] le (d * (zabs (numeratorOf (fstT x)) * zabs (numeratorOf (fstT x)))) (Ba * Bg) := by
  have products := positive_add _ _ (positive_multiply _ _ hBa (positive_naturalPoint Bg))
    (positive_multiply _ _ hPa hBg)
  have cap : Γ ⊢[PRAAx] positive (qsub (qmul (naturalPoint Ba) (naturalPoint Bg)) (qmul a g)) :=
    positive_congr (by ipra_gauss_eq) products
  exact int_box_of_positive_sub hIntX (positive_congr (qsub_congr (natural_point_mul Ba Bg) (.eqRefl _))
    (positive_trans cap hBound))

#print axioms natVal_naturalPoint
#print axioms positive_qsub_naturalPoint_mul_invSq
#print axioms split_neighbor_diag_upper_S
#print axioms split_neighbor_diag_upper_Sinv
#print axioms int_box_of_diag_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedTowerBoxes
