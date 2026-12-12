import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPaddingInverse

/-! A split mark lies on the added summand. Its first M coordinates
vanish, so every change of the leading basis fixes it. The proof
uses the canonical entries of an actual product to obtain literal
equality with the marked column. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPadding

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open GaussianRationalHorner (qzero subst_qzero qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open SpreadOrthogonalProjector (product_canonical)
open SpreadMatrixTrace (same subst_same assoc chain pre)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def supported (E M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ cell (Syn.shift E) (var 0) zero ≐ qzero)

ipra_subst supported [Syn.subst_shift,Syn.shift_subst,subst_cell,subst_qzero]

variable {X F V E M N i j k : PTm n}

theorem zero_at (h : Γ ⊢[PRAAx] supported E M) (hk : Γ ⊢[PRAAx] lt k M)
    (hj : Γ ⊢[PRAAx] lt j one) : Γ ⊢[PRAAx] cell E k j ≐ qzero := by
  have a := le_antisymm (Common.le_of_lt_succ hj) (zero_le j)
  ipra_rw [a] using [subst_cell]
  ipra_elim h at k with [hk] using [subst_cell,subst_qzero]

theorem action (X : PTm n) (h : Γ ⊢[PRAAx] supported E M)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j one) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] qmul (cell (pad X M N) i k) (cell E k j) ≐
      qmul (delta i k) (cell E k j) := by
  refine .orE (lt_or_le k M) ?_ (qmul_congr (outer_column X hi.wk hk.wk Prf.hyp0) (.eqRefl _))
  have z := zero_at (k := k) h.wk Prf.hyp0 hj.wk
  exact (qmul_congr (.eqRefl _) z).eqTrans ((qmul_zero_right _).eqTrans
    ((qmul_zero_right _).eqSymm.eqTrans (qmul_congr (.eqRefl _) z.eqSymm)))

private def column : PTm 2 := cell (fstT (var 1)) (var 0) (sndT (var 1))

private theorem column_at (E k j : PTm n) :
    Γ ⊢[PRAAx] inst2 column k (pairT E j) ≐ cell E k j := by
  ipra_eval [column,subst_cell]

theorem action_at (X : PTm n) (h : Γ ⊢[PRAAx] supported E M)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (rightMap (pad X M N) E N N one) i j ≐ recode (cell E i j) := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((GaussianRationalMatrixFiniteSums.sum_delta column N i (pairT E j) hi).eqTrans
      (recode_congr (column_at _ _ _))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _
    (GaussianRationalMatrixFiniteSums.deltaBody column) N _ (pairT i (pairT E j)) ?_
  ipra_enter [hk] with [h,hi,hj] using [subst_scalarData,subst_pad,subst_supported]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((action _ h hi hj hk).eqTrans
    ((qmul_congr (.eqRefl _) (column_at _ _ _).eqSymm).eqTrans
      (GaussianRationalMatrixFiniteSums.delta_body_at _ _ _ _).eqSymm))

theorem fixed (X : PTm n) (h : Γ ⊢[PRAAx] supported E M)
    (a : Γ ⊢[PRAAx] same (rightMap F V N N one) E N one) :
    Γ ⊢[PRAAx] same (rightMap (pad X M N) E N N one) E N one := by
  ipra_enter [hi,hj] with [h,a] using [subst_supported,subst_same,subst_pad,subst_rightMap,subst_cell]
  have e := SpreadMatrixTrace.read a hi hj
  exact (action_at _ h hi hj).eqTrans ((recode_congr e.eqSymm).eqTrans
    ((recode_eq _ (product_canonical _ _ _ _ _ _ _ hi hj)).eqTrans e))

theorem carry (X : PTm n) (h : Γ ⊢[PRAAx] supported E M)
    (a : Γ ⊢[PRAAx] same (rightMap F V N N one) E N one) :
    Γ ⊢[PRAAx] same (rightMap (rightMap (pad X M N) F N N N) V N N one) E N one :=
  chain (assoc _ _ _ _ _ _ _) (chain (pre _ _ a) (fixed X h a))

#print axioms carry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPadding
