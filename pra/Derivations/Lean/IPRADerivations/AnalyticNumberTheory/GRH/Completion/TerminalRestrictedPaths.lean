import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedEvaluator

/-! Expand one restricted chain at the actual generator label. The
same source multiplier occurs in every coordinate, so it can be
applied after filling. This retains the individual path energies. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedPaths

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalProductWitness (qnormSq_congr)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarColumnSelection (cell_congr)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq_congr)
open TerminalFillingGramTransport (right_map_compose)
open TerminalFillingValueRows (valueRows)
open TerminalGeneratorProjection (target)
open TerminalGeneratorTranslate (at_body)
open TerminalRestrictedEvaluator (chains chain_at)
open TerminalRowGramDiagonal (diagonalValue norm_body_at)
open TerminalThetaPolynomial (support response)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "w" => (one : PTm 2)

def valuesBody : PTm 3 :=
  let d := var 2
  let a := fstT d
  let b := sndT d
  target (cell (response (fstT a) (sndT a)) (var 1) (var 0)) (fstT b) (sndT b)

def values (U m i N X t : PTm n) :=
  table valuesBody N X (pairT (pairT U t) (pairT m i))

def weightsBody : PTm 3 :=
  let d := var 2
  target (cell (support (fstT d)) (var 0) zero) (fstT (sndT d)) (sndT (sndT d))

def weights (U m i X : PTm n) := table weightsBody X one (pairT U (pairT m i))

def paths (A U m i b N X t : PTm n) := valueRows A (values U m i N X t) b N X

ipra_subst values
ipra_subst weights
ipra_subst paths

theorem value_at (U m i N X t y x : PTm n) (hy : Γ ⊢[PRAAx] lt y N) (hx : Γ ⊢[PRAAx] lt x X) :
    Γ ⊢[PRAAx] cell (values U m i N X t) y x ≐ target (cell (response U t) x y) m i := by
  refine (table_lookup valuesBody N X (pairT (pairT U t) (pairT m i)) y x hy hx).eqTrans ?_
  ipra_eval [valuesBody]

theorem weight_at (U m i X x : PTm n) (hx : Γ ⊢[PRAAx] lt x X) :
    Γ ⊢[PRAAx] cell (weights U m i X) x zero ≐ target (cell (support U) x zero) m i := by
  refine (table_lookup weightsBody X one (pairT U (pairT m i)) x zero hx (le_refl one)).eqTrans ?_
  ipra_eval [weightsBody]

theorem chain (U m i N G X t y : PTm n) (ht : Γ ⊢[PRAAx] lt t G) (hy : Γ ⊢[PRAAx] lt y N) :
    Γ ⊢[PRAAx] cell (chains U m i N G X) y t ≐
      cell (rightMap (values U m i N X t) (weights U m i X) N X one) y zero := by
  refine (chain_at U m i N G X y t hy ht).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ N X one y zero hy (le_refl one)).eqSymm)
  unfold TerminalGeneratorTranslate.sum scalarDot
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hx] with [hy]
  ipra_scope x sh Δ shifting [U,m,i,N,X,t,y]
  exact (at_body U' m' i' t' y' x).eqTrans
    ((qmul_congr (value_at U' m' i' N' X' t' y' x hy hx).eqSymm
      (weight_at U' m' i' X' x hx).eqSymm).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem filled (A U m i b N G X t u : PTm n)
    (ht : Γ ⊢[PRAAx] lt t G) (hu : Γ ⊢[PRAAx] lt u b) :
    Γ ⊢[PRAAx] cell (valueRows A (chains U m i N G X) b N G) u t ≐
      cell (rightMap (paths A U m i b N X t) (weights U m i X) b X one) u zero := by
  have compose := right_map_compose (Γ := Γ) A (values U m i N X t) (weights U m i X) b N X one
  refine (right_map_cell A _ b N G u t hu ht).eqTrans (Prf.eqTrans ?_
    ((right_map_cell A _ b N one u zero hu (le_refl one)).eqSymm.eqTrans
      (cell_congr compose.eqSymm (.eqRefl _) (.eqRefl _))))
  unfold scalarDot
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hy] with [ht]
  ipra_scope y sh Δ shifting [U,m,i,N,G,X,t]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (chain U' m' i' N' G' X' t' y ht hy)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem energy (A U m i b N G X t : PTm n) (ht : Γ ⊢[PRAAx] lt t G) :
    Γ ⊢[PRAAx] diagonalValue w (valueRows A (chains U m i N G X) b N G) b zero t ≐
      diagonalValue w (rightMap (paths A U m i b N X t) (weights U m i X) b X one) b zero zero := by
  apply RationalFiniteSum.sum_ext
  ipra_enter [hu] with [ht]
  ipra_scope u sh Δ shifting [A,U,m,i,b,N,G,X,t]
  let S := valueRows A' (chains U' m' i' N' G' X') b' N' G'
  let T := rightMap (paths A' U' m' i' b' N' X' t') (weights U' m' i' X') b' X' one
  have a := filled A' U' m' i' b' N' G' X' t' u ht hu
  have e := (norm_body_at w S zero t' u).eqTrans
    ((multiply_congr (.eqRefl _) (qnormSq_congr a)).eqTrans (norm_body_at w T zero zero u).eqSymm)
  exact rationalEq_congr e.eqSymm (.eqRefl _) (.eqRefl _)

#print axioms filled
#print axioms energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedPaths
