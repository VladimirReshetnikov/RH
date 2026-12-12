import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedArray
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMatrixEquality

/-! A single rectangular matrix for all translates. Its column
g d + j is column j of translate g. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslateBundle

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram)
open SpreadTranslatedTable (translate subst_translate productAt)
open SpreadTranslatedArray (paired)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body (T : PTm 3) : PTm 3 :=
  let d := fstT (var 2)
  inst3 T (var 0) (rem (var 1) d) (pairT (quo (var 1) d) (sndT (var 2)))

def bundle (T : PTm 3) (G L d y : PTm n) :=
  table (body T) L (G*d) (pairT d y)

ipra_subst bundle

theorem at_column (T : PTm 3) (G L d y g i j : PTm n)
    (hg : Γ ⊢[PRAAx] lt g G) (hi : Γ ⊢[PRAAx] lt i L) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (bundle T G L d y) i (g*d+j) ≐ cell (translate T L d g y) i j := by
  have qr := BlockSum.qr_block (i := g) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)) hj
  refine (table_lookup _ _ _ _ _ _ hi (paired hg hj)).eqTrans
    (Prf.eqTrans ?_ (table_lookup T L d (pairT g y) i j hi hj).eqSymm)
  refine Prf.eqTrans ?_ (congrInst3 T (.eqRefl i) qr.andE₂ (congrPairT qr.andE₁ (.eqRefl y)))
  ipra_eval [body,inst3]
  exact congrInst3 T (.eqRefl _) (congrAp2 remF (.eqRefl _) (fst_pair _ _))
    (congrPairT (congrAp2 quoF (.eqRefl _) (fst_pair _ _)) (snd_pair _ _))

theorem gram_at (T : PTm 3) (G L d y g i h j : PTm n)
    (hg : Γ ⊢[PRAAx] lt g G) (hi : Γ ⊢[PRAAx] lt i d)
    (hh : Γ ⊢[PRAAx] lt h G) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (gram (bundle T G L d y) L (G*d)) (g*d+i) (h*d+j) ≐
      productAt (translate T L d g y) (translate T L d h y) L d i j := by
  let A := bundle T G L d y
  let B := translate T L d g y
  let C := translate T L d h y
  refine (right_map_cell (adjoint A L (G*d)) A _ _ _ _ _ (paired hg hi) (paired hh hj)).eqTrans
    (Prf.eqTrans ?_ (right_map_cell (adjoint B L d) C d L d i j hi hj).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hu] with [hg,hi,hh,hj] using [A,B,C,subst_scalarData,subst_adjoint,subst_bundle,subst_translate]
  have e := (adjoint_at _ _ _ _ _ hu (paired hg hi)).eqTrans
    ((GaussianRationalConjugation.point_congr (at_column T _ _ _ (Syn.shift y) _ _ _ hg hu hi)).eqTrans
      (adjoint_at _ _ _ _ _ hu hi).eqSymm)
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr e
    (at_column T _ _ _ _ _ _ _ hh hu hj)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms gram_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslateBundle
