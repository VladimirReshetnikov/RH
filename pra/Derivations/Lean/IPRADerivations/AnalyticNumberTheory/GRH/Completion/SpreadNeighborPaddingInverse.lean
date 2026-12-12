import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPaddingProduct

/-! The last columns of each padded matrix are unit vectors.
A product ending in a padded matrix therefore preserves these
columns up to the canonical recoding of their entries. Together
with the leading square this propagates both inverse laws. -/

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPadding

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta delta_canonical)
open GaussianRationalLagrangeCardinals (delta_unequal)
open GaussianVandermondeCompletionElimination (delta_symm)
open GaussianTranslatedNonconstant (recode subst_recode recode_eq recode_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData deltaBody delta_body_at sum_delta)
open SpreadInducedAction (identity_at)
open SpreadNeighborLattice (inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X Y M N i j : PTm n}

private def along : PTm 2 := cell (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem along_at (A i j : PTm n) :
    Γ ⊢[PRAAx] inst2 along j (pairT A i) ≐ cell A i j := by
  ipra_eval [along,subst_cell]

theorem last_column (A X : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (e : Γ ⊢[PRAAx] le M j) :
    Γ ⊢[PRAAx] cell (rightMap A (pad X M N) N N N) i j ≐ recode (cell A i j) := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    ((GaussianRationalMatrixFiniteSums.sum_delta along N j (pairT A i) hj).eqTrans (recode_congr (along_at _ _ _))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ (GaussianRationalMatrixFiniteSums.deltaBody along) N _ (pairT j (pairT A i)) ?_
  ipra_enter [hk] with [hj,e] using [subst_scalarData,subst_pad]
  have r := (outer_column (Syn.shift X) hk hj e).eqTrans (delta_symm _ _)
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (along_at _ _ _).eqSymm r).eqTrans
    ((qmul_commutative _ _).eqTrans (GaussianRationalMatrixFiniteSums.delta_body_at _ _ _ _).eqSymm))

private theorem padded_at (h : Γ ⊢[PRAAx] le M N)
    (u : Γ ⊢[PRAAx] identityCells (rightMap X Y M M M) M)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] recode (cell (rightMap (pad X M N) (pad Y M N) N N N) i j) ≐ delta i j := by
  ipra_rcases lt_or_le j M as a | b with [h,u,hi,hj]
  · ipra_rcases lt_or_le i M as c | d with [h,u,hi,a]
    · exact (recode_congr (leading h (pad_block X h) (pad_block Y h) c a)).eqTrans
        (identity_at _ _ _ _ u c a)
    · have z := (mixed_product h (pad_block X h) (pad_block Y h) a hi d).andE₂
      have l := delta_unequal i j (Order.ne_symm (Common.ne_of_lt (lt_of_lt_of_le a d)))
      exact (recode_congr (z.eqTrans l.eqSymm)).eqTrans (recode_eq _ (delta_canonical i j))
  · have e := (recode_congr (outer_column X hi hj b)).eqTrans (recode_eq _ (delta_canonical i j))
    exact (recode_congr ((last_column _ Y hi hj b).eqTrans e)).eqTrans (recode_eq _ (delta_canonical i j))

theorem padded_identity (h : Γ ⊢[PRAAx] le M N)
    (u : Γ ⊢[PRAAx] identityCells (rightMap X Y M M M) M) :
    Γ ⊢[PRAAx] identityCells (rightMap (pad X M N) (pad Y M N) N N N) N := by
  ipra_enter [hi,hj] with [h,u] using [subst_identityCells,subst_rightMap,subst_pad,subst_recode,
    subst_delta,subst_cell]
  exact padded_at h u hi hj

theorem pad_inverse (h : Γ ⊢[PRAAx] le M N) (v : Γ ⊢[PRAAx] inverse X Y M) :
    Γ ⊢[PRAAx] inverse (pad X M N) (pad Y M N) N :=
  .andI (padded_identity h v.andE₁) (padded_identity h v.andE₂)

#print axioms pad_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPadding
