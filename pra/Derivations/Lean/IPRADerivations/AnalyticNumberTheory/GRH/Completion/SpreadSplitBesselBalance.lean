import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselOriented

/-! Recover the Hermitian residual from the ordered matrix
comparison, using self-adjointness of the actual Gram matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 295000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open SpreadGramError (centered centered_at subst_centered quotient sub_congr)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint gram subst_gram)
open SpreadMatrixTrace (read)
open SpreadClassPairing (hermitian hermitian_at subst_hermitian)
open SpreadPairingFlat (slot subst_slot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem read_side (X B M d t c i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (centered (gram X M d) (dilate B d c) d t) i j ≐
      quotient t (cell (gram X M d) i j) (qmul (naturalPoint c) (cell B i j)) :=
  (centered_at _ _ _ _ _ _ hi hj).eqTrans
    (qmul_congr (.eqRefl _) (sub_congr (.eqRefl _) (dilate_at _ _ _ _ _ hi hj)))

theorem balance_at (X B M d t c i j : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    let Y := centered (gram X M d) (dilate B d (c+c)) d t
    let C := centered (gram X M d) (hermitian B d c) d t
    Γ ⊢[PRAAx] qadd (cell Y i j) (cell (adjoint Y d d) i j) ≐
      qadd (cell C i j) (cell C i j) := by
  intro Y C
  have star := (adjoint_at (gram X M d) d d j i hj hi).eqSymm.eqTrans
    (read (SpreadMatrixCompression.column_star X M d) hi hj)
  have b := (adjoint_at Y d d j i hj hi).eqTrans
    ((point_congr (read_side X B M d t (c+c) j i hj hi)).eqTrans (reverse_quotient _ _ _ _ _ ht star))
  have e := (centered_at (gram X M d) (hermitian B d c) d t i j hi hj).eqTrans
    (qmul_congr (.eqRefl _) (sub_congr (.eqRefl _) (hermitian_at B d c i j hi hj)))
  exact (qadd_congr (read_side X B M d t (c+c) i j hi hj) b).eqTrans
    ((oriented_mean _ _ _ _ _).eqTrans (qadd_congr e e).eqSymm)

theorem balance (X B M d t c : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] balances (centered (gram X M d) (dilate B d (c+c)) d t)
      (centered (gram X M d) (hermitian B d c) d t) d := by
  unfold balances
  ipra_enter [hk] with [hd,ht] using [subst_centered,subst_dilate,subst_gram,subst_hermitian]
  have h := Common.pos_of_one_le hd
  exact balance_at _ _ _ _ _ _ _ _ ht (div_mod_at (x := var 0) h).andE₂
    (Division.quo_lt_of_lt_mul h hk)

#print axioms balance_at
#print axioms balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
