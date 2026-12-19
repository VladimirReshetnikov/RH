import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations

/-! Reading a linear combination of coded Gaussian matrices at a fixed entry. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEntryTactic

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra
  (matAdd matSub matScale matAdd_at matSub_at matScale_at)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B M N i j x y c : PTm n}

theorem add_entry (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (ha : Γ ⊢[PRAAx] cell A i j ≐ x) (hb : Γ ⊢[PRAAx] cell B i j ≐ y) :
    Γ ⊢[PRAAx] cell (matAdd A B M N) i j ≐ qadd x y :=
  (matAdd_at A B M N i j hi hj).eqTrans (qadd_congr ha hb)

theorem sub_entry (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (ha : Γ ⊢[PRAAx] cell A i j ≐ x) (hb : Γ ⊢[PRAAx] cell B i j ≐ y) :
    Γ ⊢[PRAAx] cell (matSub A B M N) i j ≐ qsub x y :=
  (matSub_at A B M N i j hi hj).eqTrans (qsub_congr ha hb)

theorem scale_entry (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (ha : Γ ⊢[PRAAx] cell A i j ≐ x) :
    Γ ⊢[PRAAx] cell (matScale c A M N) i j ≐ qmul c x :=
  (matScale_at c A M N i j hi hj).eqTrans (qmul_congr (.eqRefl c) ha)

theorem compare_entries (ha : Γ ⊢[PRAAx] cell A i j ≐ x) (hb : Γ ⊢[PRAAx] cell B i j ≐ y)
    (e : Γ ⊢[PRAAx] x ≐ y) : Γ ⊢[PRAAx] cell A i j ≐ cell B i j :=
  ha.eqTrans (e.eqTrans hb.eqSymm)

/-- Read both sides of a matrix entry equality at indices bounded by
`hi` and `hj`. Reduce `matAdd`, `matSub` and `matScale` via their lookup
lemmas, leaving an equality of scalar expressions on the input cells. -/
macro "ipra_matrix_entry " hi:ident hj:ident : tactic => `(tactic| (
  apply compare_entries
  iterate 2
    focus
      repeat' first
        | with_reducible apply add_entry $hi $hj
        | with_reducible apply sub_entry $hi $hj
        | with_reducible apply scale_entry $hi $hj
        | exact Prf.eqRefl _))

end LeanProofs.IPRA.Analysis.GaussianMatrixEntryTactic
