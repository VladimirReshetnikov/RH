import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticCoefficientValues
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapRank

/-! # A single scaled column under left multiplication

The columns may occupy different positions in matrices of different
widths. Equality after recoding the entries suffices because the
products in every row sum already use canonical values. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianScaledColumn

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul qmul_canonical)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData sum_scale_of)
open GaussianRationalPowerAlgebra (commute_nested)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode subst_recode recode_eq recode_congr)

variable {d : ℕ} {Γ : List (Fm PTm d)}
  {X Y m k n w r i j p z : PTm d}

def scaled (X Y k j p z : PTm d) : Fm PTm d :=
  .all (lt (var 0) (Syn.shift k) ⟶
    cell (Syn.shift X) (var 0) (Syn.shift j) ≐
      qmul (Syn.shift z) (cell (Syn.shift Y) (var 0) (Syn.shift p)))

def recoded (X Y k j p z : PTm d) : Fm PTm d :=
  .all (lt (var 0) (Syn.shift k) ⟶
    recode (cell (Syn.shift X) (var 0) (Syn.shift j)) ≐
      qmul (Syn.shift z) (cell (Syn.shift Y) (var 0) (Syn.shift p)))

ipra_subst scaled [Syn.subst_shift,Syn.shift_subst,subst_qmul,subst_cell]
ipra_subst recoded [Syn.subst_shift,Syn.shift_subst,subst_recode,subst_qmul,subst_cell]

theorem scaled_at (h : Γ ⊢[PRAAx] scaled X Y k j p z) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] cell X i j ≐ qmul z (cell Y i p) := by
  ipra_elim h at i with [hi] using [scaled,subst_qmul,subst_cell]

theorem recoded_at (h : Γ ⊢[PRAAx] recoded X Y k j p z) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] recode (cell X i j) ≐ qmul z (cell Y i p) := by
  ipra_elim h at i with [hi] using [recoded,subst_recode,subst_qmul,subst_cell]

theorem scaled_of_recode_right
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift k) ⟶
      cell (Syn.shift X) (var 0) (Syn.shift j) ≐
        qmul (Syn.shift z) (recode (cell (Syn.shift Y) (var 0) (Syn.shift p))))) :
    Γ ⊢[PRAAx] scaled X Y k j p z := by
  unfold scaled
  ipra_enter [hi]
  exact (h.allOpen.wk.impE hi).eqTrans (qmul_recode_right _ _)

theorem recoded_of_scaled (h : Γ ⊢[PRAAx] scaled X Y k j p z) :
    Γ ⊢[PRAAx] recoded X Y k j p z := by
  unfold recoded
  ipra_enter [hi]
  exact (recode_congr (h.allOpen.wk.impE hi)).eqTrans (recode_eq _ (qmul_canonical _ _))

theorem rightMap_recoded (A : PTm d) (h : Γ ⊢[PRAAx] recoded X Y k j p z)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j n) (hp : Γ ⊢[PRAAx] lt p w) :
    Γ ⊢[PRAAx] cell (rightMap A X m k n) r j ≐ qmul z (cell (rightMap A Y m k w) r p) := by
  refine (right_map_cell _ _ _ _ _ _ _ hr hj).eqTrans
    (Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (right_map_cell _ _ _ _ _ _ _ hr hp).eqSymm))
  refine sum_scale_of ?_
  ipra_enter [hi] using [subst_scalarData]
  refine (scalar_body_at _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (scalar_body_at _ _ _ _ _).eqSymm))
  exact (qmul_recode_right _ _).eqSymm.eqTrans
    ((qmul_congr (.eqRefl _) (h.allOpen.wk.impE hi)).eqTrans (commute_nested _ _ _))

theorem rightMap_at (A : PTm d) (h : Γ ⊢[PRAAx] scaled X Y k j p z)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j n) (hp : Γ ⊢[PRAAx] lt p w) :
    Γ ⊢[PRAAx] cell (rightMap A X m k n) r j ≐ qmul z (cell (rightMap A Y m k w) r p) :=
  rightMap_recoded A (recoded_of_scaled h) hr hj hp

theorem rightMap_scaled (A m : PTm d) (h : Γ ⊢[PRAAx] scaled X Y k j p z)
    (hj : Γ ⊢[PRAAx] lt j n) (hp : Γ ⊢[PRAAx] lt p w) :
    Γ ⊢[PRAAx] scaled (rightMap A X m k n) (rightMap A Y m k w) m j p z := by
  unfold scaled
  ipra_enter [hr] with [h,hj,hp] using [subst_scaled,subst_rightMap]
  exact rightMap_at _ h hr hj hp

#print axioms subst_scaled
#print axioms subst_recoded
#print axioms scaled_at
#print axioms recoded_at
#print axioms scaled_of_recode_right
#print axioms recoded_of_scaled
#print axioms rightMap_recoded
#print axioms rightMap_at
#print axioms rightMap_scaled

end LeanProofs.IPRA.Analysis.GaussianScaledColumn
