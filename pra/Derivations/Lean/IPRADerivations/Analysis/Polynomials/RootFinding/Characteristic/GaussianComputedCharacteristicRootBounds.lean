import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicDeterminantProduct

/-!
# Bounds on the original characteristic-root products from the matrix

Every sample of the constant matrix name reads the same original
entry. The existing root program therefore supplies its computed
radius at every precision. The actual root-product fold multiplies
these bounds, giving a cofinal estimate from the source matrix.
-/

namespace LeanProofs.IPRA.Analysis.GaussianComputedCharacteristicRootBounds

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (bounded distanceBounded qnegative qnegative_canonical subst_bounded)
open GaussianRationalSyntheticDivision (qzero_add)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product qone_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCharacteristicDeterminantProduct (entryF rootProduct rootProductBounds)
open GaussianRationalReconstruction (factors subst_factors factors_zero factors_succ)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem negative_entry_at (A r j s : PTm n) : Γ ⊢[PRAAx]
    GaussianMatrixNames.entry entryF r j s A ≐ qnegative (cell A r j) := by
  simpa [entryF,GaussianMatrixNames.entry] using
    toPR_eq (Γ := Γ) (qnegative (cell (var 3) (var 0) (var 1)) : PTm 4) ![r,j,s,A]

private theorem sampled_entry_distance (A r j s t : PTm n) : Γ ⊢[PRAAx]
    distanceBounded (ap3 (GaussianMatrixNames.rowReaderF entryF) j s (GaussianMatrixNames.rowData r A))
      (ap3 (GaussianMatrixNames.rowReaderF entryF) j t (GaussianMatrixNames.rowData r A))
      (unit s+unit t) (unit s*unit t) := by
  let q := qnegative (cell A r j)
  let D := unit s*unit t
  have hs := (GaussianMatrixNames.row_reader_at (Γ := Γ) entryF r j s A).eqTrans (negative_entry_at A r j s)
  have ht := (GaussianMatrixNames.row_reader_at (Γ := Γ) entryF r j t A).eqTrans (negative_entry_at A r j t)
  have hd : Γ ⊢[PRAAx] le one D := positive_product _ _ (unit_positive s) (unit_positive t)
  have nonnegative : Γ ⊢[PRAAx] le (zero*D) ((unit s+unit t)*D) :=
    le_congr (zero_mul _).eqSymm (.eqRefl _) (zero_le _)
  exact distance_congr hs.eqSymm ht.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono q q zero D (unit s+unit t) D hd hd nonnegative
      (GaussianRationalPowerDifference.distance_refl_zero q D hd))

private theorem regular_entry (A r j : PTm n) : Γ ⊢[PRAAx]
    GaussianCoefficientNameBounds.regularCoefficient (GaussianMatrixNames.rowReaderF entryF) j (GaussianMatrixNames.rowData r A) := by
  refine .allI (.allI ?_)
  simpa only [Syn.shift,GaussianMatrixNames.subst_rowData] using
    sampled_entry_distance (Γ := (Γ.map Fm.shift).map Fm.shift)
      (Syn.shift (Syn.shift A)) (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift j)) (var 1) (var 0)

private theorem regular_row (A m r : PTm n) : Γ ⊢[PRAAx] GaussianMatrixNames.rowCN entryF m r A := by
  refine .allI (.impI ?_)
  let E := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  simpa only [E,Syn.shift,GaussianMatrixNames.subst_rowData] using
    regular_entry (Γ := E) (Syn.shift A) (Syn.shift r) (var 0)

theorem matrix_name_regular (A m : PTm n) : Γ ⊢[PRAAx] GaussianMatrixNames.CN entryF m A :=
  .allI (.impI (regular_row (Syn.shift A) (Syn.shift m) (var 0)))

def radius (A m : PTm n) : PTm n := GaussianCharacteristicRootSupport.radius entryF m A

ipra_subst radius

theorem root_bounded (A m t j : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] bounded (entry (GaussianCharacteristicRootSupport.roots entryF m t A) j) (radius A m) one :=
  GaussianCharacteristicRootSupport.root_radius entryF m t A j (matrix_name_regular A m) hm hj

/-- Every selected root in the given list satisfies the same literal rational cap. -/
def rootsBounded (S m U V : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ bounded (entry (Syn.shift S) (var 0)) (Syn.shift U) (Syn.shift V))

ipra_subst rootsBounded [Syn.subst_shift, Syn.shift_subst]

theorem bound_at (S m U V i : PTm n) (h : Γ ⊢[PRAAx] rootsBounded S m U V)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] bounded (entry S i) U V := by
  have rule : Γ ⊢[PRAAx] lt i m ⟶ bounded (entry S i) U V := by
    simpa only [rootsBounded,Fm.subst_imp,subst_lt,subst_bounded,subst_entry,Syn.subst_var,Syn.inst_zero,
      Syn.subst_inst_shift] using h.allE i
  exact .impE rule hi

private def foldBound (S m U V k : PTm n) : Fm PTm n :=
  le k m ⟶ bounded (factors S m qzero k) (pw U k) (pw V k)

ipra_subst foldBound

private theorem fold_bound (S m U V k : PTm n) (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] rootsBounded S m U V)
    (hk : Γ ⊢[PRAAx] le k m) : Γ ⊢[PRAAx] bounded (factors S m qzero k) (pw U k) (pw V k) := by
  let S₁ := Syn.shift S
  let m₁ := Syn.shift m
  let U₁ := Syn.shift U
  let V₁ := Syn.shift V
  have hs : Γ.map Fm.shift ⊢[PRAAx] rootsBounded S₁ m₁ U₁ V₁ := by
    simpa only [S₁,m₁,U₁,V₁,Fm.shift,Syn.shift,subst_rootsBounded] using h.shift
  have all : Γ ⊢[PRAAx] .all (foldBound S₁ m₁ U₁ V₁ (var 0)) := by
    ipra_qfind (⟨le_QF _ _,le_QF _ _⟩) [S₁,m₁,U₁,V₁,subst_foldBound]
    · exact .impI (bound_congr (factors_zero S m qzero).eqSymm (pw_zero U).eqSymm (pw_zero V).eqSymm qone_bounded)
    · refine .impI ?_
      let E := le (succ (var 0)) m₁ :: foldBound S₁ m₁ U₁ V₁ (var 0) :: Γ.map Fm.shift
      let j : PTm (n+1) := var 0
      let i := monus m₁ (succ j)
      let q := entry S₁ i
      have step : E ⊢[PRAAx] lt j m₁ := Prf.hyp0
      have denominator : E ⊢[PRAAx] le one V₁ := (Order.shift_one_le hv).wk.wk
      have prev : E ⊢[PRAAx] bounded (factors S₁ m₁ qzero j) (pw U₁ j) (pw V₁ j) :=
        .impE Prf.hyp1 (le_trans (le_succ_self _) step)
      have factor := bounded_negative q U₁ V₁ denominator
        (bound_at S₁ m₁ U₁ V₁ i hs.wk.wk (Common.monus_succ_lt _ _ step))
      have eq : E ⊢[PRAAx] GaussianRationalMetric.qsub qzero q ≐ qnegative q :=
        qzero_add _ (qnegative_canonical _)
      have f := bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) factor
      have num : E ⊢[PRAAx] pw U₁ (succ j) ≐ U₁*pw U₁ j := (pw_succ _ _).eqTrans (mul_comm _ _)
      have den : E ⊢[PRAAx] pw V₁ (succ j) ≐ V₁*pw V₁ j := (pw_succ _ _).eqTrans (mul_comm _ _)
      exact bound_congr (factors_succ _ _ _ _).eqSymm num.eqSymm den.eqSymm
        (bounded_product _ _ _ _ _ _ denominator (pw_one_le denominator j) f prev)
  have atK : Γ ⊢[PRAAx] foldBound S m U V k := by
    simpa only [S₁,m₁,U₁,V₁,subst_foldBound,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE k
  exact .impE atK hk

/-- Bound the actual selected characteristic-root product by the powers
of its common literal numerator and denominator. -/
theorem product_of_root_bounds (A m t U V : PTm n)
    (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] rootsBounded (GaussianCharacteristicRootSupport.roots entryF m t A) m U V) :
    Γ ⊢[PRAAx] bounded (rootProduct A m t) (pw U m) (pw V m) :=
  fold_bound _ m U V m hv h (le_refl m)

theorem product_bounded (A m t : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] bounded (rootProduct A m t) (pw (radius A m) m) one := by
  let S := GaussianCharacteristicRootSupport.roots entryF m t A
  let R := radius A m
  have h : Γ ⊢[PRAAx] rootsBounded S m R one := by
    refine .allI (.impI ?_)
    let E := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    have mm : E ⊢[PRAAx] le one (Syn.shift m) := (Order.shift_one_le hm).wk
    simpa only [E,S,R,Syn.shift,GaussianCharacteristicRootSupport.subst_roots,subst_radius,PTm.subst_succ,PTm.subst_zero] using
      root_bounded (Syn.shift A) (Syn.shift m) (Syn.shift t) (var 0) mm (Prf.hyp0 : E ⊢[PRAAx] lt (var 0) (Syn.shift m))
  exact bound_congr (.eqRefl _) (.eqRefl _) (GaussianPolynomialPerturbation.one_power m)
    (product_of_root_bounds A m t R one (le_refl one) h)

/-- The bound on the actual selected root list holds at every original
precision. The root program and the matrix data remain fixed. -/
def selectedRootsBounded (A m U V : PTm n) : Fm PTm n := .all
  (rootsBounded (GaussianCharacteristicRootSupport.roots entryF (Syn.shift m) (var 0) (Syn.shift A))
    (Syn.shift m) (Syn.shift U) (Syn.shift V))

ipra_subst selectedRootsBounded [Syn.subst_shift, Syn.shift_subst]

theorem selected_roots_at (A m U V t : PTm n) (h : Γ ⊢[PRAAx] selectedRootsBounded A m U V) :
    Γ ⊢[PRAAx] rootsBounded (GaussianCharacteristicRootSupport.roots entryF m t A) m U V := by
  simpa only [selectedRootsBounded, subst_rootsBounded, GaussianCharacteristicRootSupport.subst_roots,
    Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_var] using h.allE t

/-- Exact rational per-root caps yield the original degree-powered
cofinal root-product cap at all characteristic clocks. -/
theorem cofinal_rational_bound (A m U V : PTm n) (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] selectedRootsBounded A m U V) :
    Γ ⊢[PRAAx] rootProductBounds A m (pw U m) (pw V m) zero := by
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let A₁ := Syn.shift A
  let m₁ := Syn.shift m
  let U₁ := Syn.shift U
  let V₁ := Syn.shift V
  let D := unit (var 0 : PTm (n+1))
  have cap : Δ ⊢[PRAAx] selectedRootsBounded A₁ m₁ U₁ V₁ := by
    simpa only [Δ,A₁,m₁,U₁,V₁,Fm.shift,Syn.shift,subst_selectedRootsBounded] using h.shift
  have den : Δ ⊢[PRAAx] le one V₁ := Order.shift_one_le hv
  have b := product_of_root_bounds A₁ m₁ (var 0) U₁ V₁ den (selected_roots_at A₁ m₁ U₁ V₁ (var 0) cap)
  have d := pw_one_le den m₁
  have padded : Δ ⊢[PRAAx] bounded (rootProduct A₁ m₁ (var 0)) (pw U₁ m₁*D+zero*pw V₁ m₁) (pw V₁ m₁*D) :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ d
      (positive_product _ _ d (unit_positive (var 0))) (le_of_eq_add (d := zero) (by ipra_ring)) b
  simpa only [Δ,A₁,m₁,U₁,V₁,D,rootProductBounds,GaussianRationalSlackRemoval.slack,Syn.shift,subst_ap2,
    PTm.subst_zero,unit] using padded

theorem cofinal_bound (A m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rootProductBounds A m (pw (radius A m) m) one zero := by
  refine .allI ?_
  let E := Γ.map Fm.shift
  let A₁ := Syn.shift A
  let m₁ := Syn.shift m
  let D := unit (var 0 : PTm (n+1))
  let U := pw (radius A₁ m₁) m₁
  have mm : E ⊢[PRAAx] le one m₁ := Order.shift_one_le hm
  have padded : E ⊢[PRAAx] bounded (rootProduct A₁ m₁ (var 0)) (U*D+zero*one) (one*D) :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (le_refl one)
      (le_congr (.eqRefl _) (one_mul D).eqSymm (unit_positive (var 0))) (le_of_eq_add (d := zero) (by ipra_ring))
      (product_bounded A₁ m₁ (var 0) mm)
  simpa only [E,A₁,m₁,U,D,rootProductBounds,GaussianRationalSlackRemoval.slack,Syn.shift,subst_radius,
    subst_ap2,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,unit] using padded

theorem actual_matrix_name_regular_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (GaussianMatrixNames.CN entryF (var 1) (var 0)) :=
  closeUniv 2 (matrix_name_regular _ _)

theorem actual_computed_root_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (le one (var 1) ⟶ lt (var 3) (var 1) ⟶
      bounded (entry (GaussianCharacteristicRootSupport.roots entryF (var 1) (var 2) (var 0)) (var 3))
        (radius (var 0) (var 1)) one) :=
  closeUniv 4 (.impI (.impI (root_bounded _ _ _ _ Prf.hyp1 Prf.hyp0)))

theorem actual_computed_product_cofinal_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (le one (var 1) ⟶ rootProductBounds (var 0) (var 1) (pw (radius (var 0) (var 1)) (var 1)) one zero) :=
  closeUniv 2 (.impI (cofinal_bound _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianComputedCharacteristicRootBounds
