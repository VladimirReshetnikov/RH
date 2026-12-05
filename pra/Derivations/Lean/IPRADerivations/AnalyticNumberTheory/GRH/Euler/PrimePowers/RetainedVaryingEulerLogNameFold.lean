import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogName
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogStability

/-! The Leibniz recurrence of the strict-right moments with both families
evaluated at named observations. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogNameFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalRiemannRefinement (sum_distance)
open RawCharacterFractionalLogNameBounds (name_bound_through)
open RetainedVaryingEulerLogCutoff (cutoffData subst_cutoffData)
open RetainedVaryingEulerLogCauchy (sampleData)
open RetainedVaryingEulerLogCofinal (subst_sampleData)
open RetainedVaryingEulerLogStability (lowerError subst_lowerError named_order_as_euler_head)
open RetainedVaryingEulerLogProduct (binomial_radius)
open RetainedVaryingEulerLogRecurrence (nameData subst_nameData namedOrderBody factorError
  named_recurrence_at_refined_clock)
open RetainedVaryingEulerLogName (orderCutoff orderClock subst_orderCutoff subst_orderClock
  order_cutoff_pays order_clock_pays prefix_against_name)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def productData (s q o a b u v den floor k : PTm n) : PTm n := pack ![s,q,o,a,b,u,v,den,floor,k]

ipra_subst productData [subst_pack]

private def field (j : Fin 10) (z : PTm n) : PTm n := at1 (projections 10 j) z

private theorem subst_field {m : ℕ} (σ : Fin n → PTm m) (j : Fin 10) (z : PTm n) :
    Syn.subst σ (field j z) = field j (Syn.subst σ z) := at1_subst _ _ _

/-- The binomial term with the genuine named Euler moment and the
complementary named Dirichlet moment at one precision. -/
def productTerm (s q o a b u v den floor k j : PTm n) : PTm n :=
  let U := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den (monus k j))
  let H := ap2 RetainedVaryingEulerLogName.nameF s (RetainedVaryingEulerLogName.data q o a b u v den floor j)
  qmul (naturalPoint (gb k j)) (qmul U H)

ipra_subst productTerm [subst_qmul,subst_naturalPoint,RawCharacterFractionalLogName.subst_data,
  RetainedVaryingEulerLogName.subst_data,PTm.subst_monus,subst_ap2]

def productBody : PTm 2 :=
  let z := var 1
  productTerm (field 0 z) (field 1 z) (field 2 z) (field 3 z) (field 4 z)
    (field 5 z) (field 6 z) (field 7 z) (field 8 z) (field 9 z) (var 0)

theorem product_at (s q o a b u v den floor k j : PTm n) :
    Γ ⊢[PRAAx] inst2 productBody j (productData s q o a b u v den floor k) ≐
      productTerm s q o a b u v den floor k j := by
  let args : Fin 10 → PTm n := ![s,q,o,a,b,u,v,den,floor,k]
  let z := pack args
  have read (i : Fin 10) : Γ ⊢[PRAAx] field i z ≐ args i := projections_pack args i
  change Γ ⊢[PRAAx] Syn.subst ![j,z] productBody ≐
    productTerm (args 0) (args 1) (args 2) (args 3) (args 4) (args 5) (args 6) (args 7) (args 8) (args 9) j
  simp only [productBody,subst_productTerm,subst_field,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (productTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
      (var 7) (var 8) (var 9) (var 10) : PTm 11)
    with [read 0,read 1,read 2,read 3,read 4,read 5,read 6,read 7,read 8,read 9,.eqRefl j]
    using [subst_productTerm]

/-- Replace the original finite Euler heads in any initial segment of
the binomial fold by their named observations, using one common cutoff
and one common clock. -/
theorem fold_distance (s q o a b u v den floor k J X p : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hJ : Γ ⊢[PRAAx] le J (succ k))
    (hX : Γ ⊢[PRAAx] le (orderCutoff s b k) X)
    (hp : Γ ⊢[PRAAx] le (orderClock s X b k) p) :
    let x := sampleData q o a b u v den floor X p
    let z := pairT X (pairT (cutoffData p k x) (nameData s q o a b u v den))
    let Z := productData s q o a b u v den floor k
    Γ ⊢[PRAAx] distanceBounded (sum namedOrderBody J z) (sum productBody J Z) (J*lowerError b k one) (unit s) := by
  intro x z Z
  refine sum_distance namedOrderBody productBody J z Z (lowerError b k one) (unit s) (unit_positive s)
    (.allI (.impI ?_))
  simp only [x,z,Z,Syn.shift,subst_pairT,subst_cutoffData,subst_nameData,subst_productData,subst_sampleData,
    subst_lowerError,subst_unit,PTm.subst_succ,PTm.subst_zero,one]
  let sh (w : PTm n) := Syn.shift w
  let j : PTm (n+1) := var 0
  let Δ := lt j (sh J) :: Γ.map Fm.shift
  have src : Δ ⊢[PRAAx] RawCharacterFractionalLogName.source (sh q) (sh o) (sh a) (sh b) (sh den) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,RawCharacterFractionalLogName.subst_source] using hs.shift.wk
  have Jcap : Δ ⊢[PRAAx] le (sh J) (succ (sh k)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_succ] using hJ.shift.wk
  have atX : Δ ⊢[PRAAx] le (orderCutoff (sh s) (sh b) (sh k)) (sh X) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_orderCutoff] using hX.shift.wk
  have atP : Δ ⊢[PRAAx] le (orderClock (sh s) (sh X) (sh b) (sh k)) (sh p) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_orderClock] using hp.shift.wk
  have hj : Δ ⊢[PRAAx] le j (sh k) := Order.le_of_lt_succ (le_trans (Prf.hyp0 : Δ ⊢[PRAAx] lt j (sh J)) Jcap)
  have euler := prefix_against_name (sh s) (sh s) (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den)
    (sh floor) j (sh X) (sh p) src (le_refl _)
    (le_trans (order_cutoff_pays _ _ _ _ hj) atX)
    (le_trans (order_clock_pays _ _ _ _ _ hj) atP)
  have U := name_bound_through (sh s) (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den)
    (monus (sh k) j) (sh k) src (Common.monus_le_self _ _)
  have bin := binomial_radius (sh k) j hj
  have hE := unit_positive (Γ := Δ) (sh s)
  exact distance_congr
    (named_order_as_euler_head (Γ := Δ) (sh s) (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den) (sh k) j
      (sh X) (sh p) (sampleData (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den) (sh floor) (sh X) (sh p))).eqSymm
    (product_at (sh s) (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den) (sh floor) (sh k) j).eqSymm
    (.eqRefl _) (.eqRefl _) (distance_mul_left_one hE bin (distance_mul_left_one hE U euler))

/-- At every observation, the complete named binomial fold approximates
the next original Dirichlet moment with an order-dependent multiplier
independent of the observation precision. -/
theorem named_leibniz_at_precision (s q o a b u v den floor k : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den) :
    let Z := productData s q o a b u v den floor k
    let U := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den (succ k))
    Γ ⊢[PRAAx] distanceBounded (sum productBody (succ k) Z) U
      (succ k*lowerError b k one+(succ k*factorError b k+two)) (unit s) := by
  intro Z U
  let X := orderCutoff s b k
  let p := orderClock s X b k
  have hE := unit_positive (Γ := Γ) s
  have replace := fold_distance s q o a b u v den floor k (succ k) X p hs (le_refl _) (le_refl _) (le_refl _)
  have recurrence := named_recurrence_at_refined_clock s q o a b u v den floor X k p hs (le_add_right _ _) (le_add_right _ _)
  exact distance_triangle_same _ _ _ _ _ _ hE (distance_symmetric _ _ _ _ hE replace) recurrence

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogNameFold
