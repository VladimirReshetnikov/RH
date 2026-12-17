import IPRADerivations.Algebra.DividedPowers.TableCertificateReduction
import IPRADerivations.Algebra.DividedPowers.TableRingEquiv
import IPRADerivations.Algebra.DividedPowers.TableDerivativeFactor
import IPRADerivations.Algebra.DividedPowers.ThetaPolynomialTestMap

/-! # The reduction map on representatives: the same tables modulo a divisor

Over a packet of modulus `Q`, the class of a table does not change when every
entry is replaced by its coordinatewise reduction modulo `Q`
(`of_table_project`), and the same holds for slopes and constants
(`slope_project`, `constant_table_project`). The reduction map of a monic
packet modulo a divisor `Q` of its modulus is therefore the identity on
representatives:

* `reductionMap_table`: the class of `Y` goes to the class of the same `Y`;
* `reductionMap_slope`, `reductionMap_constant`: the same for slopes and
  constants;
* `reductionMap_surjective`: every table modulo `Q` is the reduction of a
  table modulo `q`.

Hence a statement of the table ring that is written with classes, slopes and
constants only holds modulo `Q` for the same coded tables: the equation of the
curve, the velocity equations, the theta motion and the rational map
certificate (`on_curve_reduce_same`, `motion_reduce_same`,
`theta_motion_reduce_same`, `rational_map_data_reduce_same`). No table is
projected. Statements that recompute a history or an evaluation in the packet
are not covered; for them see `curve_theta_reduce`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] {n : ℕ}
  {Γ : List (Fm PTm n)}

omit [ModularCoefficients] in
/-- The projection to the first `F` coordinates modulo `Q` is the reduction `v ↦ 1·v` of the
packet `(Q, F)`. -/
theorem project_entry (Q F v : PTm n) :
    Γ ⊢[PRAAx] inst2 projectBody v (pairT Q F) ≐ coeffScale Q F one v := by
  rw [coordinate_scale]
  exact project_body Q F v

omit [ModularCoefficients] in
/-- A table and its projection have the same class over the packet they are projected to. -/
theorem of_table_project (b : TableContext Γ) (M Y : PTm n) (hM : Γ ⊢[PRAAx] le b.N M) :
    ofTable b (projectJet b.q b.F M Y) = ofTable b Y := by
  refine of_table_reduced_entries b _ _ ?_
  unfold projectJet
  ipra_enter [hi] with [hM] using [subst_jetMap,subst_pairT]
  exact (jet_map_at projectBody _ _ _ _ (lt_of_lt_of_le hi hM)).eqTrans (project_entry _ _ _)

omit [ModularCoefficients] in
theorem slope_project (b : TableContext Γ) (M Y : PTm n) (hM : Γ ⊢[PRAAx] lt b.N M) :
    slope b (projectJet b.q b.F M Y) = slope b Y := by
  refine of_table_reduced_entries b _ _ ?_
  unfold projectJet
  ipra_enter [hi] with [hM] using [subst_tableDiff,subst_jetMap,subst_pairT]
  refine (table_diff_at _ _ _ hi).eqTrans ?_
  refine (jet_map_at projectBody _ _ _ _ (le_trans (Common.succ_le_succ hi) hM)).eqTrans ?_
  exact (project_entry _ _ _).eqTrans (scalar_right_congr _ _ _ (table_diff_at _ _ _ hi).eqSymm)

theorem constant_table_project (b : TableContext Γ) (a : PTm n) :
    constantTable b (inst2 projectBody a (pairT b.q b.F)) = constantTable b a := by
  have one_scalar : tableScalar b one = 1 :=
    (show tableScalar b (num 1) = ((1 : ℕ) : Carrier b) from table_scalar_num b 1).trans
      Nat.cast_one
  rw [constant_table_congr b (project_entry b.q b.F a), constant_table_scale, one_scalar,
    _root_.one_mul]

variable [MonicCoefficients] [PackedMonicCoefficients]

/-- The reduction map sends the class of a table to the class of the same table. -/
theorem reductionMap_table (c : TableContext Γ) (Q T i : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (dv : Γ ⊢[PRAAx] dvd Q c.q) (hi : Γ ⊢[PRAAx] le i c.N) (Y : PTm n) :
    reductionMap c Q T i hQ dv hi (ofTable c Y) = ofTable (reducedContext c Q T i hQ) Y :=
  of_table_project (reducedContext c Q T i hQ) c.N Y hi

theorem reductionMap_slope (c : TableContext Γ) (Q T i : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (dv : Γ ⊢[PRAAx] dvd Q c.q) (hi : Γ ⊢[PRAAx] le i c.N) (Y : PTm n) :
    reductionMap c Q T i hQ dv hi (slope c Y) = slope (reducedContext c Q T i hQ) Y :=
  (coefficientMap_slope c (reducedContext c Q T i hQ) projectBody (pairT Q c.F)
    (full_hom c.q Q c.F c.R c.S T c.hq hQ dv c.hF c.hR) hi Y).trans
    (slope_project (reducedContext c Q T i hQ) (succ c.N) Y (Common.lt_succ_of_le hi))

theorem reductionMap_constant (c : TableContext Γ) (Q T i : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (dv : Γ ⊢[PRAAx] dvd Q c.q) (hi : Γ ⊢[PRAAx] le i c.N) (a : PTm n) :
    reductionMap c Q T i hQ dv hi (constantTable c a) =
      constantTable (reducedContext c Q T i hQ) a :=
  (coefficientMap_constant c (reducedContext c Q T i hQ) projectBody (pairT Q c.F)
    (full_hom c.q Q c.F c.R c.S T c.hq hQ dv c.hF c.hR) hi a).trans
    (constant_table_project (reducedContext c Q T i hQ) a)

/-- Every table modulo `Q` is the reduction of a table modulo `q`. -/
theorem reductionMap_surjective (c : TableContext Γ) (Q T i : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (dv : Γ ⊢[PRAAx] dvd Q c.q) (hi : Γ ⊢[PRAAx] le i c.N) :
    Function.Surjective (reductionMap c Q T i hQ dv hi) := fun e => by
  induction e using table_ind (reducedContext c Q T i hQ) with
  | _ Y => exact ⟨ofTable c Y, reductionMap_table c Q T i hQ dv hi Y⟩

theorem on_curve_reduce_same (c : TableContext Γ) (Q T i : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (dv : Γ ⊢[PRAAx] dvd Q c.q) (hi : Γ ⊢[PRAAx] le i c.N) {a u y : PTm n}
    (p : onCurve c a u y) : onCurve (reducedContext c Q T i hQ) a u y :=
  on_curve_map (reductionMap c Q T i hQ dv hi) (fun Y => Y)
    (reductionMap_table c Q T i hQ dv hi) p

theorem motion_reduce_same (c : TableContext Γ) (Q T i : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (dv : Γ ⊢[PRAAx] dvd Q c.q) (hi : Γ ⊢[PRAAx] le i c.N) {a u y : PTm n} {r : Carrier c}
    (v : motion c a u y r) :
    motion (reducedContext c Q T i hQ) a u y (reductionMap c Q T i hQ dv hi r) :=
  motion_map (reductionMap c Q T i hQ dv hi) (fun Y => Y)
    (reductionMap_table c Q T i hQ dv hi) (reductionMap_slope c Q T i hQ dv hi) v

theorem theta_motion_reduce_same (c : TableContext Γ) (Q T i : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (dv : Γ ⊢[PRAAx] dvd Q c.q) (hi : Γ ⊢[PRAAx] le i c.N)
    {β u v t : PTm n} {r : Carrier c} (h : thetaMotion c β u v t r) :
    thetaMotion (reducedContext c Q T i hQ) β u v t (reductionMap c Q T i hQ dv hi r) := by
  have val := reductionMap_table c Q T i hQ dv hi
  have slo := reductionMap_slope c Q T i hQ dv hi
  constructor
  · simpa only [map_mul, map_add, val, slo] using congrArg (reductionMap c Q T i hQ dv hi) h.1
  · simpa only [map_mul, map_neg, val, slo] using congrArg (reductionMap c Q T i hQ dv hi) h.2

/-- A rational map certificate over a monic packet is a certificate modulo every divisor of the
modulus, at every shorter length, for the same coded tables. -/
theorem rational_map_data_reduce_same (c : TableContext Γ) (Q T i : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (dv : Γ ⊢[PRAAx] dvd Q c.q) (hi : Γ ⊢[PRAAx] le i c.N)
    {a u v X V A B C : PTm n} {μ : Carrier c} (h : RationalMapData c a u v X V A B C μ) :
    RationalMapData (reducedContext c Q T i hQ) a u v X V A B C
      (reductionMap c Q T i hQ dv hi μ) :=
  rational_map_data_map c (reducedContext c Q T i hQ) (reductionMap c Q T i hQ dv hi)
    (fun Y => Y) (reductionMap_table c Q T i hQ dv hi) (reductionMap_slope c Q T i hQ dv hi) h

#print axioms project_entry
#print axioms of_table_project
#print axioms slope_project
#print axioms constant_table_project
#print axioms reductionMap_table
#print axioms reductionMap_slope
#print axioms reductionMap_constant
#print axioms reductionMap_surjective
#print axioms on_curve_reduce_same
#print axioms motion_reduce_same
#print axioms theta_motion_reduce_same
#print axioms rational_map_data_reduce_same

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
