import IPRADerivations.Algebra.DividedPowers.TablePairUniqueness
import IPRADerivations.Algebra.DividedPowers.TableVanishing

/-! # Uniqueness from a linear system on two differences

This covers nonlinear equations when subtracting two solutions
gives a homogeneous system on their differences. The coefficient
matrix may itself depend on the two solutions. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

private def difference (X Y : PTm n) :=
  jetAdd c.q c.F (succ c.N) X (jetScale c.q c.F (succ c.N) (pred c.q) Y)

omit [ModularCoefficients] in
private theorem difference_initial {X Y : PTm n}
    (hx : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F)
    (hy : Γ ⊢[PRAAx] entry Y zero ≐ coeffZero c.q c.F) :
    Γ ⊢[PRAAx] entry (difference c X Y) zero ≐ coeffZero c.q c.F := by
  have pos := Common.one_le_succ (Γ := Γ) c.N
  refine (jet_add_at _ _ _ _ _ _ pos).eqTrans ?_
  refine (sum_congr _ _ hx ?_).eqTrans (empty_add_empty _ _)
  exact (jet_scale_at _ _ _ _ _ _ pos).eqTrans
    ((scalar_right_congr _ _ _ hy).eqTrans (scalar_zero_vec _ _ _))

private theorem difference_value (X Y : PTm n) :
    ofTable c (difference c X Y) = ofTable c X - ofTable c Y := by
  have len := le_succ_self (Γ := Γ) c.N
  rw [difference,of_table_add_long c _ _ _ len,of_table_neg_long c _ _ len,sub_eq_add_neg]

private theorem difference_slope (X Y : PTm n) :
    slope c (difference c X Y) = slope c X - slope c Y := by
  rw [difference,slope_add c _ _ _ (le_refl _),slope_neg c _ _ (le_refl _),sub_eq_add_neg]

private theorem eq_of_difference_zero {X Y : PTm n}
    (h : ofTable (atLength c (succ c.N)) (difference c X Y) = 0) :
    ofTable (atLength c (succ c.N)) X = ofTable (atLength c (succ c.N)) Y := by
  unfold difference at h
  rw [of_table_add_long _ _ _ _ (le_refl _),of_table_neg_long _ _ _ (le_refl _)] at h
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h)

theorem table_same_slope {X Y : PTm n}
    (hx : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F)
    (hy : Γ ⊢[PRAAx] entry Y zero ≐ coeffZero c.q c.F)
    (eq : slope c X = slope c Y) :
    ofTable (atLength c (succ c.N)) X = ofTable (atLength c (succ c.N)) Y := by
  refine eq_of_difference_zero c (of_table_zero_of_slope c _ (difference_initial c hx hy) ?_)
  rw [difference_slope,eq,sub_self]

theorem table_difference_system {X Y V W : PTm n} (a b e f : Carrier c)
    (hx : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F)
    (hy : Γ ⊢[PRAAx] entry Y zero ≐ coeffZero c.q c.F)
    (hv : Γ ⊢[PRAAx] entry V zero ≐ coeffZero c.q c.F)
    (hw : Γ ⊢[PRAAx] entry W zero ≐ coeffZero c.q c.F)
    (u : slope c X - slope c Y = a * (ofTable c X - ofTable c Y) + b * (ofTable c V - ofTable c W))
    (v : slope c V - slope c W = e * (ofTable c X - ofTable c Y) + f * (ofTable c V - ofTable c W)) :
    let j := ofTable (atLength c (succ c.N))
    j X = j Y ∧ j V = j W := by
  have len := le_succ_self (Γ := Γ) c.N
  have pair := table_linear_pair_zero c (jetUnit c.q c.F c.R c.S (succ c.N))
    (difference c X Y) (difference c V W) a b e f
    (jet_unit_at_zero _ _ _ _ _ (Common.one_le_succ _))
    (difference_initial c hx hy) (difference_initial c hv hw)
    (by rw [of_table_unit_long c _ len,_root_.one_mul,difference_slope,difference_value,difference_value,u])
    (by rw [of_table_unit_long c _ len,_root_.one_mul,difference_slope,difference_value,difference_value,v])
  exact ⟨eq_of_difference_zero c pair.1,eq_of_difference_zero c pair.2⟩

#print axioms table_same_slope
#print axioms table_difference_system

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
