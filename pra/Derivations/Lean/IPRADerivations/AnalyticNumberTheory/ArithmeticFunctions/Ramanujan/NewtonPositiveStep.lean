import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalBinomialEndpoints
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonProjectedAdjoint
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonScalarTransform

/-! # A positive scalar step for the projected Newton recurrence

The two endpoints combine to give the skew term plus the previous
row. Cancelling that row leaves one strictly positive contribution
and the nonnegative interior of the transform. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (add)
open RationalAlgebra (add_congr)
open RationalDivision (positive subst_positive)
open RationalOrderLaws (positive_congr)
open CyclicBinomial (coord subst_coord)
open CyclicRing (ofVector of_congr of_add of_times times subst_times coord_eq coord_right adjoint)
open Ramanujan (rationalProjector rationalProjector_fixed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m : PTm n}

theorem projected_fixed (Γ : List (Fm PTm n)) (N m : PTm n) :
    ofVector Γ N (rationalProjector N) * ofVector Γ N (projected N m) =
      ofVector Γ N (projected N m) :=
  of_congr Γ N (rationalProjector_fixed N (vector N m))

private theorem double_seed (m : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    ofVector Γ N (rationalAdd N (times N (projected N zero) (projected N m))
      (times N (projected N m) (projected N zero))) =
    ofVector Γ N (rationalAdd N (times N (skew N) (projected N m)) (projected N m)) := by
  have seed : ofVector Γ N (projected N zero) = q Γ N 0 := (q_eq Γ N 0).symm
  rw [of_add,of_add,of_times,of_times,of_times,seed,of_skew hn]
  have fixed := projected_fixed Γ N m
  rw [← seed_adjoint_sum hn,_root_.add_mul] at fixed
  rw [_root_.sub_mul,_root_.mul_comm (ofVector Γ N (projected N m)) (q Γ N 0)]
  refine Eq.trans ?_ (congrArg (fun z => q Γ N 0 * ofVector Γ N (projected N m) -
    adjoint hn (q Γ N 0) * ofVector Γ N (projected N m) + z) fixed)
  ring

theorem probe_boundary (m A : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] add (inst2 probeRow zero (probeData N m A)) (inst2 probeRow m (probeData N m A)) ≐
      add (coord N (times N A (skew N)) (projected N m) zero) (coord N A (projected N m) zero) := by
  have h1 := le_trans Common.one_le_two hn
  refine ipra_chain [add_congr (probe_at N m A zero) (probe_at N m A m), ?_]
  ipra_rw [monus_zero,monus_self] using [subst_coord,subst_times,subst_projected,subst_skew,
    RationalArithmetic.subst_add]
  refine ipra_chain [
    ← rational_coordinate_add_right (cyclicTensor N) N A _ _ zero,
    coord_right A (c := zero) h1 (double_seed m hn), rational_coordinate_add_right _ _ _ _ _ _,
    add_congr (coord_eq (c := zero) h1 ?_) (.eqRefl _)]
  rw [of_times,of_times,_root_.mul_assoc]

def test (N A X : PTm n) := positive (coord N A X zero)
ipra_subst test [subst_positive,subst_coord]

theorem positive_step (A : PTm n) (hn : Γ ⊢[PRAAx] le two N) (hm : Γ ⊢[PRAAx] le one m)
    (edge : Γ ⊢[PRAAx] test N (times N A (skew N)) (projected N m))
    (inside : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ le one (var 0) ⟶
      test (Syn.shift N) (times (Syn.shift N) (Syn.shift A)
        (projected (Syn.shift N) (monus (Syn.shift m) (var 0))))
        (projected (Syn.shift N) (var 0)))) :
    Γ ⊢[PRAAx] test N A (projected N (succ m)) := by
  refine RationalBinomial.transform_positive probeRow (probeData N m A) hm (probe_total m A hn)
    (probe_boundary m A hn) edge ?_
  ipra_enter [hi,hp] with [hn] using [subst_probeData]
  ipra_scope i _ _ shifting [N,m,A]
  exact positive_congr (probe_move m' A' i (le_trans Common.one_le_two hn)).eqSymm
    ((inside.allOpen.wk.wk.impE hi).impE hp)

#print axioms projected_fixed
#print axioms probe_boundary
#print axioms positive_step

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
