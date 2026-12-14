import IPRADerivations.Algebra.DividedPowers.TableRescale
import IPRADerivations.Algebra.DividedPowers.TableRescaleDerivative
import IPRADerivations.Algebra.DividedPowers.EulerTableStep

/-! # Rescaling a solution of the translated differential equations

Both coordinates are rescaled by z. The same cubic holds and
the speed changes from one to the constant series with value z. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients] (c : TableContext Γ) (z : PTm n)

theorem slope_rescale (A : PTm n) :
    slope c (jetRescale c.q c.F c.R c.S (succ c.N) z A) =
      ofTable c (jetConst c.q c.F c.N z) * rescaleHom c z (slope c A) := by
  refine (of_table_congr c (table_diff_rescale _ _ _ _ _ _ _ c.hq c.hF c.hR)).trans ?_
  rw [of_table_act, slope, rescale_table]

theorem on_curve_rescale {a x y : PTm n} (p : onCurve c (jetConst c.q c.F (succ c.N) a) x y) :
    let D := jetRescale c.q c.F c.R c.S (succ c.N) z
    onCurve c (jetConst c.q c.F (succ c.N) a) (D x) (D y) := by
  unfold onCurve at p ⊢
  have h := congrArg (rescaleHom c z) p
  simp only [map_add, map_mul, map_pow, rescale_const c z _ a (le_of_lt (le_refl _)),
    rescale_table_succ c z x, rescale_table_succ c z y] at h
  exact h

theorem motion_rescale {a x y : PTm n} (v : motion c (jetConst c.q c.F (succ c.N) a) x y 1) :
    let D := jetRescale c.q c.F c.R c.S (succ c.N) z
    motion c (jetConst c.q c.F (succ c.N) a) (D x) (D y) (ofTable c (jetConst c.q c.F c.N z)) := by
  constructor
  · rw [slope_rescale, v.1, _root_.one_mul, map_add, map_mul, map_ofNat, map_mul,
      rescale_const c z _ a (le_of_lt (le_refl _)), rescale_table_succ, rescale_table_succ]
  · rw [slope_rescale, v.2, _root_.one_mul, map_sub, map_add, map_one, map_mul, map_ofNat, map_pow,
      map_mul, rescale_const c z _ a (le_of_lt (le_refl _)), rescale_table_succ, rescale_table_succ]

#print axioms slope_rescale
#print axioms on_curve_rescale
#print axioms motion_rescale

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
