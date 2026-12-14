import IPRADerivations.Algebra.DividedPowers.RationalMapInduction
import IPRADerivations.Algebra.DividedPowers.RationalVelocity

/-! # Rational map identities for two motions

Only the source and the rational functions appear in the two
differential identities. A second motion with the specified speed
then agrees with the rational image through the final row. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open RationalMap

variable [ModularCoefficients] (c : TableContext Γ)

def mapIdentities (a x y A B C : PTm n) (μ : Carrier c) : Prop :=
  let t := ofTable c
  let v := 2 * t y + t a * t x
  t B * slope c A - t A * slope c B = μ * t C * v ∧
    (t B * slope c C - 2 * t C * slope c B) * v + t C * t B * K (t a) (t x) =
      μ * t B * (2 * t B ^ 2 + 6 * t A ^ 2 + t a ^ 2 * t A * t B)

theorem rational_map_motion (a x y X Y A B C : PTm n) (μ : Carrier c)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F)
    (hy : Γ ⊢[PRAAx] entry y zero ≐ coeffZero c.q c.F)
    (hX : Γ ⊢[PRAAx] entry X zero ≐ coeffZero c.q c.F)
    (hY : Γ ⊢[PRAAx] entry Y zero ≐ coeffZero c.q c.F)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (ha : slope c a = 0) (source : motion c a x y 1) (target : motion c a X Y μ)
    (ids : mapIdentities c a x y A B C μ) :
    let t := ofTable (atLength c (succ c.N))
    let v := velocity c.q c.F c.R c.S (succ c.N) a
    t B * t X = t A ∧ t B ^ 2 * t (v X Y) = t C * t (v x y) := by
  let M := succ c.N
  let v := velocity c.q c.F c.R c.S M a
  have data : RationalMapData c a x (v x y) X (v X Y) A B C μ := by
    have bound : Γ ⊢[PRAAx] le c.N M := le_of_lt (le_refl _)
    have hv := of_table_velocity c M a x y bound
    refine ⟨?_, ?_, ?_, slope_x_velocity c M a X Y μ bound target,
      slope_velocity c M a X Y μ (le_refl _) ha target⟩
    · rw [hv]
      exact ids.1
    · dsimp only
      rw [hv]
      exact ids.2
    · rw [slope_velocity c M a x y 1 (le_refl _) ha source, _root_.one_mul]
  have pos := Common.one_le_succ (Γ := Γ) c.N
  obtain ⟨ex, ev⟩ := rational_map_errors_zero c a x (v x y) X (v X Y) A B C μ
    (velocity_initial _ _ _ _ _ _ _ _ pos hx hy) hX
    (velocity_initial _ _ _ _ _ _ _ _ pos hX hY) hA hB data
  rw [of_table_eval _ _ _ (le_refl _), value_xError, sub_eq_zero] at ex
  rw [of_table_eval _ _ _ (le_refl _), value_vError, sub_eq_zero] at ev
  exact ⟨ex, ev⟩

#print axioms rational_map_motion

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
