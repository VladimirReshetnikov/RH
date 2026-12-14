import IPRADerivations.Algebra.DividedPowers.RationalMapExpressions
import IPRADerivations.Algebra.DividedPowers.TableDifferential

/-! # Differential equations for a rational change of variable

The unknowns X,V are the coordinates at speed μ. The two
identities involving A,B,C can be checked on the source alone.
They are preserved by restriction along with the motion equations. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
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

structure RationalMapData (a x v X V A B C : PTm n) (μ : Carrier c) : Prop where
  first : ofTable c B * slope c A - ofTable c A * slope c B = μ * ofTable c C * ofTable c v
  second : let t := ofTable c
    (t B * slope c C - 2 * t C * slope c B) * t v + t C * t B * K (t a) (t x) =
      μ * t B * (2 * t B ^ 2 + 6 * t A ^ 2 + t a ^ 2 * t A * t B)
  source : slope c v = K (ofTable c a) (ofTable c x)
  targetX : slope c X = μ * ofTable c V
  targetV : slope c V = μ * K (ofTable c a) (ofTable c X)

theorem rational_map_data_map {m : ℕ} {Δ : List (Fm PTm m)} (b : TableContext Δ)
    (f : Carrier c →+* Carrier b) (σ : PTm n → PTm m)
    (values : ∀ Y, f (ofTable c Y) = ofTable b (σ Y))
    (slopes : ∀ Y, f (slope c Y) = slope b (σ Y))
    {a x v X V A B C : PTm n} {μ : Carrier c} (h : RationalMapData c a x v X V A B C μ) :
    RationalMapData b (σ a) (σ x) (σ v) (σ X) (σ V) (σ A) (σ B) (σ C) (f μ) := by
  constructor
  · simpa only [map_sub, map_mul, values, slopes] using congrArg f h.first
  · simpa only [K, map_sub, map_mul, map_add, map_pow, map_ofNat, values, slopes] using congrArg f h.second
  · simpa only [K, map_add, map_mul, map_pow, map_ofNat, values, slopes] using congrArg f h.source
  · simpa only [map_mul, values, slopes] using congrArg f h.targetX
  · simpa only [K, map_add, map_mul, map_pow, map_ofNat, values, slopes] using congrArg f h.targetV

#print axioms rational_map_data_map

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
