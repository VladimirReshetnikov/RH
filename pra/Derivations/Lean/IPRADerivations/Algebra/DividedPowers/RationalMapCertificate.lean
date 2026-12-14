import IPRADerivations.Algebra.DividedPowers.RationalMapMotion

/-! # Check the differential identities before multiplying by velocity

The certificate consists of two polynomial identities in x. The
chain rule for A, B and C supplies the derivatives along the
motion. The cubic relation eliminates the square of the velocity. -/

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

open RationalMap

def polynomialIdentities {R : Type*} [CommRing R] (a x z A B C Ax Bx Cx : R) : Prop :=
  B * Ax - A * Bx = z * C ∧
    (B * Cx - 2 * C * Bx) * H a x + C * B * K a x =
      z * B * (2 * B ^ 2 + 6 * A ^ 2 + a ^ 2 * A * B)

variable [ModularCoefficients] (c : TableContext Γ)

theorem map_identities_of_polynomial (a x y A B C : PTm n) (z Ax Bx Cx : Carrier c)
    (point : onCurve c a x y) (source : motion c a x y 1)
    (hA : slope c A = Ax * slope c x)
    (hB : slope c B = Bx * slope c x)
    (hC : slope c C = Cx * slope c x)
    (h : let t := ofTable c
         polynomialIdentities (t a) (t x) z (t A) (t B) (t C) Ax Bx Cx) :
    mapIdentities c a x y A B C z := by
  unfold mapIdentities
  dsimp only
  rw [hA, hB, hC, source.1, _root_.one_mul]
  exact ⟨certificate_X _ _ _ _ _ _ _ h.1, certificate_V _ _ _ _ _ _ _ _ _ h.2
    (velocity_sq _ _ _ point)⟩

#print axioms map_identities_of_polynomial

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
