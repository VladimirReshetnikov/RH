import IPRADerivations.Algebra.DividedPowers.TableInitial
import IPRADerivations.Algebra.DividedPowers.EulerExpressions

/-! # The two Euler errors start at zero

The coefficient a is arbitrary. Every summand of a numerator
contains at least one factor with vanishing constant term. -/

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

open Euler

theorem x_error_initial (q F R S M a x y z w X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hM : Γ ⊢[PRAAx] le one M)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero q F) (hy : Γ ⊢[PRAAx] entry y zero ≐ coeffZero q F)
    (hz : Γ ⊢[PRAAx] entry z zero ≐ coeffZero q F) (hX : Γ ⊢[PRAAx] entry X zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry (tableEval q F R S M (xError a x y z w X)) zero ≐ coeffZero q F := by
  refine table_eval_initial _ _ _ _ _ _ hq hF hM ?_
  exact ⟨Or.inr hX, ⟨⟨Or.inr ⟨hx, hz⟩, Or.inr (Or.inl hy)⟩,
    Or.inr ⟨Or.inl hx, Or.inl hy⟩⟩, Or.inr (Or.inl hx)⟩

theorem y_error_initial (q F R S M a x y z w Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hM : Γ ⊢[PRAAx] le one M)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero q F) (hy : Γ ⊢[PRAAx] entry y zero ≐ coeffZero q F)
    (hw : Γ ⊢[PRAAx] entry w zero ≐ coeffZero q F) (hY : Γ ⊢[PRAAx] entry Y zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry (tableEval q F R S M (yError a x y z w Y)) zero ≐ coeffZero q F := by
  refine table_eval_initial _ _ _ _ _ _ hq hF hM ?_
  exact ⟨Or.inr hY, Or.inr ⟨Or.inr ⟨hy, hw⟩, Or.inr (Or.inl hy)⟩,
    Or.inr ⟨⟨Or.inl hx, Or.inr hy⟩, Or.inr (Or.inl hx)⟩⟩

#print axioms x_error_initial
#print axioms y_error_initial

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
