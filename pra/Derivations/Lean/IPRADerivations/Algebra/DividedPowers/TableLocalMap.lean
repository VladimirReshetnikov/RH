import IPRADerivations.Algebra.DividedPowers.TableShift
import IPRADerivations.Algebra.DividedPowers.TableRestriction

/-! # The map from the original tables to a bounded induction step

First shift all parameters into the new context. Then retain the
entries below the current index. -/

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

variable [ModularCoefficients] (c : TableContext Γ) (φ ψ : Fm PTm (n+1)) (i : PTm (n+1))
  (hi : φ :: ψ :: Γ.map Fm.shift ⊢[PRAAx] le i (shifted c φ ψ).N)

def stepMap : Carrier c →+* Carrier (atLength (shifted c φ ψ) i) :=
  (restrict _ _ hi).comp (shiftHom c φ ψ)

theorem step_map_table (X : PTm n) :
    stepMap c φ ψ i hi (ofTable c X) = ofTable (atLength (shifted c φ ψ) i) (Syn.shift X) := rfl

theorem step_map_slope (X : PTm n) :
    stepMap c φ ψ i hi (slope c X) = slope (atLength (shifted c φ ψ) i) (Syn.shift X) :=
  (congrArg (restrict _ _ hi) (shift_slope c φ ψ X)).trans (restrict_slope _ _ hi _)

#print axioms step_map_table
#print axioms step_map_slope

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
