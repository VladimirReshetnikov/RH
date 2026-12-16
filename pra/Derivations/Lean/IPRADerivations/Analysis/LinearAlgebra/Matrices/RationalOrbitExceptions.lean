import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitPrograms
import IPRADerivations.Combinatorics.WeightedTests.SpreadImageProduct

/-! # The residual sum vanishes termwise on the image of two tables and an index -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests
open LeanProofs.IPRA.Foundations.FiniteSetExponential (code)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerAbsorption (remainder)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (restrict restrict_at)
open Slots (radix firstVacant space state)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem off_image (C E U F a e W : PTm 2) {L : PTm 2}
    (G H A m s b y K w k ρ f d z x u v t : PTm n) {q r N g B j : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] le one r)
    (hj : Γ ⊢[PRAAx] lt j B) (hg : Γ ⊢[PRAAx] lt g N)
    (h : Γ ⊢[PRAAx] inst2 L (code a f q u) (pairT (code e f r v) (pairT j x)) ≐ g) :
    let S := programs C E U F (Listing.image L) G H A N m s b y K w k q ρ f d z
      (pw (q*r) f*B) (Listing.box (pw r f) B x)
    Γ ⊢[PRAAx] inst2 (restrict W (remainder S.scalar)) g (pairT t S.testArg) ≐ zero := by
  intro S
  let M := pw q ρ
  let i := S.selected U G H A N m s b y
  have mark : Γ ⊢[PRAAx] inst2 S.scalar g S.testArg ≐ one :=
    (Listing.marked_at (Listing.image L) g (firstVacant (radix M) f i)
      M (state q d M (space q d z)) q ρ _).eqTrans (Listing.hit_of_tables a e f u v x hq hr hj hg h)
  refine (restrict_at W (remainder S.scalar) g t S.testArg).eqTrans ?_
  rw [show inst2 (remainder S.scalar) g S.testArg = monus one (inst2 S.scalar g S.testArg) by
    simp [inst2,remainder]]
  ipra_rw [mark,monus_self,zero_mul]

#print axioms off_image

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
