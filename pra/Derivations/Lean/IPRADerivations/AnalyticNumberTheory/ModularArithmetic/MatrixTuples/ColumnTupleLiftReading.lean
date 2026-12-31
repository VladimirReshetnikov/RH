import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueSlots

/-! # Reading a tuple through a matrix representative

Keep the integrality of both the row and the representative with
the intertwining relation. These are the hypotheses needed to
multiply congruences and to compare actions on the same row. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (localPack subst_localPack)
open RationalDoubleCoset (traceBasis slotReads)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalMatrixValuation (intertwinesAt subst_intertwinesAt)
open RationalSplitColumn (readRow subst_readRow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S : PTm 2} {p E a C m h f s t j L B : PTm n}

def codedAction (p m h L B t j : PTm n) :=
  integralRect p L one h ⋏ integralRect p B (m*h) (m*h) ⋏
    intertwinesAt p one (readRow m h L) (slotMatrix p m t j) B m (m*h) ⋏
    localPack p one m m (slotMatrix p m t j) ≐ slotWord p m t j

ipra_subst codedAction [subst_integralRect,subst_intertwinesAt,subst_readRow,subst_localPack,
  subst_slotMatrix,subst_slotWord]

theorem tuple_read_at (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (room : Γ ⊢[PRAAx] lt (two*m+one) p) (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (u : Γ ⊢[PRAAx] Tuple.valid p m f t) (q : Γ ⊢[PRAAx] projectors S p E a C h f s)
    (r : Γ ⊢[PRAAx] integralRect p L one h ⋏ slotReads S p E C h f s L j)
    (hj : Γ ⊢[PRAAx] lt j f) (e : Γ ⊢[PRAAx] B ≐ tupleLift S p E C m h f s t) :
    Γ ⊢[PRAAx] codedAction p m h L B t j := by
  ipra_rw [e] using [subst_codedAction]
  exact .andI r.andE₁ (.andI (tuple_isometry hp hm room b u q).andE₂
    (tuple_read hp hm room b u q r.andE₂ hj))

#print axioms subst_codedAction
#print axioms tuple_read_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
