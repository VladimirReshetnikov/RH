import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOutputGroups
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActiveRectangle

/-! # Contributing pairs for a single output

Both the terms and their labels can vary with the output index.
The same underlying pair test covers a square and a signed cross term. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply subst_multiply)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalMetricTraceInequalities (hsNormSq subst_hsNormSq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag X L R W : PTm 2} {H s N K J a b z x y r i j : PTm n}

theorem square_pairs (h : Γ ⊢[PRAAx] activePairs false tag X L R W H H s N J a b
    (pairT i z) (pairT i x) y r j) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r) (hsNormSq H H
      (inst2 (byOutput tag X) j (pairT i (groupData N s z x))) s s)) (natCode (ap2 (sumF W) J y)) := by
  ipra_rw [byOutput_at] using [subst_rationalLE,subst_multiply,subst_hsNormSq]
  have e := active_rectangle h
  simp only [factor,Bool.false_eq_true,↓reduceIte] at e
  exact grouped_square e

theorem signed_pairs (cover : Γ ⊢[PRAAx] covers tag N K (pairT i z))
    (h : Γ ⊢[PRAAx] activePairs true tag X L R W H H s N J a b
      (pairT i z) (pairT i x) y r j) :
    let F := byOutput tag X
    let v := groupData N s z x
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r)
      (crossValue H H (inst2 (pieceSum F) i (sumData s K v)) (inst2 F j (pairT i v)) s j))
        (natCode (ap2 (sumF W) J y)) := by
  intro F v
  unfold F v
  ipra_rw [total_at,byOutput_at] using [subst_rationalLE,subst_multiply,subst_crossValue]
  have e := active_rectangle h
  simp only [factor,↓reduceIte] at e
  exact grouped_signed cover e

#print axioms square_pairs
#print axioms signed_pairs

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
