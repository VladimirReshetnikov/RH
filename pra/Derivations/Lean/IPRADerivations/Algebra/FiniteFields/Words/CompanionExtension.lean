import IPRADerivations.Algebra.FiniteFields.Words.CompanionSplitting
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRowSeparation

/-! # Extending a split invariant frame by one companion intertwiner

Given T M = M C, L M = I and T V = V B with B the companion,
either V factors through M by the intertwiner L V, or a bounded
search and a row orbit produce R with R M = 0 and R V = I.
No assumption on the old source matrix C is necessary. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H t l T C M L V u : PTm n}

def extensionSplitter (p d H t l T M L V : PTm n) :=
  companionSplitter p d H t T V (separator p t t d (residual p t l M L) V)

ipra_subst extensionSplitter [subst_companionSplitter,subst_separator,subst_residual]

theorem splitter_on_frame (h : Γ ⊢[PRAAx] valid p d H)
    (tm : Γ ⊢[PRAAx] mul p t t l T M ≐ mul p t l l M C)
    (tv : Γ ⊢[PRAAx] mul p t t d T V ≐ mul p t d d V (companionMatrix p d H))
    (hu : Γ ⊢[PRAAx] lt u (pw p t)) (a : Γ ⊢[PRAAx] pullRow p t l M u ≐ zero)
    (b : Γ ⊢[PRAAx] neg (pullRow p t d V u ≐ zero)) :
    let R := companionSplitter p d H t T V u
    Γ ⊢[PRAAx] (mul p d t l R M ≐ zero) ⋏ (mul p d t d R V ≐ unit p d) := by
  have hp := pos h
  refine .andI ((PackedRectangle.mul_assoc _ _ _ _ _ _ _ hp).eqTrans ((mul_eq _ _ _ _ (.eqRefl _)
    (krylov_mul_zero _ hp hu tm a)).eqTrans (PackedRectangle.mul_zero _ _ _ _ hp)))
    (normalizedOrbit_left_inverse hp (field_chart h) hu tv ?_)
  exact (mul_eq _ _ _ _ (inverseMatrix_at _ _ _ _) (scalarMatrix_at _ _ _ _)).eqTrans
    (matrix_left_inverse h (.andI (pullRow_lt _ _ _ _ hp) b))

theorem companion_extension (h : Γ ⊢[PRAAx] valid p d H)
    (hm : Γ ⊢[PRAAx] lt M (size p t l))
    (hl : Γ ⊢[PRAAx] mul p l t l L M ≐ unit p l)
    (tm : Γ ⊢[PRAAx] mul p t t l T M ≐ mul p t l l M C)
    (tv : Γ ⊢[PRAAx] mul p t t d T V ≐ mul p t d d V (companionMatrix p d H))
    (ne : Γ ⊢[PRAAx] neg (mul p t t d (residual p t l M L) V ≐ zero)) :
    let R := extensionSplitter p d H t l T M L V
    Γ ⊢[PRAAx] (mul p d t l R M ≐ zero) ⋏ (mul p d t d R V ≐ unit p d) := by
  have e := separator_spec (pos h) (residual_kills (base h) hm hl) ne
  exact splitter_on_frame h tm tv e.andE₁ e.andE₂.andE₁ e.andE₂.andE₂

theorem companion_alternatives (h : Γ ⊢[PRAAx] valid p d H)
    (hm : Γ ⊢[PRAAx] lt M (size p t l)) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (hl : Γ ⊢[PRAAx] mul p l t l L M ≐ unit p l)
    (tm : Γ ⊢[PRAAx] mul p t t l T M ≐ mul p t l l M C)
    (tv : Γ ⊢[PRAAx] mul p t t d T V ≐ mul p t d d V (companionMatrix p d H)) :
    let A := mul p l t d L V
    let R := extensionSplitter p d H t l T M L V
    Γ ⊢[PRAAx] ((mul p t l d M A ≐ V) ⋏ (mul p l l d C A ≐ mul p l d d A (companionMatrix p d H))) ⋎
      ((mul p d t l R M ≐ zero) ⋏ (mul p d t d R V ≐ unit p d)) := by
  dsimp only
  ipra_cases (eq_or_ne (mul p t t d (residual p t l M L) V) zero) as [hit,miss] with [h,hm,hv,hl,tm,tv]
  · have e := residual_factor (base h) hv hit
    exact .orI₁ (.andI e (factor_intertwines (base h) hl tm tv e))
  exact .orI₂ (companion_extension h hm hl tm tv miss)

#print axioms companion_extension
#print axioms companion_alternatives

end LeanProofs.IPRA.Algebra.FiniteFields
