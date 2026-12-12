import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLayoutValue

/-! For the computed extension, the remaining character identity
in the support restriction is Fourier inversion. The indexing,
support values and vanishing terms follow from the digit layout. -/

set_option autoImplicit false
set_option maxHeartbeats 245000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadClassMass (unitPhase subst_unitPhase)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem affine_member (p N s : PTm n) {a b : PTm n} (e : Γ ⊢[PRAAx] a ≐ b)
    (h : Γ ⊢[PRAAx] belongs p N s (affine p N s b)) : Γ ⊢[PRAAx] belongs p N s (affine p N s a) := by
  ipra_rw [e] using [subst_belongs,subst_affine]
  exact h

theorem listed_value (D : PTm 3) (E : PTm 2) (p N s m B z d i : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (t : Γ ⊢[PRAAx] triangular D N s m z)
    (h : Γ ⊢[PRAAx] addresses D E N s m z) (hi : Γ ⊢[PRAAx] lt i (pw p m)) :
    let x := payload p N s m B z
    let a := inst2 (matrixCode D) i x
    let u := inst2 (formCode D) i x
    Γ ⊢[PRAAx] belongs p N s (affine p N s a) ⋏ lt u p ⋏
      inst2 (extension D E) (affineRank p N s a) (pairT d (layoutData p N s m B z)) ≐ unitPhase p zero u := by
  intro x a u
  refine .andI ?_ (.andI ?_ ?_)
  · exact affine_member p N s (matrix_code D p N s m B z i) (layout_belongs D p N s m z i f t hi)
  · exact lt_congr (form_code D p N s m B z i).eqSymm (.eqRefl _) (pair_lt p N s B _ f.andE₁)
  · have e := index_at (Γ := Γ) (matrixCode D) p N s x i
    exact (congrInst2 _ e.eqSymm (.eqRefl _)).eqTrans (extension_on D E p N s m B z d i f t h hi)

theorem layout_values (D : PTm 3) (E : PTm 2) (p N s m B z d : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (t : Γ ⊢[PRAAx] triangular D N s m z)
    (h : Γ ⊢[PRAAx] addresses D E N s m z) :
    Γ ⊢[PRAAx] values (matrixCode D) (formCode D) (extension D E) p N s (pw p m)
      (payload p N s m B z) (pairT d (layoutData p N s m B z)) := by
  unfold values
  ipra_enter [hi] with [f,t,h] using [subst_field,subst_triangular,subst_addresses,
    subst_payload,subst_layoutData,subst_belongs,subst_affine,subst_affineRank,subst_unitPhase]
  exact listed_value _ _ _ _ _ _ _ _ _ _ f t h hi

theorem layout_restrictions (D : PTm 3) (E X : PTm 2) (p N s m B z H d : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (t : Γ ⊢[PRAAx] triangular D N s m z)
    (h : Γ ⊢[PRAAx] addresses D E N s m z) :
    let x := payload p N s m B z
    let y := pairT d (layoutData p N s m B z)
    (Γ ⊢[PRAAx] inversion X (extension D E) p N s H x y) →
    (Γ ⊢[PRAAx] restrictions (matrixCode D) (formCode D) X (extension D E) (reverseIndex D E)
      p N s (pw p m) H x y) := by
  intro x y inv
  exact .andI (layout_slots _ _ _ _ _ _ _ _ f t h) (.andI (extension_off _ _ _ _ _ _ _ _ _)
    (.andI (layout_values _ _ _ _ _ _ _ _ _ f t h) inv))

#print axioms layout_values
#print axioms layout_restrictions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
