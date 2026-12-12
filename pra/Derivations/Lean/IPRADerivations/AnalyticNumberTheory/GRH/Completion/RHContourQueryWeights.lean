import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRowBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQuery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShortCosts

/-! Pay the signed rows on the fixed vertex grid. Only a linear
factor in the cutoff is needed, which fits the existing quadratic
budget. Increasing the extra precision leaves the bound unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryWeights

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (reciprocal)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderMellinDirichletPrefix (panels)
open RHContourMellinDomination (weights)
open RHContourMellinSlacks (slacks weights_of_slacks)
open RHContourMellinWindow (data)
open RHContourQuery (base fixed lift lifted)
open RHContourRealShares (shares rows comparisons natural_factor)
open RHContourRowBound (constant all_rows_of_bounds amount big)
open RHContourShortCosts (weight)
open RHContourShortCutoff (bits)
open RHContourShortGrid (cutoff grid read)
open RationalGaussianEmbedding (axis)
open SignedGammaWindowSelection.Grid (scalarAt)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def allowance (U H l : PTm n) := amount U H*pw (unit l) one

def radius (K κ l : PTm n) := allowance (RHContourRowBound.size K) (RHContourRowBound.size κ) l

theorem fits_of_bounds (U H l C : PTm n) (hc : Γ ⊢[PRAAx] le (amount U H) C) :
    Γ ⊢[PRAAx] le (allowance U H l) (weight C l) := by
  apply Common.mul_le_mul hc
  exact le_congr ((Common.mul_one_right _).eqTrans (Common.pw_one _).eqSymm) (.eqRefl _)
    (mul_le_mul_left (unit l) (unit_positive l))

theorem fits (K κ l C : PTm n) (hc : Γ ⊢[PRAAx] le (constant K κ) C) :
    Γ ⊢[PRAAx] le (radius K κ l) (weight C l) :=
  fits_of_bounds _ _ l C hc

private theorem source (q d b r e : PTm 1) (x T : PTm n) :
    let g := grid q d b r e
    (Γ ⊢[PRAAx] scalarAt g.source.cutoff x ≐ T) →
    (Γ ⊢[PRAAx] le one (scalarAt g.source.mesh x) ⋏
      le (scalarAt g.source.mesh x*pw two (two*(two*T))) (scalarAt g.source.horizon x) ⋏
      (scalarAt g.offset x ≐ zero)) := by
  intro g hT
  have observed := read (Γ := Γ) q d b r e x
  ipra_rcases observed as ⟨offset,_,_,cut,mesh,hor⟩
  have matchT := hT.eqSymm.eqTrans cut
  refine .andI (le_congr (.eqRefl _) mesh.eqSymm (Common.one_le_mul _ _ (by ipra_pos) (unit_positive _)))
    (.andI ?_ offset)
  exact le_congr (congrMul mesh (congrAp2 powF (congrMul (.eqRefl two)
    (congrMul (.eqRefl two) matchT)) (.eqRefl two))).eqSymm hor.eqSymm (le_refl _)

variable (q d b r e : PTm 1)

theorem signed_of_bounds (x p C E K κ f U H : PTm n)
    (hU : Γ ⊢[PRAAx] bounded K U one) (hH : Γ ⊢[PRAAx] bounded κ H one)
    (hE : Γ ⊢[PRAAx] le one E)
    (hf : Γ ⊢[PRAAx] bounded (reciprocal f) one one) :
    let g := fixed q d b r e
    let l := bits (scalarAt q x) (scalarAt b x) (scalarAt r x)
    Γ ⊢[PRAAx] rows g (panels g (pw (unit l) one) (base x)) (base x) p C E K κ f (allowance U H l) := by
  intro g l
  have cut : g.source.cutoff = lift (cutoff q b r) := by
    simp [g,fixed,grid,RHContourShortGrid.source,lift,scalarAt]
  have ht : Γ ⊢[PRAAx] scalarAt g.source.cutoff (base x) ≐ pw (unit l) one := by
    rw [cut]
    have t := lifted (Γ := Γ) (cutoff q b r) x zero zero
    simp only [scalarAt,RHContourShortGrid.subst_cutoff] at t
    exact t
  have check := source (lift q) (lift d) (lift b) (lift r) (lift e) (base x) _ ht
  ipra_rcases check as ⟨hm,height,offset⟩
  exact all_rows_of_bounds g _ _ _ _ _ _ _ _ U H hU hH
    (le_congr (.eqRefl _) (Common.pw_one _).eqSymm (unit_positive _))
    hE hf hm height offset

theorem certified_of_bounds (x p C E K κ j U H : PTm n)
    (hU : Γ ⊢[PRAAx] bounded K U one) (hH : Γ ⊢[PRAAx] bounded κ H one)
    (hE : Γ ⊢[PRAAx] le one E)
    (hK : Γ ⊢[PRAAx] axis K) (hκ : Γ ⊢[PRAAx] axis κ) :
    let g := fixed q d b r e
    let l := bits (scalarAt q x) (scalarAt b x) (scalarAt r x)
    let N := panels g (pw (unit l) one) (base x)
    let f := naturalPoint (succ j)
    let y := data (base x) p C E K κ f
    let W := allowance U H l
    Γ ⊢[PRAAx] slacks g (shares g) N (base x) p C E K κ f W y ⋏
      weights g (shares g) N (base x) p C E K κ f W y := by
  intro g l N f y W
  have h := comparisons g N (base x) p C E K κ f W hK hκ (natural_factor j)
    (signed_of_bounds q d b r e x p C E K κ f U H hU hH hE (FarRightLinks.natural_reciprocal_bound j))
  exact .andI h (weights_of_slacks _ _ _ _ _ _ _ _ _ _ _ _ h)

theorem signed (x p C E K κ f : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hf : Γ ⊢[PRAAx] bounded (reciprocal f) one one) :
    let g := fixed q d b r e
    let l := bits (scalarAt q x) (scalarAt b x) (scalarAt r x)
    Γ ⊢[PRAAx] rows g (panels g (pw (unit l) one) (base x)) (base x) p C E K κ f (radius K κ l) :=
  signed_of_bounds q d b r e x p C E K κ f _ _ (big K) (big κ) hE hf

theorem certified (x p C E K κ j : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hK : Γ ⊢[PRAAx] axis K) (hκ : Γ ⊢[PRAAx] axis κ) :
    let g := fixed q d b r e
    let l := bits (scalarAt q x) (scalarAt b x) (scalarAt r x)
    let N := panels g (pw (unit l) one) (base x)
    let f := naturalPoint (succ j)
    let y := data (base x) p C E K κ f
    let W := radius K κ l
    Γ ⊢[PRAAx] slacks g (shares g) N (base x) p C E K κ f W y ⋏
      weights g (shares g) N (base x) p C E K κ f W y :=
  certified_of_bounds q d b r e x p C E K κ j _ _ (big K) (big κ) hE hK hκ

#print axioms certified_of_bounds
#print axioms fits
#print axioms certified

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryWeights
