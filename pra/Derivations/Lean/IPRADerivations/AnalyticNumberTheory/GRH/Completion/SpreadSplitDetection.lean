import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitReconstruct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitPerpendicular

/-! Identify the annihilator with the indexed support by
reconstruction. This derives the second geometric condition
from the two directions of the address correspondence. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadKrylov (below)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem restore_tuple (D : PTm 3) (E : PTm 2) (p N s m u a : PTm n)
    (f : Γ ⊢[PRAAx] field p N) (ha : Γ ⊢[PRAAx] lt a (volume p N s)) :
    let z := shapeData N s m u
    (Γ ⊢[PRAAx] returnsEntries D E N s m z) →
    (Γ ⊢[PRAAx] annihilates (complement D) p N s (capacity N s) a z) →
    (Γ ⊢[PRAAx] reconstruct D E p N s m a z ≐ a) := by
  intro z back h
  have hp := f.andE₁
  have hn := f.andE₂.andE₁
  refine columns_ext _ _ _ _ _ hp hn (layout_lt _ _ _ _ _ _ hp hn) ha ?_
  unfold columnsAgree
  unfold z at back h ⊢
  ipra_enter [hl] with [hp,h,back] using [subst_reconstruct,subst_shapeData,subst_capacity,subst_annihilates,subst_returnsEntries]
  ipra_specialize back at (var 0) as row with [hl] using [returnsEntries,subst_returnsPlace]
  ipra_enter [hj] with [hp,h,hl,row] using [subst_column,subst_reconstruct,subst_shapeData,
    subst_capacity,subst_annihilates,subst_returnsPlace]
  ipra_specialize row at (var 0) as addr with [hj] using [returnsPlace,subst_returnsColumn]
  exact restore_column D E _ _ _ _ _ _ _ _ hp hl hj addr h

theorem complement_detects (D : PTm 3) (E : PTm 2) (p N s m u : PTm n) (f : Γ ⊢[PRAAx] field p N) :
    let z := shapeData N s m u
    (Γ ⊢[PRAAx] addresses D E N s m z) →
    (Γ ⊢[PRAAx] returnsEntries D E N s m z) →
    (Γ ⊢[PRAAx] detectsOutside D (complement D) E p N s m (capacity N s) z) := by
  intro z addr back
  unfold z at addr back ⊢
  unfold detectsOutside
  ipra_enter [ha,h] with [f,addr,back] using [subst_field,subst_addresses,subst_returnsEntries,
    subst_lookupAt,subst_capacity,subst_shapeData,subst_annihilates,subst_volume]
  ipra_scope a sh Δ shifting [p,N,s,m,u]
  let z := shapeData N' s' m' u'
  let i := unpack E p' N' m' z a
  have hi : Δ ⊢[PRAAx] lt i (pw p' m') := below _ _ _ _ f.andE₁
  have e := restore_tuple D E _ _ _ _ _ _ f ha back h
  have r := locate_image D E p' N' s' m' z i f.andE₁ addr hi
  change Δ ⊢[PRAAx] lookupAt D E p' N' s' m' (reconstruct D E p' N' s' m' a z) z ≐ i at r
  ipra_rw [e] at r using [subst_lookupAt]
  exact lt_congr r.eqSymm (.eqRefl _) hi

theorem complement_inversion (D : PTm 3) (E : PTm 2) (p N s m u B d : PTm n) (f : Γ ⊢[PRAAx] field p N) :
    let z := shapeData N s m u
    (Γ ⊢[PRAAx] addresses D E N s m z) →
    (Γ ⊢[PRAAx] returnsEntries D E N s m z) →
    (Γ ⊢[PRAAx] inversion (dualCode (complement D)) (extension D E) p N s (pw p (capacity N s))
      (payload p N s m B z) (pairT d (layoutData p N s m B z))) := by
  intro z addr back
  exact dual_inversion _ _ _ _ _ _ _ _ _ _ _ f (complement_perpendicular D p N s m u f)
    (complement_detects D E p N s m u f addr back)

#print axioms restore_tuple
#print axioms complement_detects
#print axioms complement_inversion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
