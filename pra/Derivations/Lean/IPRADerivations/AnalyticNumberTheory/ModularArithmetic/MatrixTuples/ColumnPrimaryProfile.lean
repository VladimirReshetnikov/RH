import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimary

/-! # Intertwiner profile of the primary weight

On its support the multiplicity runs from one to r. The standard
direct sum has multiplicity exactly r. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid base pos)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (survivors subst_survivors groupWord subst_groupWord groupRank)
open LeanProofs.IPRA.Algebra.FiniteFields
  (companionMatrix subst_companionMatrix homCount_dimension primarySupport_cases primary_off primary_on
   primary_dimension homDimension_bound subst_primaryValue primary_copies)
open LeanProofs.IPRA.Combinatorics.FrameMoments (profile profileAt subst_profileAt alternatingProduct)
open PackedRectangle (subst_homCount copies copies_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H r : PTm n}

theorem primary_homProfile (r : PTm n) (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] homProfile primary primaryHeight p d H r H := by
  unfold homProfile
  ipra_enter [_hg] with [h] using [subst_valid,subst_standardInputs,subst_survivors,ZT.subst_eq,
    ZT.subst_ofNat,ZB.subst_val,subst_inst2,subst_homCount,subst_code,subst_groupWord,subst_companionMatrix]
  refine .orI₂ ?_
  unfold standardInputs
  exact (homCount_dimension _ _ h).eqTrans (congrAp2 powF (primaryHeight_at _ _ _ _ _ _).eqSymm (.eqRefl _))

theorem primary_profile_at (S a : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] profileAt (pw p d) r (inst2 primaryHeight a (inputs p (d*r) d S H))
      (primary.val a (inputs p (d*r) d S H)) := by
  ipra_rw [primaryHeight_at] using [subst_profileAt]
  have hf := companion_field h hr
  have ht := code_lt (groupWord p (d*r) one a) hf.andE₁ hf.andE₂.andE₁
  have hw := primary_at (Γ := Γ) p (d*r) d S H a
  ipra_cases (primarySupport_cases p (d*r) (d*r) d H (packedWord p (d*r) a)) as [off,on] with [h,hf,ht,hw]
  · exact .orI₁ (ZT.derive ((ZT.toZ_eq hw).trans (ZT.toZ_eq (primary_off off))))
  exact .orI₂ (.andI (primary_dimension h hf.andE₂.andE₁ (le_refl _) ht on)
    (.andI (Common.mul_cancel_le h.andE₂.andE₁ (homDimension_bound _ _ h))
      (ZT.derive ((ZT.toZ_eq hw).trans (ZT.toZ_eq (primary_on on))))))

theorem primary_profile (h : Γ ⊢[PRAAx] valid p d H) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] profile primary primaryHeight (pw p d) r (survivors p (d*r) one)
      (standardInputs p d H r H) := by
  unfold profile
  ipra_enter [_hg] with [h,hr] using [subst_valid,subst_standardInputs,subst_survivors,subst_profileAt,
    ZB.subst_val,subst_inst2]
  exact primary_profile_at _ _ h hr

theorem primary_top (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero)) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] ZT.eq
      (primary.val (groupRank p (d*r) one (standard p d H r)) (standardInputs p d H r H))
      (alternatingProduct (pw p d) (pred r)) := by
  have hf := companion_field h hr
  have a := primary_rank d (standard p d H r) H hf (standard_belongs h hn hr)
  have e : Γ ⊢[PRAAx] code p (d*r) (standard p d H r) ≐ copies p d r (companionMatrix p d H) :=
    code_matrix (base h) hf.andE₂.andE₁ (copies_lt _ _ _ (pos h))
  ipra_rw [e] at a using [ZT.subst_eq,subst_primaryValue]
  exact ZT.derive ((ZT.toZ_eq a).trans (ZT.toZ_eq (primary_copies _ h)))

#print axioms primary_homProfile
#print axioms primary_profile
#print axioms primary_top

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
