import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFrameCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCompanionNorm
import IPRADerivations.Algebra.FiniteFields.Words.CompanionFrameCount

/-! # Independent-prefix moments from the size of the intertwiner space

One exponent per matrix on the support determines all the required
frame counts, even when the frame length exceeds that exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (survivors subst_survivors groupWord subst_groupWord groupRank)
open LeanProofs.IPRA.Algebra.FiniteFields (companionMatrix subst_companionMatrix companion_frame_count)
open LeanProofs.IPRA.Combinatorics.FrameMoments (profile alternatingProduct subst_frames)
open LeanProofs.IPRA.Foundations.SignedGram (square)
open PackedRectangle (homCount subst_homCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d H r z : PTm n} {f : ZB} {t U R : PTm 2}

def homProfile (f : ZB) (t : PTm 2) (p d H r z : PTm n) :=
  let x := standardInputs (Syn.shift p) (Syn.shift d) (Syn.shift H) (Syn.shift r) (Syn.shift z)
  let m := Syn.shift d * Syn.shift r
  Fm.all (lt (var 0) (survivors (Syn.shift p) m one) ⟶
    ZT.eq (f.val (var 0) x) (ZT.ofNat zero) ⋎
    homCount (Syn.shift p) m (Syn.shift d) (code (Syn.shift p) m (groupWord (Syn.shift p) m one (var 0)))
      (companionMatrix (Syn.shift p) (Syn.shift d) (Syn.shift H)) ≐
      pw (pw (Syn.shift p) (Syn.shift d)) (inst2 t (var 0) x))

ipra_subst homProfile [Syn.shift_subst,Syn.subst_shift,subst_standardInputs,subst_survivors,ZT.subst_eq,
  ZT.subst_ofNat,ZB.subst_val,subst_inst2,subst_homCount,subst_code,subst_groupWord,subst_companionMatrix]

theorem homProfile_at {a : PTm n} (ha : Γ ⊢[PRAAx] homProfile f t p d H r z)
    (hg : Γ ⊢[PRAAx] lt a (survivors p (d*r) one)) :
    Γ ⊢[PRAAx] ZT.eq (f.val a (standardInputs p d H r z)) (ZT.ofNat zero) ⋎
      homCount p (d*r) d (code p (d*r) (groupWord p (d*r) one a)) (companionMatrix p d H) ≐
        pw (pw p d) (inst2 t a (standardInputs p d H r z)) := by
  unfold homProfile at ha
  ipra_elim ha at a with [hg] using [subst_standardInputs,subst_survivors,ZT.subst_eq,
    ZT.subst_ofNat,ZB.subst_val,subst_inst2,subst_homCount,subst_code,subst_groupWord,subst_companionMatrix]

theorem frames_of_profile (h : Γ ⊢[PRAAx] valid p d H) (hr : Γ ⊢[PRAAx] le one r)
    (ha : Γ ⊢[PRAAx] homProfile f t p d H r z) :
    Γ ⊢[PRAAx] frameCounts f t p d r (standard p d H r) z := by
  unfold frameCounts
  ipra_enter [_hj,hj] with [h,hr,ha] using [subst_countTest,subst_standard,subst_valid,subst_homProfile]
  unfold countTest prefixCounts
  ipra_enter [hg] with [h,hr,hj,ha] using [subst_homProfile,subst_survivors,subst_standard,subst_inputs,subst_valid,
    subst_frameSum,subst_frames]
  ipra_cases (homProfile_at ha hg) as [off,on] with [h,hr,hj,hg]
  · exact .orI₁ off
  exact .orI₂ ((frameSum_eq_count _ _ (companion_field h hr) h.andE₂.andE₁ hj hg).eqTrans
    (companion_frame_count _ h on))

theorem norm_of_homProfile (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero)) (hr : Γ ⊢[PRAAx] le one r)
    (hc : Γ ⊢[PRAAx] classWeight f p (d*r) (standardInputs p d H r z))
    (hw : Γ ⊢[PRAAx] profile f t (pw p d) r (survivors p (d*r) one) (standardInputs p d H r z))
    (ha : Γ ⊢[PRAAx] homProfile f t p d H r z)
    (he : Γ ⊢[PRAAx] companionTests f U R p d H r z)
    (ht : Γ ⊢[PRAAx] ZT.eq
      (f.val (groupRank p (d*r) one (standard p d H r)) (standardInputs p d H r z))
      (alternatingProduct (pw p d) (pred r))) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (monus (pw p (d*r)) one) *
      (square f).sum (survivors p (d*r) one) (standardInputs p d H r z))
      (ZT.ofNat (r * survivors p (d*r) one)) :=
  norm_of_companion h hn hr hc hw (frames_of_profile h hr ha) he ht

#print axioms frames_of_profile
#print axioms norm_of_homProfile

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
