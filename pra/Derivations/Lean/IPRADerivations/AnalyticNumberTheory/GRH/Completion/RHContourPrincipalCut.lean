import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HighStageRootsRight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CutTransferCut
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCount

/-! From a zero contour count of a principal split to a lowered
cut on an enlarged rectangle. For the part beyond the right edge we
use the proved strip margin of the same principal split. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourPrincipalCut

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open CutTransferCut (highCut)
open GaussianRationalL1 (rawDen)
open HighStageRootsRight (right_root_absurd)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedPrincipalLeftBinMark (principalRoots subst_principalRoots)
open RetainedRectangleRootSelection (crossingBit crossingCount crossing_bit_iff)
open RHContourCount (count_positive_of_entry)

open private countData from
  IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleRootSelection

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst crossingCount [countData,subst_length]

private theorem height (J G D p m : PTm n) (hG : Γ ⊢[PRAAx] le one G)
    (h : Γ ⊢[PRAAx] le (G*(one*p)) (G*((J+num 3)*D+one*m)+one*(one*D))) :
    Γ ⊢[PRAAx] le p ((J+num 4)*D+m) := by
  apply Common.mul_cancel_le hG
  ipra_le! with [h,mul_le_mul_right D hG]

private theorem cut_entry (q J L T S X U i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hT : Γ ⊢[PRAAx] le one T)
    (hX : Γ ⊢[PRAAx] le ((num 16*(two*T))*X) ((num 8*(two*T)+one)*S))
    (hU : Γ ⊢[PRAAx] le (S*(J+num 4)) U)
    (none : Γ ⊢[PRAAx] crossingCount J S X U (principalRoots q J L) ≐ zero)
    (hi : Γ ⊢[PRAAx] lt i (length (principalRoots q J L))) :
    let z := entry (principalRoots q J L) i
    let G := num 64*T
    let D := rawDen z
    let P := realPositive J z
    let N := realNegative z
    let p := imagPositive z
    let m := imagNegative z
    (Γ ⊢[PRAAx] le (G*P) (G*(two*D+N)+one*D)) →
    (Γ ⊢[PRAAx] le (G*(one*p)) (G*((J+num 3)*D+one*m)+one*(one*D))) →
    (Γ ⊢[PRAAx] le (G*(one*m)) (G*((J+num 3)*D+one*p)+one*(one*D))) →
    (Γ ⊢[PRAAx] le ((num 16*T)*(G*P+one*D)) ((num 8*T+one)*(G*D)+(num 16*T)*(G*N))) := by
  intro z G D P N p m right up down
  have hG : Γ ⊢[PRAAx] le one G := by ipra_pos with [hT] using [G]
  have top := height J G D p m hG up
  have bot := height J G D m p hG down
  ipra_cases le_total P (two*D+N) as [inside,beyond]
  · have cost : Γ ⊢[PRAAx] le one (num 16*(two*T)) := by ipra_pos with [hT]
    refine (lt_or_le _ _).orE (.botE _ ?_) Prf.hyp0
    let Δ := lt ((num 8*T+one)*(G*D)+(num 16*T)*(G*N))
      ((num 16*T)*(G*P+one*D)) :: le P (two*D+N) :: Γ
    have cut : Δ ⊢[PRAAx] lt ((num 8*T+one)*(G*D)+(num 16*T)*(G*N))
        ((num 16*T)*(G*P+one*D)) := Prf.hyp0
    have norm : Δ ⊢[PRAAx] le ((num 8*(two*T)+one)*D+(num 16*(two*T))*N)
        ((num 16*(two*T))*P) := by
      apply Common.mul_cancel_le hG.wk.wk
      ipra_le! with [cut,zero_le (Γ := Δ) (T*D)] using [G]
    have left : Δ ⊢[PRAAx] le (X*D+S*N) (S*P) := by
      apply Common.mul_cancel_le cost.wk.wk
      ipra_le! with [mul_le_mul_right D hX.wk.wk,mul_le_mul_left S norm]
    have lo : Δ ⊢[PRAAx] le (S*m) (U*D+S*p) := by
      ipra_le! with [mul_le_mul_right D hU.wk.wk,mul_le_mul_left S bot.wk.wk]
    have hi' : Δ ⊢[PRAAx] le (S*p) (U*D+S*m) := by
      ipra_le! with [mul_le_mul_right D hU.wk.wk,mul_le_mul_left S top.wk.wk]
    have hit := (crossing_bit_iff J S X U z).iffMpr (.andI left (.andI inside.wk (.andI lo hi')))
    exact le_lt_absurd _ (le_congr (.eqRefl _) none.wk.wk
      (count_positive_of_entry _ _ _ _ _ _ hi.wk.wk hit)) (Order.lt_succ_of_le (le_refl zero))
  · have bound : Γ ⊢[PRAAx] le P (num 4*D+N) := by
      apply Common.mul_cancel_le hG
      ipra_le! with [right,mul_le_mul_right D hG,zero_le (Γ := Γ) (D*G)]
    have bot' : Γ ⊢[PRAAx] le m (D*(J+num 8)+p) := by ipra_le! with [bot,zero_le (Γ := Γ) D]
    have top' : Γ ⊢[PRAAx] le p (D*(J+num 8)+m) := by ipra_le! with [top,zero_le (Γ := Γ) D]
    exact right_root_absurd q J L i _ hq.wk hL.wk hi.wk beyond bound.wk bot'.wk top'.wk

/-- A contour starting no farther right than the doubled-length cut
and reaching height J+4 covers the enlarged box with radius 1/(64T). -/
theorem high_cut_of_zero (q J L T S X U : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hT : Γ ⊢[PRAAx] le one T)
    (hX : Γ ⊢[PRAAx] le ((num 16*(two*T))*X) ((num 8*(two*T)+one)*S))
    (hU : Γ ⊢[PRAAx] le (S*(J+num 4)) U)
    (none : Γ ⊢[PRAAx] crossingCount J S X U (principalRoots q J L) ≐ zero) :
    Γ ⊢[PRAAx] highCut J T one zero (J+num 3) (principalRoots q J L) one (num 64*T) := by
  unfold highCut
  ipra_enter [hi,_left,right,up,down] with [hq,hL,hT,hX,hU,none]
    using [subst_principalRoots,subst_crossingCount]
  exact cut_entry _ _ _ _ _ _ _ (var 0) hq hL hT hX hU none hi right up down

#print axioms high_cut_of_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourPrincipalCut
