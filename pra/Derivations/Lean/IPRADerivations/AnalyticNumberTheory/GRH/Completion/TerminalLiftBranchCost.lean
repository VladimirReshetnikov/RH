import IPRADerivations.Foundations.DyadicSelfPower
import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmTest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchBoxes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftGrants
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLevelBits

/-! # Archimedean cost of the integral branching coefficient

The squared operator bound in `New.exists_branching_matrix` is
((L^L)^3)^2 for any L covering the tall boxes. At the cofinal
parameters we may use f n² Δ ≤ x^66. This leaves two powers of x
to pay for the logarithm and the factor six in the exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis.PolynomialBisection (zle_refl)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (under under_dyadic_scaled under_scaled product subst_under)
open LeanProofs.IPRA.Foundations.DyadicSize (self_power_bound)
open FinalLevelPlaceCount (full_count_eq)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainCofinalSource (data geometry placeCount_positive)
open TerminalLiftLevel (scale_bounds)

section Bounds

variable {n : ℕ} {Γ : List (Fm PTm n)} {x k m r f : PTm n}

def squaredCost (L : PTm n) := pw (pw (pw L L) (num 3)) two

ipra_subst squaredCost

theorem rank_bound {u : PTm n} (hx : Γ ⊢[PRAAx] le one x)
    (hr : Γ ⊢[PRAAx] le r (num 3*pw x (num 5))) (hk : Γ ⊢[PRAAx] le k (succ r))
    (hu : Γ ⊢[PRAAx] le one u) (hm : Γ ⊢[PRAAx] le m u) :
    Γ ⊢[PRAAx] le (finalRank k m r) (num 20*u*pw x (num 5)) := by
  let A := pw x (num 5)
  have ha : Γ ⊢[PRAAx] le one A := pw_one_le hx _
  have start : Γ ⊢[PRAAx] le k (num 4*A) := by ipra_le! with [hk,hr,ha] using [A]
  have step : Γ ⊢[PRAAx] le (num 5*r+one) (num 16*A) := by ipra_le! with [hr,ha] using [A]
  ipra_le! with [start,Common.mul_le_mul hm step,mul_le_mul_left A hu] using [A,finalRank]

theorem final_square (hx : Γ ⊢[PRAAx] le (num 400) x)
    (hr : Γ ⊢[PRAAx] le r (num 3*pw x (num 5)))
    (hm : Γ ⊢[PRAAx] le (m*m) (num 4*x)) (hk : Γ ⊢[PRAAx] le k (succ r)) :
    Γ ⊢[PRAAx] le (finalRank k m r*finalRank k m r) (pw x (num 13)) := by
  have hx₁ : Γ ⊢[PRAAx] le one x := le_trans (by ipra_le!) hx
  have mx := Common.le_of_sq_le (le_trans hm (mul_le_mul_right x (le_trans (by ipra_le!) hx)))
  have cap : Γ ⊢[PRAAx] le (finalRank k m r) (num 20*pw x (num 6)) :=
    le_congr (.eqRefl _) (by ipra_pow_eq) (rank_bound hx₁ hr hk hx₁ mx)
  have cost : Γ ⊢[PRAAx] le (num 400*pw x (num 12)) (pw x (num 13)) :=
    le_congr (.eqRefl _) (by ipra_pow_eq) (mul_le_mul_right _ hx)
  exact le_trans (le_congr (.eqRefl _) (by ipra_pow_eq) (Common.mul_le_mul cap cap)) cost

theorem gap_bound (hx : Γ ⊢[PRAAx] le (num 62501) x)
    (hr : Γ ⊢[PRAAx] le r (num 3*pw x (num 5))) :
    Γ ⊢[PRAAx] le (two*pw r (num 8)) (pw x (num 41)) := by
  have factor : Γ ⊢[PRAAx] le (two*pw (num 3) (num 8)) x :=
    le_trans (by ipra_pow_le) hx
  have cap := mul_le_mul_left two (pw_le_pw (num 8) hr)
  exact le_trans cap (le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_right (pw x (num 40)) factor))

theorem box_limit_bound (hx : Γ ⊢[PRAAx] le (num 62501) x)
    (hr : Γ ⊢[PRAAx] le r (num 3*pw x (num 5))) (hm : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (hk : Γ ⊢[PRAAx] le k (succ r)) (hf : Γ ⊢[PRAAx] le f (pw x (num 12))) :
    Γ ⊢[PRAAx] le (boxLimit k m r f) (pw x (num 66)) := by
  have sq := final_square (le_trans (by ipra_le!) hx) hr hm hk
  unfold boxLimit
  exact le_congr (by ipra_ring) (by ipra_pow_eq)
    (Common.mul_le_mul hf (Common.mul_le_mul sq (gap_bound hx hr)))

end Bounds

variable {Δ : List (Fm PTm 1)} (s : Inputs) (x t B p : PTm 1)

def limit :=
  let z := data s x t B p
  boxLimit z.rank z.lifts (auxiliaryRank x) z.placeCount

theorem cofinal (src : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (dst : Δ ⊢[PRAAx] source s.rightModulus s.twist) (six : Δ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Δ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) (hB : Δ ⊢[PRAAx] le one B) :
    let z := data s x t B p
    let L := limit s x t B p
    Δ ⊢[PRAAx] le (tallBoxes z.rank z.lifts (auxiliaryRank x) z.placeCount) L ⋏
      le one L ⋏ le (squaredCost L) (pw two (pw x (num 68))) := by
  intro z L
  let r := auxiliaryRank x
  have place : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  ipra_rcases geometry s x t B p src dst place hB as ⟨_,hr,hm,hk,_,_,_,hlo⟩
  ipra_rcases scale_bounds s x t src large as ⟨hx,_,cnt⟩
  have f : Δ ⊢[PRAAx] le z.placeCount (pw x (num 12)) :=
    le_congr (full_count_eq _ _ src.andE₁ six) (.eqRefl _) cnt
  have bound : Δ ⊢[PRAAx] le L (pw x (num 66)) := box_limit_bound hx hr hm hk f
  have rp := le_trans (pw_one_le (le_trans (Common.one_le_succ (num 62500)) hx) _) hlo
  have mp : Δ ⊢[PRAAx] le one z.lifts := pw_one_le Common.one_le_two _
  have fp := placeCount_positive s x t B p src.andE₁
  have pos : Δ ⊢[PRAAx] le one (boxLimit z.rank z.lifts r z.placeCount) := by
    ipra_pos with [mp,fp,rp] using [boxLimit,finalRank,r]
  refine .andI (tall_boxes_le _ _ _ _) (.andI pos ?_)
  have small : Δ ⊢[PRAAx] le (num 66*(num 3*two)) x := le_trans (by ipra_le!) hx
  exact le_congr (pw_pow (pw L L) (num 3) two).eqSymm (.eqRefl _) (self_power_bound bound small)

theorem logarithmic (J : PTm 1) (src : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (dst : Δ ⊢[PRAAx] source s.rightModulus s.twist) (six : Δ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Δ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) (hB : Δ ⊢[PRAAx] le one B)
    (hj : Δ ⊢[PRAAx] le one J) :
    Δ ⊢[PRAAx] under (squaredCost (limit s x t B p)) one J (TerminalLiftGrants.source x J) := by
  have h := (cofinal s x t B p src dst six large hB).andE₂
  exact under_dyadic_scaled hj (pw_one_le (pw_one_le (pw_one_le h.andE₁ _) _) _)
    h.andE₂ (zle_refl _)

/-- Combine the matrix coefficient with the remaining scalar rate.
The latter includes both the exceptional prime and the signed debit. -/
theorem restricted (x J m f F P E debit C U V : PTm 1)
    (hd : Δ ⊢[PRAAx] le one (E*F)) (hj : Δ ⊢[PRAAx] le one J)
    (cost : Δ ⊢[PRAAx] under C one (E*F)
      (TerminalLiftGrants.source x (E*F)))
    (other : Δ ⊢[PRAAx] under U V (E*F)
      (ZT.ofNat (E*(f*m*pw (auxiliaryRank x) (num 8)*P))-ZT.ofNat debit)) :
    Δ ⊢[PRAAx] under (C*U) V J
      (TerminalLiftGrants.restrict x m f F P E debit J) := by
  have combined := product hd cost other
  ipra_rw [(one_mul V).eqSymm] using [subst_under]
  have pay := TerminalLiftGrants.covers x m f F P E debit J hd
  refine under_scaled (b := TerminalLiftGrants.restrict x m f F P E debit J) hd hj combined ?_
  unfold TerminalLiftGrants.size at pay
  unfold TerminalLiftGrants.source
  refine LeanProofs.IPRA.zle_of_comb (zsl pay) ?_ (by znn)
  ipra_close

#print axioms subst_squaredCost
#print axioms rank_bound
#print axioms final_square
#print axioms gap_bound
#print axioms box_limit_bound
#print axioms cofinal
#print axioms logarithmic
#print axioms restricted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
