import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerSize
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckePaired
import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeEnumeration

/-! # Clearing factor of the empty row

The chosen group consists of simultaneous invertible matrices of
size r·(5r), with one copy per infinite place. For the empty row
the two denominator powers together add 8fz base-qp digits. The
radix bound on the ternary period keeps the number of places below
x^12, so the total cost is at most x^34 binary digits. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (total
  total_pos total_le)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleMultiple (base_exponent_upper weight_base_window)
open PrimeRemainderAdmissibleRanks (auxiliaryRank admissible_rank_bounds fieldExponent placePeriod)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cofinal_guards cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces field_fit radix_room)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cofinal_cutoff_bounds)
open PrimeRemainderPairedSourceConfiguration (Inputs)

variable {Γ : List (Fm PTm 1)}

theorem conductor_twelfth (s : Inputs) (x t : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] le (conductor s.leftModulus x) (pw x (num 12)) := by
  let a := (atNear s x t).geometry.scale
  let P := placePeriod (fieldExponent x)
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  ipra_rcases cofinal_guards s x t floor as ⟨_,_,_,modulus,ax,ha,_⟩
  have ha₄ : Γ ⊢[PRAAx] le (num 4) a := le_trans (by ipra_le!) ha
  have ha₁ := le_trans (Common.one_le_succ (num 3)) ha₄
  have hx := le_trans (pw_one_le ha₁ _) ax
  have period : Γ ⊢[PRAAx] le P a := le_trans (by ipra_le! : Γ ⊢[PRAAx] le P (two*P))
    (le_trans (le_base_pw (field_fit s x t floor).andE₂.andE₁) (radix_room s x t large))
  have head := Common.mul_le_mul modulus (Common.mul_le_mul
    (le_trans (le_succ_self (num 3)) ha₄) period)
  have tail := le_trans (CyclotomicTowerSize.field_bound x hx)
    (le_congr (.eqRefl _) (pw_mul_bases a x (num 11))
      (pw_le_pw (num 11) (mul_le_mul_right x ha₄)))
  have cap : Γ ⊢[PRAAx] le (pw a (num 6)*(a*a)*pw a (num 11)) x := by
    have e : Γ ⊢[PRAAx] pw a (num 6)*(a*a)*pw a (num 11) ≐ pw a (num 19) :=
      (congrMul (congrMul (.eqRefl _) (Common.pw_two _).eqSymm) (.eqRefl _)).eqTrans
        ((congrMul (pw_add a (num 6) two).eqSymm (.eqRefl _)).eqTrans
          ((pw_add a _ (num 11)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl a))))
    exact le_congr e.eqSymm (.eqRefl _) (le_trans (pw_le_pw_exp ha₁ (by ipra_le!)) ax)
  have h := Common.mul_le_mul head tail
  exact le_trans (le_congr (mul_assoc _ _ _) (mul_assoc _ _ _).eqSymm h)
    (le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_succ x (num 11)).eqSymm)
      (mul_le_mul_right _ cap))

theorem full_count_twelfth (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] le (fullCount s.leftModulus x) (pw x (num 12)) := by
  have pos : Γ ⊢[PRAAx] le one (conductor s.leftModulus x) := by
    ipra_pos with [srcF.andE₁] using [conductor,placePeriod]
  exact le_trans (SieveWeightFacts.phi_le (Common.pos_of_one_le pos)) (conductor_twelfth s x t large)

theorem level_product_bits (s : Inputs) (x t q p : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (qwin : Γ ⊢[PRAAx] le q (pw (cofinalBase s x t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le p (pw (cofinalBase s x t) (num 11))) :
    Γ ⊢[PRAAx] le (q*p) (pw two x) := by
  let a := (atNear s x t).geometry.scale
  let J := pw a (num 25)
  ipra_rcases cofinal_cutoff_bounds s x t srcF srcG large as ⟨ha,hc,hcN,_,hi⟩
  have window := weight_base_window _ _ hc (le_trans hc hcN) hcN
  have hb : Γ ⊢[PRAAx] le (cofinalBase s x t) (pw two J) :=
    le_trans (le_of_lt window.andE₂.andE₂)
      (pw_le_pw_exp Common.one_le_two (base_exponent_upper _ _ ha hi))
  have h := le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw (num 11) hb)
  have pair := le_congr (.eqRefl _) (pw_add two _ _).eqSymm
    (Common.mul_le_mul (le_trans qwin h) (le_trans pwin h))
  have ax := (cofinal_guards s x t (le_trans (le_add_right _ _) large)).andE₂.andE₂.andE₂.andE₂.andE₁
  have b : Γ ⊢[PRAAx] le (J*num 11+J*num 11) (pw a (num 26)) :=
    le_congr (by ipra_ring) (pw_succ a (num 25)).eqSymm
      (mul_le_mul_left J (le_trans (by ipra_le! : Γ ⊢[PRAAx] le (num 22) (num 62501)) ha))
  exact le_trans pair (pw_le_pw_exp Common.one_le_two
    (le_trans b (le_trans (pw_le_pw_exp (le_trans (Common.one_le_succ _) ha) (by ipra_le!)) ax)))

def flatFactor (q p r f z : PTm 1) :=
  total q p (r*(num 5*r)) f*pw (q*p) (num 8*f*z)

theorem flat_digits {x z : PTm 1} (hx : Γ ⊢[PRAAx] le (num 2673) x)
    (hz : Γ ⊢[PRAAx] le z (auxiliaryRank x)) :
    let r := auxiliaryRank x
    let d := r*(num 5*r)
    Γ ⊢[PRAAx] le (d*d+num 8*z) (pw x (num 21)) := by
  intro r d
  have hx₁ := le_trans (Common.one_le_succ (num 2672)) hx
  have ranks := (admissible_rank_bounds x hx₁).andE₂.andE₂
  have hr := ranks.andE₂.andE₁
  have d₄ : Γ ⊢[PRAAx] d*d ≐ num 25*pw r (num 4) := by
    unfold d
    ipra_rw [pw_succ r (num 3),pw_succ r two,Common.pw_two]
    ipra_ring
  have z₄ : Γ ⊢[PRAAx] le z (pw r (num 4)) :=
    le_trans hz (le_base_pw (Common.one_le_succ _))
  have small : Γ ⊢[PRAAx] le (d*d+num 8*z) (num 33*pw r (num 4)) := by
    ipra_le! with [d₄,z₄]
  have upper : Γ ⊢[PRAAx] pw (num 3*pw x (num 5)) (num 4) ≐ num 81*pw x (num 20) :=
    (pw_mul_bases _ _ _).eqTrans (congrMul (pw_numeral 3 4)
      ((pw_pow _ _ _).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))))
  have lim := mul_le_mul_left (num 33) (le_congr (.eqRefl _) upper (pw_le_pw (num 4) hr))
  exact le_trans small (le_trans lim (le_congr (by ipra_ring) (pw_succ x (num 20)).eqSymm
    (mul_le_mul_left (pw x (num 20)) hx)))

theorem flat_fits (s : Inputs) (x t q p z : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (qwin : Γ ⊢[PRAAx] le q (pw (cofinalBase s x t) (num 11)))
    (pwin : Γ ⊢[PRAAx] le p (pw (cofinalBase s x t) (num 11)))
    (hz : Γ ⊢[PRAAx] le z (auxiliaryRank x)) :
    let H := flatFactor q p (auxiliaryRank x) (fullCount s.leftModulus x) z
    Γ ⊢[PRAAx] le one H ⋏ le H (pw two (pw x (num 34))) := by
  intro H
  let r := auxiliaryRank x
  let d := r*(num 5*r)
  let f := fullCount s.leftModulus x
  have pos := Common.one_le_mul _ _ (le_trans Common.one_le_two hq) (le_trans Common.one_le_two hp)
  refine .andI (Common.one_le_mul _ _ (total_pos d f hq hp) (pw_one_le pos _)) ?_
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  ipra_rcases cofinal_guards s x t floor as ⟨_,_,_,_,ax,ha,_⟩
  have hx : Γ ⊢[PRAAx] le (num 2673) x := le_trans (le_trans (by ipra_le!) ha)
    (le_trans (le_base_pw (Common.one_le_succ _)) ax)
  have hf := full_count_twelfth s x t srcF large
  have count : Γ ⊢[PRAAx] le (d*d*f+num 8*f*z) (pw x (num 33)) :=
    le_congr (by unfold f d r; ipra_ring) ((pw_add x _ _).eqSymm.eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl _))) (Common.mul_le_mul (flat_digits hx hz) hf)
  have digits : Γ ⊢[PRAAx] le H (pw (q*p) (d*d*f+num 8*f*z)) :=
    le_congr (.eqRefl _) (pw_add _ _ _).eqSymm
      (mul_le_mul_right _ (total_le q p d f))
  have bits := level_product_bits s x t q p srcF srcG large qwin pwin
  have cap := le_trans (pw_le_pw _ bits) (pw_le_pw_exp (pw_one_le Common.one_le_two x) count)
  exact le_trans digits (le_congr (.eqRefl _) ((pw_pow _ _ _).eqTrans
    (congrAp2 powF ((mul_comm _ _).eqTrans (pw_succ x (num 33)).eqSymm) (.eqRefl _))) cap)

#print axioms conductor_twelfth
#print axioms full_count_twelfth
#print axioms level_product_bits
#print axioms flat_digits
#print axioms flat_fits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
