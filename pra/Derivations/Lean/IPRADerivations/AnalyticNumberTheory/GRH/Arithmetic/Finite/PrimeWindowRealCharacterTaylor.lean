import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.PrimeWindowRealCharacterName
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedFullReportEvaluatorAgreement

/-! Descent of the original retained Taylor evaluations to a fixed level
and to the height-zero chart. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealCharacterTaylor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GeneratedCharacterSquare (squareSourceDigit)
open GeneratedExponentTables (count subst_count)
open GeneratedRealCharacterDigits (squarePrincipal subst_squarePrincipal principal_square_at)
open GeneratedRealCharacterTable (digit)
open PrimeWindowPeriodicCharacter (periodic_digit quotient_le)
open PrimeWindowRealCharacterName (cross_agreement)
open PrimeWindowRealDescendedDigit (atOrder at_order_one at_order_zero)
open PrimeWindowRealDescendedPacket (lowOrdinal ordinal_digit ordinal_lookup subst_lowOrdinal)
open PrimeWindowRealDescendedProduct (lowDigit)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterStridedName (source)
open RawExponentTableProgram (totientT)
open RetainedFullReportEvaluatorAgreement (cross_agreement_at_vertex rawData)
open RetainedTaylorEvaluationName (data nameF)
open RetainedWideVertexAgreement (vertex_ordinate_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev four : PTm n := two*two

private theorem small_recoding (H d : PTm n) (h : Γ ⊢[PRAAx] le d one) :
    Γ ⊢[PRAAx] le (atOrder H d) one := by
  refine (zero_or_succ d).orE ?_ ?_
  · exact le_congr (at_order_zero H d Prf.hyp0).eqSymm (.eqRefl _) (zero_le one)
  · have e : (d ≐ succ (pred d))::Γ ⊢[PRAAx] d ≐ one :=
      le_antisymm h.wk (Common.one_le_of_pos Prf.hyp0)
    exact le_congr (at_order_one H d e).eqSymm (.eqRefl _) (le_refl one)

private theorem low_square_at (M k o r : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o)
    (hr : Γ ⊢[PRAAx] lt r (M*M)) :
    Γ ⊢[PRAAx] le (squareSourceDigit (M*M) (lowOrdinal M k o) r) one := by
  let P := pw M k
  let Q := M*M
  let s := rem (r*r) Q
  have hM' := le_of_lt hM
  have hQ := Common.pos_of_one_le (Common.one_le_mul M M hM' hM')
  have small := principal_square_at P o r h (lt_of_lt_of_le hr (quotient_le M k hM' hk))
  have e : Γ ⊢[PRAAx] squareSourceDigit P o r ≐ digit P o s :=
    periodic_digit M k o (r*r) hM' h4 hk ho h
  have target := ordinal_digit M k o s hM h4 hk ho h (div_mod_at (x := r*r) hQ).andE₂
  exact le_congr target.eqSymm (.eqRefl _) (small_recoding (totientT Q) (digit P o s) (le_congr e (.eqRefl _) small))

/-- The fixed-level character is itself certified to have principal square. -/
theorem low_square (M k o : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o) :
    Γ ⊢[PRAAx] squarePrincipal (M*M) (lowOrdinal M k o) := by
  unfold squarePrincipal
  ipra_enter [hr] with [hM,h4,hk,ho,h] using
    [subst_lowOrdinal,subst_count,subst_squarePrincipal,subst_ap2,PTm.subst_mul,
      PTm.subst_succ,PTm.subst_zero,dvd]
  exact low_square_at (Syn.shift M) (Syn.shift k) (Syn.shift o) (var 0) hM h4 hk ho h hr

/-- The exact high-chart Taylor name agrees with the fixed-level,
height-zero Taylor name at every mesh point admitted by that chart. -/
theorem cross_vertex (M k o J S H i r : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd four M) (hk : Γ ⊢[PRAAx] le two k)
    (ho : Γ ⊢[PRAAx] lt o (count (pw M k))) (h : Γ ⊢[PRAAx] squarePrincipal (pw M k) o)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hOrd : Γ ⊢[PRAAx] le r (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (num 8)) :
    let P := pw M k
    let Q := M*M
    let j := lowOrdinal M k o
    Γ ⊢[PRAAx] crossEquivalent nameF nameF
      (data P o J (centeredVertex J S H i r)) (data Q j zero (centeredVertex zero S H i r)) := by
  let P := pw M k
  let Q := M*M
  let j := lowOrdinal M k o
  let X := data P o J (centeredVertex J S H i r)
  let Y := data Q j zero (centeredVertex zero S H i r)
  let U := rawData P o i S r (S*H) S H
  let V := rawData Q j i S r (S*H) S H
  let rawF := RawCharacterStridedName.nameF
  have hM' := le_of_lt hM
  have hP := pw_one_le hM' k
  have hQ := Common.one_le_mul M M hM' hM'
  have lo := (ordinal_lookup M k o hM h4 hk ho h).andE₁
  have ab : Γ ⊢[PRAAx] le S ((two*num 16)*i) := le_congr (.eqRefl _) (by ipra_ring) hl
  have rawSource : Γ ⊢[PRAAx] source P o i S r (S*H) S H (num 16) :=
    .andI hP (.andI ho (.andI hS (.andI ab (.andI hS (.andI (vertex_ordinate_bound S H r hS hOrd)
      (Common.one_le_succ (num 15)))))))
  have high := cross_agreement_at_vertex P o J S H i r hP ho hS hl hr hOrd (le_trans hH (le_add_left _ _))
  have low := cross_agreement_at_vertex Q j zero S H i r hQ lo hS hl hr hOrd
    (le_congr (.eqRefl _) (zero_add (num 8)).eqSymm hH)
  have raw : Γ ⊢[PRAAx] crossEquivalent rawF rawF V U :=
    cross_agreement M k o i S r (S*H) S H (num 16) hM h4 hk ho h rawSource
  exact cross_trans nameF rawF nameF X V Y
    (cross_trans nameF rawF rawF X U V high (cross_symm rawF rawF V U raw)) (cross_symm nameF rawF Y V low)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowRealCharacterTaylor
