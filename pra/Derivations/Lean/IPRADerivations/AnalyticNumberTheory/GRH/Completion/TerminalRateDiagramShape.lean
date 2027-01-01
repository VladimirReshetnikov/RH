import IPRADerivations.Combinatorics.OccupancyTranspose
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramSize

/-! # Decreasing row lengths for the three classes of places

As the row index grows, the columns of heights one and k drop out,
and the number of later heights still present only decreases.
All three profiles therefore fit a rectangle of common width 2a. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows

open_ipra
open LeanProofs.IPRA.Combinatorics.Occupancy (decreasing earlier decreasing_at subst_decreasing)
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit lt_bit_le_one lt_bit_one_iff lt_bit_zero_of_le)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open TerminalGainArchDiagramPrograms (input rows read subst_input)
open TerminalGainArchLiftDiagrams (size first)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainCofinalSource (data geometry)
open private weights from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramRows

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem size_anti (k r a w j : PTm n) {i u : PTm n} (hi : Γ ⊢[PRAAx] le i u) :
    Γ ⊢[PRAAx] le (size k r a w j u) (size k r a w j i) := by
  have head : Γ ⊢[PRAAx] le (eqb u zero) (eqb i zero) := by
    ipra_cases (lt_or_le zero i) as [pos,z] with [hi]
    · exact Common.le_of_eq_zero (eqb_zero_of_gt (le_trans pos hi))
    · exact le_congr (.eqRefl _) (eqb_of_eq (le_antisymm z (zero_le _))).eqSymm
        (Common.eqb_le_one u zero)
  have middle : Γ ⊢[PRAAx] le (ltBit u k) (ltBit i k) := by
    ipra_cases (lt_or_le i k) as [lo,ge] with [hi]
    · exact le_congr (.eqRefl _) ((lt_bit_one_iff i k).iffMpr lo).eqSymm (lt_bit_le_one u k)
    · exact Common.le_of_eq_zero (lt_bit_zero_of_le (le_trans ge hi))
  have offset := Order.monus_le_of_le_add (le_trans hi (Common.le_add_monus u k))
  have skip := Division.quo_mono (succ_eq_add_one (num 5*r)).eqSymm offset
  have tail := Order.monus_le_of_le_add
    (le_trans (Common.le_add_monus j _) (add_le_add_right _ skip))
  exact add_le_add₂ (add_le_add₂ (mul_le_mul_right _ head) (mul_le_mul_right _ middle))
    (mul_le_mul_right _ tail)

/-- This comparison uses no bounds on the ranks or the weights. -/
theorem rows_decreasing (e h : Bool) (k r a b w j N : PTm n) :
    Γ ⊢[PRAAx] decreasing (rows e h) N (pairT zero (pairT j (input k r a b w))) := by
  unfold decreasing earlier
  ipra_enter [_hu,hi] using [subst_input,subst_inst2]
  exact le_congr (read e h _ zero _ _ _ _ _ _).eqSymm
    (read e h _ zero _ _ _ _ _ _).eqSymm (size_anti _ _ _ _ _ hi)

theorem rows_fit (e h : Bool) (m k r a b w j N : PTm n)
    (ok : Γ ⊢[PRAAx] guards m k r a b w) (hj : Γ ⊢[PRAAx] le j m)
    (ha : Γ ⊢[PRAAx] le (two*b) a) :
    let x := pairT zero (pairT j (input k r a b w))
    Γ ⊢[PRAAx] decreasing (rows e h) N x ⋏ Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 (rows e h) (var 0) (Syn.shift x)) (Syn.shift (two*a))) := by
  intro x
  have upper : Γ ⊢[PRAAx] le (inst2 (rows e h) zero x) (two*a) := by
    let g := pw r (num 8)*pw r (num 8)
    have rank : Γ ⊢[PRAAx] le one (finalRank k m r) := le_trans ok.andE₁ (le_add_right _ _)
    have gap : Γ ⊢[PRAAx] le g b := le_trans
      (le_congr (one_mul g) (.eqRefl _) (mul_le_mul_right g rank)) ok.andE₂.andE₂.andE₂.andE₁
    have limits := weights e h a b w ok.andE₂.andE₁
    refine le_congr (read e h zero zero j k r a b w).eqSymm (.eqRefl _)
      (le_trans (first k r _ _ m j hj ok.andE₂.andE₂.andE₁) ?_)
    refine le_trans (add_le_add₂ (add_le_add₂ limits.andE₁ limits.andE₂) gap) ?_
    ipra_le sl ha
  have dec : Γ ⊢[PRAAx] decreasing (rows e h) N x := rows_decreasing e h k r a b w j N
  refine .andI dec ?_
  ipra_enter [hi] with [dec,upper] using [subst_decreasing,subst_inst2]
  exact le_trans (decreasing_at dec hi (zero_le _)) upper

variable {Δ : List (Fm PTm 1)}

theorem edge_decreasing (e h : Bool) (s : Inputs) (x t j : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Δ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Δ ⊢[PRAAx] le j (data s x t one zero).lifts) :
    let z := data s x t one zero
    let b := z.base
    let r := auxiliaryRank x
    let N := finalRank z.rank j r
    let arg := pairT zero (pairT j (input z.rank r (x*b) b (offWeight x z.far b)))
    Δ ⊢[PRAAx] decreasing (rows e h) N arg ⋏ Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 (rows e h) (var 0) (Syn.shift arg)) (Syn.shift (two*(x*b)))) := by
  intro z b r N arg
  have ok := (cofinal s x t one zero zero zero srcF srcG six large (le_refl one)).andE₂.andE₂.andE₂
  have hx : Δ ⊢[PRAAx] le two x :=
    le_trans (by ipra_le!) (geometry s x t one zero srcF srcG large (le_refl one)).andE₁
  exact rows_fit e h z.lifts z.rank r (x*b) b (offWeight x z.far b) j N ok hj (mul_le_mul_right b hx)

#print axioms size_anti
#print axioms rows_decreasing
#print axioms rows_fit
#print axioms edge_decreasing

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows
