import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnitProbe
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitReturnAddress

/-! # A unit word at a returned address

Every in-range address has unique coordinates. Hence the layout of
a unit word tests one entry of the transposed tuple. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open SpreadSingular (cell subst_cell unitVector subst_unitVector unit_digit unit_lt tracePair)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D : PTm 3} {E : PTm 2} {p N s m z t r c l i j k h : PTm n}

theorem returnsEntries_at (a : Γ ⊢[PRAAx] returnsEntries D E N s m z)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] returnsAt D E m z l i j := by
  have b : Γ ⊢[PRAAx] returnsPlace D E N m z l := by
    ipra_elim a at l with [hl] using [returnsEntries,subst_returnsPlace]
  have u : Γ ⊢[PRAAx] returnsColumn D E N m z l j := by
    ipra_elim b at j with [hj] using [returnsPlace,subst_returnsColumn]
  ipra_elim u at i with [hi] using [returnsColumn,subst_returnsAt]

private theorem unit_read (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] digit p (unitVector p m k) h ≐ eqb k h := by
  ipra_cases lt_or_le h m as [low,high] with [hp,hk]
  · exact unit_digit _ _ _ _ hp low
  exact (coef_high_zero (le_trans Common.one_le_two hp) (unit_lt _ _ _ hp) high).eqTrans
    (eqb_of_ne (Common.ne_of_lt (lt_of_lt_of_le hk high))).eqSymm

private theorem read_unique (a : Γ ⊢[PRAAx] returnsAt D E m z t c r)
    (b : Γ ⊢[PRAAx] returnsAt D E m z l j i)
    (ht : Γ ⊢[PRAAx] lt (inst3 D c r (pairT t z)) m)
    (e : Γ ⊢[PRAAx] inst3 D c r (pairT t z) ≐ inst3 D j i (pairT l z)) :
    Γ ⊢[PRAAx] t ≐ l ⋏ r ≐ i ⋏ c ≐ j := by
  have w := (a.impE ht).eqSymm.eqTrans ((congrInst2 E e (.eqRefl z)).eqTrans
    (b.impE (lt_congr e (.eqRefl _) ht)))
  have u := pair_components w
  have v := pair_components u.andE₂
  exact .andI u.andE₁ (.andI v.andE₂ v.andE₁)

private theorem address_bit (a : Γ ⊢[PRAAx] returnsAt D E m z t c r)
    (b : Γ ⊢[PRAAx] returnsAt D E m z l j i)
    (ht : Γ ⊢[PRAAx] lt (inst3 D c r (pairT t z)) m)
    (hr : Γ ⊢[PRAAx] lt r N) (hc : Γ ⊢[PRAAx] lt c N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] eqb (inst3 D c r (pairT t z)) (inst3 D j i (pairT l z)) ≐
      eqb (position N t r c) (position N l i j) := by
  ipra_cases eq_or_ne (inst3 D c r (pairT t z)) (inst3 D j i (pairT l z)) as [e,ne]
    with [a,b,ht,hr,hc,hi,hj]
  · ipra_rcases read_unique a b ht e as ⟨el,ei,ej⟩
    refine (eqb_of_eq e).eqTrans (Prf.eqSymm (eqb_of_eq ?_))
    ipra_rw [el,ei,ej] using [subst_position]
  refine (eqb_of_ne ne).eqTrans (Prf.eqSymm (eqb_of_ne ?_))
  ipra_enter [e] with [ne,hr,hc,hi,hj]
  ipra_rcases position_unique _ _ _ _ _ _ _ hr hc hi hj e as ⟨el,ei,ej⟩
  exact ne.impE (congrInst3 _ ej ei (Common.congrPairT el (.eqRefl _)))

theorem unit_address (A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] returnsEntries D E N s m z)
    (ht : Γ ⊢[PRAAx] lt t s) (hr : Γ ⊢[PRAAx] lt r N) (hc : Γ ⊢[PRAAx] lt c N)
    (low : Γ ⊢[PRAAx] lt (inst3 D c r (pairT t z)) m) :
    let k := inst3 D c r (pairT t z)
    Γ ⊢[PRAAx] tracePair p N s A (layout D p N s (unitVector p m k) z) ≐ cell p N A t r c := by
  refine (at_one_point _ _ _ _ _ _ _ _ (cell p N A t r c) hp ht hr hc ?_).eqTrans
    (Euler.rem_small hp (Euler.rem_lt hp _))
  have u := returnsEntries_at a ht hc hr
  unfold onePoint placePoint rowPoint
  ipra_enter [hl,hi,hj] with [hp,a,hr,hc,low,u] using [subst_layout,subst_unitVector,subst_cell,
    subst_returnsAt,subst_returnsEntries,subst_inst3]
  have bit := address_bit u (returnsEntries_at a hl hj hi) low hr hc hi hj
  have w := (layout_cell D _ _ _ _ _ _ _ _ hp hl hj hi).eqTrans ((unit_read hp low).eqTrans bit)
  exact (congrMul (.eqRefl _) w).eqTrans (select_entry _ _ _ _ _ _ _ _ _ hr hc hi hj)

#print axioms unit_address

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
