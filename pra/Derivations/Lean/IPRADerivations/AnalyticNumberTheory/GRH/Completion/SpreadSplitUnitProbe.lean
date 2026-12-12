import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitPosition

/-! A unit word at an omitted coordinate gives exactly the
transposed matrix unit. Slots masked by the support cannot
coincide with the selected coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 255000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open SpreadKrylov (cut subst_cut cut_before cut_after)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem masked_digit (p q t k d m : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hk : Γ ⊢[PRAAx] lt k q) (free : Γ ⊢[PRAAx] t ≐ k ⟶ le m d) :
    Γ ⊢[PRAAx] digit p (unitVector p q t) (cut d m q k) ≐ eqb t k := by
  ipra_cases (lt_or_le d m) as [lo,high] with [hp,hk,free]
  · have ne : _ ⊢[PRAAx] neg (t ≐ k) :=
      .impI (lt_irrefl _ _ (le_trans lo.wk (free.wk.impE .hyp0)))
    ipra_rw [cut_before _ _ lo,eqb_of_ne ne] using [subst_digit]
    exact coef_high_zero (le_trans Common.one_le_two hp) (unit_lt _ _ _ hp) (le_refl _)
  · ipra_rw [cut_after _ _ high] using [subst_digit]
    exact unit_digit _ _ _ _ hp hk

def probeWord (p N s t r c : PTm n) :=
  unitVector p (capacity N s) (position N t r c)

ipra_subst probeWord

theorem unit_probe (D : PTm 3) (p N s m u t r c l i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hr : Γ ⊢[PRAAx] lt r N) (hc : Γ ⊢[PRAAx] lt c N)
    (hl : Γ ⊢[PRAAx] lt l s) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    let z := shapeData N s m u
    (Γ ⊢[PRAAx] le m (inst3 D r c (pairT t z))) →
    (Γ ⊢[PRAAx] cell p N (layout (complement D) p N s (probeWord p N s t r c) z) l j i ≐
      eqb (position N t r c) (position N l i j)) := by
  intro z high
  refine (complement_cell D p N s m u _ l i j hp hl hi hj).eqTrans
    (masked_digit _ _ _ _ _ _ hp (position_lt _ _ _ _ _ hl hi hj) ?_)
  ipra_enter [e] with [hr,hc,hi,hj,high]
  ipra_rcases position_unique _ _ _ _ _ _ _ hr hc hi hj e as ⟨el,ei,ej⟩
  ipra_rw [el,ei,ej] at high using [subst_inst3]
  exact high

theorem select_entry (p N a t r c l i j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r N) (hc : Γ ⊢[PRAAx] lt c N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell p N a l i j * eqb (position N t r c) (position N l i j) ≐
      eqb c j*(eqb r i*(eqb t l*cell p N a t r c)) := by
  refine Prf.eqTrans ?_ (position_bit _ _ _ _ _ _ _ _ hr hc hi hj)
  refine (mul_comm _ _).eqTrans ?_
  ipra_cases (eq_or_ne (position N t r c) (position N l i j)) as [e,ne] with [hr,hc,hi,hj]
  · ipra_rcases position_unique _ _ _ _ _ _ _ hr hc hi hj e as ⟨el,ei,ej⟩
    refine congrMul (.eqRefl _) ?_
    ipra_rw [el,ei,ej] using [subst_cell]
  · ipra_rw [eqb_of_ne ne,zero_mul,zero_mul]

#print axioms unit_probe
#print axioms select_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
