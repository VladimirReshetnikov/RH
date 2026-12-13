import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitUnscaled

/-! The block formula in source coordinates suffices. For each address and class pair the missing amplitude E is taken with the sign principal minus actual. Its norm is priced in the original source units. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul qadd subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open SpreadGramError (relation subst_relation normalized unitFraction)
open SpreadPairingFlat (slot subst_slot)
open SpreadRamifiedBudget (accuracy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockRow (X Y E d b g : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift d * Syn.shift d) ⟶
    relation (naturalPoint (Syn.shift b)) (naturalPoint (Syn.shift b))
      (slot (Syn.shift X) (Syn.shift d) (var 0))
      (cell (Syn.shift E) (Syn.shift g) (var 0))
      (slot (Syn.shift Y) (Syn.shift d) (var 0)))
ipra_subst blockRow [Syn.subst_shift,Syn.shift_subst]

def expansion (A U : PTm 2) (E K d b a z : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift K) ⟶
    blockRow (inst2 A (var 0) (Syn.shift a)) (inst2 U (var 0) (Syn.shift z))
      (Syn.shift E) (Syn.shift d) (Syn.shift b) (var 0))
ipra_subst expansion [Syn.subst_shift,Syn.shift_subst]

private theorem block_error (b x y u : PTm n)
    (e : Γ ⊢[PRAAx] relation (naturalPoint b) (naturalPoint b) x y u) :
    Γ ⊢[PRAAx] normalized b one x u ≐ qmul (naturalPoint b) y := by
  unfold normalized
  unfold relation at e
  refine (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl (unitFraction one))
    (SpreadGramError.sub_congr e.eqSymm (.eqRefl x))).eqTrans ?_
  have h : Γ ⊢[PRAAx] le one one := le_refl _
  unfold unitFraction
  ipra_gauss_eq with [h]

theorem dilation_of_expansion (A U : PTm 2) (E K d b a z : PTm n)
    (h : Γ ⊢[PRAAx] expansion A U E K d b a z) :
    Γ ⊢[PRAAx] dilation (remainders A U K d b one a z) E K (d*d) b := by
  unfold dilation
  ipra_enter [hg] using [subst_scaled_row,subst_remainders]
  have f := h.allOpen.wk.impE hg
  unfold scaled_row
  ipra_enter [hi] with [hg,f] using [subst_blockRow,subst_inst2,subst_cell,subst_remainders,subst_qmul,subst_naturalPoint]
  refine (errors_at A U _ _ _ _ _ _ _ _ hg hi).eqTrans (block_error _ _ _ _ ?_)
  ipra_elim f at (var 0) with [hi] using [blockRow,subst_relation,subst_naturalPoint,subst_slot,subst_cell]

theorem arithmetic_of_expansion (S : PTm 3) (index V : PTm 2) (M J L d y b z E : PTm n)
    (e : Γ ⊢[PRAAx] expansion (amplitudes S index) (principal V) E (J+L) d
      (accuracy b*accuracy b) (packet M d y) (pairT d z))
    (h : Γ ⊢[PRAAx] unscaled E J L d b) :
    Γ ⊢[PRAAx] arithmetic S index V M J L d y b z :=
  arithmetic_of_unscaled _ _ _ _ _ _ _ _ _ _ _ (dilation_of_expansion _ _ _ _ _ _ _ _ e) h

#print axioms dilation_of_expansion
#print axioms arithmetic_of_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
