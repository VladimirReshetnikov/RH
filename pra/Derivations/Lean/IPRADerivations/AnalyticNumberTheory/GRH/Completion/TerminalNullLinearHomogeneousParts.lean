import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentOrder

/-! One pointwise identity of homogeneous parts suffices for every
retained target word and every weight system on the network. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

theorem same_order_part_iff (g : Generated M x) (L s U T W A B h d J V Y E : PTm 1) :
    sameOrderPart L s U T W A B h d J V Y E ∈ theory M x ↔
      ∀ z : PTm 1, (orderPartAt L s U T W A B h d J z ≐
        orderTargetAt V Y E h d T z) ∈ theory M x := by
  unfold sameOrderPart
  rw [all_iff g]
  simp only [Fm.subst_eq,subst_orderPartAt,subst_orderTargetAt,Syn.subst_inst_shift,
    Syn.subst_var,Syn.inst_zero]

variable (a : FamilyNetwork 1)

def transposedParts (Y G C m N d D I W A B r H J V E X c F R Z t : PTm 1)
    (Ω : Set (Fm PTm 1)) : Prop :=
  let U := volume a.Q N m
  let s := slotCount a.Q N
  let L := directionTranspose Y G C m a.Q N
  let Y' := xiTable a.p E (a.networkGamma E X c F t) R Z t
  ∀ h : PTm 1, lt h H ∈ Ω → (residue a.p D I h ≐ r) ∈ Ω →
    ∀ z : PTm 1, (orderPartAt L s U s W A B h d (sourceWidth d U J) z ≐
      orderTargetAt V Y' E h d s z) ∈ Ω

theorem transposed_orders_of_parts (g : Generated M x)
    (Y G C m N d i D I W A B r H J V E X c F R Z t : PTm 1)
    (degree : (digitTotal (succ d) (slotCount a.Q N) i ≐ d) ∈ theory M x)
    (hi : lt i (pw (succ d) (slotCount a.Q N)) ∈ theory M x)
    (bound : le i E ∈ theory M x)
    (parts : transposedParts a Y G C m N d D I W A B r H J V E X c F R Z t (theory M x)) :
    transposedOrders a Y G C m N d i D I W A B r H J V E X c F R Z t (theory M x) := by
  intro h hh hr
  let U := volume a.Q N m
  let s := slotCount a.Q N
  let L := directionTranspose Y G C m a.Q N
  let Y' := xiTable a.p E (a.networkGamma E X c F t) R Z t
  have agree := (same_order_part_iff g L s U s W A B h d (sourceWidth d U J) V Y' E).mpr
    (parts h hh hr)
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hi (prepend degree (prepend bound (prepend agree nil)))
  exact close (maximal M x) ctx (order_match_of_parts L s U s W A B h d (sourceWidth d U J)
    V Y' E i (direction_transpose_range _ _ _ _ _ _) (item ctx 0) (item ctx 1)
    (item ctx 2) (item ctx 3))

#print axioms same_order_part_iff
#print axioms transposed_orders_of_parts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
