import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPrincipalProducts
import IPRADerivations.Foundations.GeneratedModels.BoundedConnectives
import IPRADerivations.Foundations.SumLabelPrefix

/-! # Certifying Jacobi products by prefix labels

For each unit translate a term reads the labels of every prefix.
Only the two endpoint labels and the action of a single selected
or omitted factor on each named prefix have to be verified. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_imp_iff mem_or_iff of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff bounded_test_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SumLabelFold (fold_by_prefix)

structure PrefixLabels (D : PRAModel) (x : D.V) (V : PTm 2) (op : PTm 3) (G : PTm 2)
    (q h M j v a w : PTm 1) (P : PTm 2) (z : PTm 1) : Prop where
  initial : (inst2 P zero z ≐ inst2 V zero w) ∈ theory D x
  terminal : (inst2 P M z ≐ inst2 V zero w) ∈ theory D x
  omitted : ∀ i : PTm 1, lt i M ∈ theory D x → (primeMask q h M j v i ≐ zero) ∈ theory D x →
    (inst2 P (succ i) z ≐ inst3 op (inst2 P i z) (inst2 V zero w) w) ∈ theory D x
  selected : ∀ i : PTm 1, lt i M ∈ theory D x → (primeMask q h M j v i ≐ one) ∈ theory D x →
    (inst2 P (succ i) z ≐ inst3 op (inst2 P i z) (inst2 G i a) w) ∈ theory D x

variable {D : PRAModel} {x : D.V} {q h M j v a w c z : PTm 1}

theorem PrefixLabels.product {V G P : PTm 2} {op : PTm 3}
    (p : PrefixLabels D x V op G q h M j v a w P z) :
    (labelProduct V op G q h M j v a w ≐ inst2 V zero w) ∈ theory D x := by
  suffices read : (labelProduct V op G q h M j v a w ≐ inst2 P M z) ∈ theory D x by
    ipra_derive [read,last := p.terminal]
    exact read.eqTrans last
  refine fold_by_prefix V op (chooseFactor G V) P M (pairT j (pairT v (factorData q h M a w)))
    w z p.initial ?_
  intro i hi
  have bit := of_derivation (M := D) (x := x) .nil (mask_bit q h M j v i)
  rcases mem_or_iff.mp bit with off | on
  · ipra_derive [off,step := p.omitted i hi off]
    exact step.eqTrans (congrInst3 op (.eqRefl _) (omitted_factor G V a w off).eqSymm (.eqRefl _))
  · ipra_derive [on,step := p.selected i hi on]
    exact step.eqTrans (congrInst3 op (.eqRefl _) (chosen_factor G V a w on).eqSymm (.eqRefl _))

variable (V : PTm 2) (op : PTm 3) (G : PTm 2)

theorem principal_row_of_prefix
    (rows : ∀ v : PTm 1, lt v M ∈ theory D x → (gcd v M ≐ one) ∈ theory D x →
      ∃ P z, PrefixLabels D x V op G q h M j v a w P z) :
    principalRow V op G q h M j a w ∈ theory D x := by
  unfold principalRow
  refine (bounded_iff D x _ ?_ M).mpr ?_
  · exact ⟨trivial,trivial⟩
  intro v hv
  simp only [Fm.subst_imp,Fm.subst_eq,↓Gcd.subst_gcd,subst_labelProduct,subst_inst2,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,ConciseIPRA.PTm.subst_zero]
  refine mem_imp_iff.mpr fun unit => ?_
  simp only [one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] at unit
  obtain ⟨P,z,p⟩ := rows v hv unit
  exact p.product

theorem products_of_rows (rows : ∀ j : PTm 1, lt j c ∈ theory D x →
    neg (dvd M j) ∈ theory D x → neg (dvd M (succ j)) ∈ theory D x →
    principalRow V op G q h M j a w ∈ theory D x) :
    principalProducts V op G q h M c a w ∈ theory D x := by
  unfold principalProducts
  refine (bounded_test_iff D x _ ?_ c).mpr ?_
  · unfold principalRow
    exact .imp (.qf ⟨trivial,trivial⟩)
      (.imp (.qf ⟨trivial,trivial⟩) (.all (Syn.shift M) (.qf ⟨trivial,trivial⟩)))
  intro j hj
  simp only [Fm.subst_imp,subst_neg,dvd,Fm.subst_eq,rem,subst_ap2,subst_principalRow,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,ConciseIPRA.PTm.subst_zero,
    ConciseIPRA.PTm.subst_succ]
  exact mem_imp_iff.mpr fun hit => mem_imp_iff.mpr fun next => rows j hj hit next

#print axioms PrefixLabels.product
#print axioms principal_row_of_prefix
#print axioms products_of_rows

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
