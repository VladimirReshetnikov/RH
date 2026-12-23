import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingCoordinateSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerClearedRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaExponentialRead

/-! # Project the actual normalized jet after evaluation in the tower

Use the corrected exponential to identify the full numerator vector.
The rational source only has to agree with one linear reading shared
by every word. Its other coordinates need not vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalJetExponential (scales)
open HeckeColengthResidueSums (scalarVector)
open MinorSubst (degreeWord volume)
open Primes (prime)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem raw_product_of_entries (gen : Generated M x) (s : SourcePlan) (b d j F q R S A B : PTm 1)
    (Z : PTm 2) (hq : le one q ∈ theory M x)
    (rows : ∀ i : PTm 1, lt i F ∈ theory M x →
      (entry (s.rawVector a b d j F Z) i ≐ entry (monicMul q F R S A B) i) ∈ theory M x) :
    (s.rawVector a b d j F Z ≐ monicMul q F R S A B) ∈ theory M x := by
  let Y := monicMul q F R S A B
  let C := scalarVector q F one Y
  have norm : (C ≐ Y) ∈ theory M x := by
    ipra_derive [hq]
    exact Coefficients.one_product q F R S A B hq
  have all : Fm.all (lt (var 0) (Syn.shift F) ⟶
      entry (Syn.shift (s.rawVector a b d j F Z)) (var 0) ≐
      entry (Syn.shift C) (var 0)) ∈ theory M x := by
    rw [all_iff gen]
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_entry,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    intro i hi
    change lt i F ∈ theory M x at hi
    change (entry (s.rawVector a b d j F Z) i ≐ entry C i) ∈ theory M x
    ipra_derive [norm,row := rows i hi]
    exact row.eqTrans (entry_congr norm.eqSymm (.eqRefl _))
  ipra_derive [all,norm]
  exact (raw_equal_congr s a b d j F C Z ⟨_,_,rfl⟩ all).eqTrans norm

theorem finite_of_projected_tower (gen : Generated M x)
    (b F G N f D I E c C S T U V d W Λ P Y A l u : PTm 1) (Gt : PTm 2)
    (hp : prime a.p ∈ theory M x) (perm : a.permutation ∈ theory M x)
    (hd : le one d ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (proj : towerProjection a b F G N f D I E c S T U V d Λ P ∈ theory M x)
    (src : (Y ≐ towerClearedSource a b d F N f D c S U W P) ∈ theory M x)
    (hl : lt l F ∈ theory M x) (hu : le one u ∈ theory M x) (unit : neg (dvd a.p u) ∈ theory M x)
    (rows :
      let q := pw a.p (d+d)
      let L := volume a.Q b a.m
      let R := towerRelation a d F N f D U
      let X := towerParameter a d F N f D c S U
      ∀ j : PTm 1, degreeWord d L j d ∈ theory M x →
        projectedRead a.p D d F R S X A l u (inst2 Gt j (var 0))
          (monicMul q F R S (degreeFactor q F R S X V D d)
            (entry Y (FiniteSeries.wordIndex d L j d))) ∈ theory M x) :
    finiteSource a (theory M x) b D d Gt := by
  let q := pw a.p (d+d)
  let L := volume a.Q b a.m
  let R := towerRelation a d F N f D U
  let X := towerParameter a d F N f D c S U
  let W' := towerWords a b F G N f D I E c C S zero U V d W Λ P
  let s := plan a b d F R S V W' Λ
  let Z := s.numerators a.p D d F R S X
  have hq := ipra_fact [hp,hd] => (double_precision a.p d hp hd).andE₁
  have lift := ipra_fact [hp,perm,hd,proj] =>
    tower_network_lift a b F G N f D I E c S T U V zero d W Λ P hp perm hd proj
  have hF := ipra_fact [lift] => lift.andE₁
  have hR := ipra_fact [lift] => lift.andE₂.andE₁
  have root := ipra_fact [lift] => lift.andE₂.andE₂.andE₁
  have exp := word_exponential_read a gen b D d F R S X V W' Λ hp perm hq hF hR
  refine finite_of_projection a s b D d F R S X U A l u Gt hp
    (ipra_fact [hs] => hs.andE₁) hq hF hR root hl hu unit
    (ipra_fact [hp] => plan_fits a b d F R S V W' Λ hp) ?_
  intro j w
  have read : (s.rawVector a b d j F Z ≐ monicMul q F R S (degreeFactor q F R S X V D d)
      (entry Y (FiniteSeries.wordIndex d L j d))) ∈ theory M x := by
    refine raw_product_of_entries a gen s b d j F q R S _ _ Z
      (ipra_fact [hq] => le_trans Common.one_le_two hq) ?_
    intro i hi
    ipra_derive [hp,perm,hd,hs,proj,src,w,hi,row := exp j i w hi]
    have tr := tower_network_read a b F G N f D I E c C S T U V zero d W Λ P j i hp perm hd hs proj
    have clr := tower_cleared_source_read a b F G N f D I E c S T U V d Λ W P j i hp proj w
    have rd := clr.eqTrans (normalized_read_congr a.p D d L F R S X V _ Y j i src.eqSymm)
    exact (coefficient_eq a b D d F R S X V W' Λ j i hi).eqTrans
      ((tr.eqTrans row).eqSymm.eqTrans rd)
  ipra_derive [read,row := rows j w]
  exact projected_read_congr read.eqSymm row

#print axioms raw_product_of_entries
#print axioms finite_of_projected_tower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
