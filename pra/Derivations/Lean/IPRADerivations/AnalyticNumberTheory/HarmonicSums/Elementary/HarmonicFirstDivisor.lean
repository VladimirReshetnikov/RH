import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicDivisionSearch
import IPRADerivations.Foundations.GeneratedModels.StoppingStage

/-! # The exact removal stage for a row

A row leaves at step t if it is occupied, has no earlier divisor
and has a quotient in the table for divisor t. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper.Division

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.StoppingStage (stops_iff)

def quotient (B : PTm 3) (t : PTm 1) : PTm 2 :=
  inst3 B (inst1 t (var 1)) (var 0) (var 1)

theorem quotient_at (B : PTm 3) (t l : PTm 1) :
    inst2 (quotient B t) l (var 0) = inst3 B t l (var 0) := by
  simp only [inst2,quotient,subst_inst3,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,inst1_var]

variable {M : PRAModel} {x : M.V} {J t : PTm 1}

theorem avoids_succ (M : PRAModel) (x : M.V) (B : PTm 3) (E l t : PTm 1) :
    avoids M x B E l (succ t) ↔
      avoids M x B E l t ∧ lt (inst3 B t l (var 0)) E ∉ theory M x := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (ipra_fact [hi] => lt_of_lt_of_le hi (le_succ_self t)),
      h t (by ipra_derive []; exact le_refl _)⟩
  · rintro ⟨none,miss⟩ i hi found
    have cases := ipra_fact [hi] => lt_or_eq_of_le (Order.le_of_lt_succ hi)
    rcases mem_or_iff.mp cases with earlier|same
    · exact none i earlier found
    · apply miss
      ipra_derive [found,same]
      exact lt_congr (congrInst3 B same (.eqRefl _) (.eqRefl _)) (.eqRefl _) found

theorem removed_iff (B : PTm 3) (E K l : PTm 1) (ht : lt t J ∈ theory M x) :
    (inst2 (stop B E K J) l (var 0) ≐ succ t) ∈ theory M x ↔
      (lt l K ∈ theory M x ∧ avoids M x B E l t) ∧ lt (inst3 B t l (var 0)) E ∈ theory M x := by
  rw [← stops_iff,live_iff B E K l (ipra_fact [ht] => le_of_lt ht),
    live_iff B E K l (t := succ t) ht,avoids_succ]
  constructor
  · rintro ⟨live,off⟩
    refine ⟨live,?_⟩
    by_contra miss
    exact off ⟨live.1,live.2,miss⟩
  · rintro ⟨live,hit⟩
    exact ⟨live,fun h => h.2.2 hit⟩

#print axioms quotient_at
#print axioms avoids_succ
#print axioms removed_iff

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper.Division
