import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.CosetDiscrepancy
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.DilationAtIndex
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # A sublattice count from dilations and cosets

At the larger cutoff cv, partition the full count among c cosets.
If each count differs from V by at most J, then V differs from
the full count at v by at most the sum of J and the two dilation
errors. The index c does not multiply the final error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.LatticeCount

open_ipra
open LeanProofs.IPRA.Foundations
open CloseExtrema (close)
open GeneratedModels (theory)
open GeneratedModels.TermHull (bounded_iff)
open ModelCompleteness (PRAModel)

def partition (M : PRAModel) (x : M.V) (c R : PTm 1) (P : PTm 1 → Prop) : Prop :=
  ∃ (f : PTm 2) (y : PTm 1), (R ≐ ap2 (sumF f) c y) ∈ theory M x ∧
    ∀ i, lt i c ∈ theory M x → P (inst2 f i y)

def sublattice (M : PRAModel) (x : M.V) (S : PTm 1 → PTm 1) (d v B J V : PTm 1) : Prop :=
  ∃ c, le one c ∈ theory M x ∧ dilationError M x S d (c*v) B ∧
    partition M x c (S (c*v)) (fun t => close J t V ∈ theory M x)

variable {M : PRAModel} {x : M.V} {S : PTm 1 → PTm 1} {c R d v A B J V : PTm 1}

theorem partition.bound {P : PTm 1 → Prop} (parts : partition M x c R P)
    (rows : ∀ t, P t → close J t V ∈ theory M x) :
    close (c*J) R (c*V) ∈ theory M x := by
  obtain ⟨f,y,total,values⟩ := parts
  have all := (bounded_iff M x (close (Syn.shift J) (inst2 f (var 0) (Syn.shift y)) (Syn.shift V))
    ⟨trivial,trivial⟩ c).mpr (by
      simp only [close,Fm.subst_and,subst_le,PTm.subst_add,subst_inst2,Syn.subst_var,Syn.inst_zero,
        Syn.subst_inst_shift]
      exact fun i hi => rows _ (values i hi))
  ipra_derive [all,total]
  have h := cosets f all
  exact .andI (le_congr total.eqSymm (.eqRefl _) h.andE₁)
    (le_congr (.eqRefl _) (congrAdd total.eqSymm (.eqRefl _)) h.andE₂)

theorem sublattice.bound (part : sublattice M x S d v B J V)
    (base : dilationError M x S d v A) (mono : increasing M x S) (hd : le one d ∈ theory M x) :
    close (A+B+J) V (S v) ∈ theory M x := by
  obtain ⟨c,hc,full,cosets⟩ := part
  ipra_derive [hc,scale := base.at_index full mono hd hc,split := cosets.bound (fun _ h => h)]
  exact subtable hc scale split

#print axioms partition.bound
#print axioms sublattice.bound

end LeanProofs.IPRA.Analysis.LatticeCount
