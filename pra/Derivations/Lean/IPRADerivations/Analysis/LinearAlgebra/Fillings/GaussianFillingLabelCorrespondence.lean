import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelConversion
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelMap

/-! # Flat and paired labels give mutually compatible filling diagrams

A single conversion vector suffices for every slot, even when several
slots share a group or use different heights. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianFillingBlocks (groups subst_groups)
open SpreadMassFibers (covers subst_covers)
open TerminalFillingDiagramRows (same_shape_at)
open TerminalFillingProductAction (dimension subst_dimension subst_sameColumnShape)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g : PTm 2} {D d M R y k i j : PTm n}

theorem conversion_at (c : Γ ⊢[PRAAx] covers g d M y)
    (a : Γ ⊢[PRAAx] assignedDimensions g D (groups M R) d y) (hk : Γ ⊢[PRAAx] lt k d)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry D k))) (hj : Γ ⊢[PRAAx] lt j (dimension (entry D k))) :
    let P := slotLabel (paired g D d R y) k i j
    let F := slotLabel (labelled g D (groups M R) d M y) k i j
    Γ ⊢[PRAAx] entry (pairedFromFlat M R) F ≐ P ⋏ entry (flatFromPaired M R) P ≐ F := by
  have hp : Γ ⊢[PRAAx] lt (inst2 g k y) M := by
    ipra_elim c at k with [hk] using [covers,subst_inst2]
  have m := assigned_dimension_at a hk
  have u := lt_congr (.eqRefl _) m hi
  have v := lt_congr (.eqRefl _) m hj
  have f := labelled_at c a hk hi hj
  have p := paired_at g R y hk hi hj
  exact .andI ((entry_congr (.eqRefl _) f).eqTrans ((pairedFromFlat_at hp u v).eqTrans p.eqSymm))
    ((entry_congr (.eqRefl _) p).eqTrans ((flatFromPaired_at hp u v).eqTrans f.eqSymm))

theorem pairedFromFlat_map (c : Γ ⊢[PRAAx] covers g d M y)
    (a : Γ ⊢[PRAAx] assignedDimensions g D (groups M R) d y) :
    Γ ⊢[PRAAx] labelMap (pairedFromFlat M R) (paired g D d R y) (labelled g D (groups M R) d M y) d := by
  have s := paired_shape (Γ := Γ) g D d R y
  dsimp only [labelMap,labelMapAt]
  ipra_enter [hk,hi,hj] with [c,a,s] using [subst_covers,subst_assignedDimensions,subst_groups,
    subst_sameColumnShape,subst_slotLabel,subst_paired,subst_labelled,subst_pairedFromFlat,
    subst_dimension,subst_entry]
  have m := (same_shape_at _ _ _ _ s hk).andE₁
  exact (conversion_at c a hk (lt_congr (.eqRefl _) m hi) (lt_congr (.eqRefl _) m hj)).andE₁

theorem flatFromPaired_map (c : Γ ⊢[PRAAx] covers g d M y)
    (a : Γ ⊢[PRAAx] assignedDimensions g D (groups M R) d y) :
    Γ ⊢[PRAAx] labelMap (flatFromPaired M R) (labelled g D (groups M R) d M y) (paired g D d R y) d := by
  have s := labelled_shape (Γ := Γ) g D (groups M R) d M y
  dsimp only [labelMap,labelMapAt]
  ipra_enter [hk,hi,hj] with [c,a,s] using [subst_covers,subst_assignedDimensions,subst_groups,
    subst_sameColumnShape,subst_slotLabel,subst_paired,subst_labelled,subst_flatFromPaired,
    subst_dimension,subst_entry]
  have m := (same_shape_at _ _ _ _ s hk).andE₁
  exact (conversion_at c a hk (lt_congr (.eqRefl _) m hi) (lt_congr (.eqRefl _) m hj)).andE₂

#print axioms conversion_at
#print axioms pairedFromFlat_map
#print axioms flatFromPaired_map

end LeanProofs.IPRA.Analysis.GaussianFillingAction
