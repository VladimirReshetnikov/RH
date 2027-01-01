import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPairedLabels
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingUniformFibres
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionInvariant

/-! # Source-table colour fibres for paired labels

Use R consecutive rows per group. The fibre of every column is the
block belonging to its group. This proves both directions of the
source-table coverage condition, independently of the height horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniformFibres

open_ipra
open LeanProofs.IPRA.Analysis.GaussianFillingAction
  (assignedDimensions subst_assignedDimensions paired paired_assigned uniformRowColours
   uniformColumnColours uniformFibres subst_uniformRowColours subst_uniformColumnColours
   subst_uniformFibres uniform_dimension uniform_listed uniform_member)
open LeanProofs.IPRA.Analysis.GaussianFillingBlocks (groups subst_groups)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open SourceCoefficientReductionInvariant (sourceFibreSound columnFibreSound)
open SpreadMassFibers (covers subst_covers)
open TerminalFillingProductAction (subst_dimension)
open TerminalSourceColourCoverage (sourceFibreComplete columnFibreComplete)
open TerminalSourceFamilyTable (shape horizon columns rowColours columnColours subst_shape subst_columns
  subst_rowColours subst_columnColours)
open TerminalSourceRawFibreMarking (fibre_representative_of_entry subst_fibreRepresentative)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g : PTm 2} {D d M R y : PTm n}

def uniformShape (g : PTm 2) (d M R y L : PTm n) :=
  shape L d (uniformRowColours M R) (uniformColumnColours g d y)

ipra_subst uniformShape [subst_shape,subst_uniformRowColours,subst_uniformColumnColours]

theorem uniform_horizon (g : PTm 2) (d M R y L : PTm n) :
    Γ ⊢[PRAAx] horizon (uniformShape g d M R y L) ≐ L :=
  (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)

theorem uniform_columns (g : PTm 2) (d M R y L : PTm n) :
    Γ ⊢[PRAAx] columns (uniformShape g d M R y L) ≐ d :=
  (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)

theorem uniform_rows (g : PTm 2) (d M R y L : PTm n) :
    Γ ⊢[PRAAx] rowColours (uniformShape g d M R y L) ≐ uniformRowColours M R :=
  (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)

theorem uniform_tags (g : PTm 2) (d M R y L : PTm n) :
    Γ ⊢[PRAAx] columnColours (uniformShape g d M R y L) ≐ uniformColumnColours g d y :=
  (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)

theorem uniform_complete (L : PTm n) (c : Γ ⊢[PRAAx] covers g d M y)
    (a : Γ ⊢[PRAAx] assignedDimensions g D (groups M R) d y) :
    Γ ⊢[PRAAx] sourceFibreComplete D (uniformFibres g d R y) (uniformShape g d M R y L) (M*R) := by
  unfold sourceFibreComplete columnFibreComplete
  ipra_enter [hk,hj,colour] with [c,a] using [subst_covers,subst_assignedDimensions,subst_groups,
    subst_uniformShape,subst_uniformFibres,subst_entry,subst_dimension,subst_fibreRepresentative,
    subst_columns,subst_rowColours,subst_columnColours]
  have h := lt_congr (.eqRefl _) (uniform_columns _ _ _ _ _ _) hk
  ipra_rw [uniform_rows,uniform_tags] at colour using [subst_entry]
  have listed := uniform_listed h hj colour
  exact fibre_representative_of_entry _ _ _ _
    (lt_congr (.eqRefl _) (uniform_dimension c a h).eqSymm listed.andE₁) listed.andE₂

theorem uniform_sound (L : PTm n) (c : Γ ⊢[PRAAx] covers g d M y)
    (a : Γ ⊢[PRAAx] assignedDimensions g D (groups M R) d y) :
    Γ ⊢[PRAAx] sourceFibreSound D (uniformFibres g d R y) (uniformShape g d M R y L) (M*R) := by
  unfold sourceFibreSound columnFibreSound
  ipra_enter [hk,hi] with [c,a] using [subst_covers,subst_assignedDimensions,subst_groups,
    subst_uniformShape,subst_uniformFibres,subst_entry,subst_dimension,
    subst_columns,subst_rowColours,subst_columnColours]
  have h := lt_congr (.eqRefl _) (uniform_columns _ _ _ _ _ _) hk
  ipra_rw [uniform_rows,uniform_tags] using [subst_entry]
  exact uniform_member c h (lt_congr (.eqRefl _) (uniform_dimension c a h) hi)

theorem paired_complete (L : PTm n) (c : Γ ⊢[PRAAx] covers g d M y)
    (a : Γ ⊢[PRAAx] assignedDimensions g D (groups M R) d y) :
    Γ ⊢[PRAAx] sourceFibreComplete (paired g D d R y) (uniformFibres g d R y)
      (uniformShape g d M R y L) (M*R) :=
  uniform_complete L c (paired_assigned R a)

theorem paired_sound (L : PTm n) (c : Γ ⊢[PRAAx] covers g d M y)
    (a : Γ ⊢[PRAAx] assignedDimensions g D (groups M R) d y) :
    Γ ⊢[PRAAx] sourceFibreSound (paired g D d R y) (uniformFibres g d R y)
      (uniformShape g d M R y L) (M*R) :=
  uniform_sound L c (paired_assigned R a)

#print axioms subst_uniformShape
#print axioms uniform_horizon
#print axioms uniform_columns
#print axioms uniform_rows
#print axioms uniform_tags
#print axioms uniform_complete
#print axioms uniform_sound
#print axioms paired_complete
#print axioms paired_sound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniformFibres
