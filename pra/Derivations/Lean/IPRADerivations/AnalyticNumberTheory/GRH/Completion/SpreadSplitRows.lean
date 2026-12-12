import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitInputs

/-! For fixed g, sum over the support and interchange the
support and dual indices. The scale (p−1)|H| clears the
two averages before either sum is reordered. -/

set_option autoImplicit false
set_option maxHeartbeats 265000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (row rowBody row_entry)
open SpreadClassMass (entry table subst_table)
open GaussianRationalFubini (rowFirst)
open GaussianRationalNaturalScale (natScale natScale_congr natScale_as_product subst_naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def restrictions (A L X Y Q : PTm 2) (p N s V H z y : PTm n) :=
  slots (indices A) Q V (survivors p N s) (data p N s z) ⋏
  vanishesOff Y Q V (survivors p N s) (data p N s z) y ⋏
  values A L Y p N s V z y ⋏ inversion X Y p N s H z y

ipra_subst restrictions

theorem cleared_entry (A L X Y : PTm 2) (p N s V H z y g i : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) (hi : Γ ⊢[PRAAx] lt i V)
    (h : Γ ⊢[PRAAx] values A L Y p N s V z y) (inv : Γ ⊢[PRAAx] inversion X Y p N s H z y) :
    let w := data p N s z
    Γ ⊢[PRAAx] GaussianRationalFubini.column (grid A L X) i (pred p * H) (pairT g w) ≐
      natScale (pred p * H) (inst2 (sample A Y) i (pairT w (groupRow p N s g y))) := by
  intro w
  ipra_specialize h at i as v with [hi]
    using [values,subst_belongs,subst_affine,subst_affineRank,SpreadClassMass.subst_unitPhase]
  ipra_rcases v as ⟨ha,hu,hv⟩
  have avg := moved_inversion _ _ _ _ _ _ _ _ _ _ f (word_belongs _ _ _ _ f hg) ha inv
  have e := entry_comparison X Y p N s (inst2 A i z) g (inst2 L i z) H z y f ha hg hu hv avg
  exact (grid_column A L X p N s g z i H f.andE₁).eqTrans
    (e.eqTrans (natScale_congr (.eqRefl _) (sample_at A Y p N s g y z i).eqSymm))

theorem cleared_row (A L X Y Q : PTm 2) (p N s V H z y g : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) (h : Γ ⊢[PRAAx] restrictions A L X Y Q p N s V H z y) :
    let D := pred p * H
    let G := survivors p N s
    let t := table G (parameters p N s) y
    Γ ⊢[PRAAx] rowFirst (grid A L X) D V (pairT g (data p N s z)) ≐
      natScale D (row (entry Y conjugate) g G t) := by
  intro D G t
  unfold restrictions at h
  ipra_rcases h as ⟨m,off,v,avg⟩
  have e := support_sum A Y Q p N s V g y z m off
  refine (GaussianRationalFubini.fubini _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (natScale_congr (.eqRefl D) e)
  refine Prf.eqTrans ?_ (natScale_as_product _ _).eqSymm
  unfold D
  ipra_qsum_congr [hi] with [f,hg,v,avg] using [subst_data,subst_groupRow,subst_field,
    subst_survivors,subst_naturalPoint,subst_values,subst_inversion]
  exact (cleared_entry _ _ _ _ _ _ _ _ _ _ _ _ _ f hg hi v avg).eqTrans (natScale_as_product _ _)

#print axioms cleared_entry
#print axioms cleared_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
