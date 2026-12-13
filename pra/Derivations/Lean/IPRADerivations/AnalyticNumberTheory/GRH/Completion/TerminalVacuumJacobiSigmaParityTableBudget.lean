import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityTableError

/-! Bound every cell of the gauged observation comparison by a single cost independent of the observation clock. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTableBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaParityIndex (column)
open TerminalVacuumJacobiSigmaParityPair (frequencyTerm)
open TerminalVacuumJacobiSigmaParityBlock (blockF block determinant)
open TerminalVacuumJacobiSigmaParityMinor (minorF minor)
open TerminalVacuumJacobiSigmaParityCommon (original original_name)
open TerminalVacuumJacobiSigmaParityWaves (modeF)
open TerminalVacuumJacobiSigmaParityGauged (scalarF scalar scalar_name base_name factor)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianNameArithmetic (multiplyModulus)
open GaussianNameEquivalence (cross_diagonal_at)
open GaussianNameRingLaws (multiply_sample_error)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumJacobiSigmaParityNativeMinor (entry entry_name restore)
open TerminalVacuumJacobiSigmaParityNativeProgram (payload)
open TerminalVacuumJacobiSigmaParityObservations (observations observed_at)
open TerminalVacuumJacobiSigmaParityTable (table params table_at)
open GaussianNameBounds (U subst_U)
open GaussianNamedFiniteProductFamily (radius family_radius_at subst_radius)
open GaussianRationalFubini (rowBody row_entry)
open GaussianRationalDistanceOrder (distance_radius_mono_same)
open TerminalVacuumJacobiSigmaParityNativeProgram (plane plane_at)
open TerminalVacuumJacobiSigmaParityTableError (inputs cost comparison)
open TerminalVacuumJacobiSigmaParityRank (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source := rowBody (plane false)
def weights : PTm 2 :=
  radius blockF source (fstT (var 1)) (pairT (var 0) (sndT (var 1)))
def mass (D x : PTm n) := ap2 (sumF weights) D (pairT D x)

theorem weights_at (D i x : PTm n) :
    Γ ⊢[PRAAx] inst2 weights i (pairT D x) ≐ radius blockF source D (pairT i x) := by
  simp only [inst2,weights,subst_radius,subst_fstT,subst_pairT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold radius
  exact congrAp2 _ (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))

theorem bound (B d L t u : PTm n) (a b r s : ZT n)
    (ht : Γ ⊢[PRAAx] lt t (count L)) (hu : Γ ⊢[PRAAx] lt u (count L)) :
    Γ ⊢[PRAAx] le (U blockF (entry B d a b r s ⟨t,L⟩ ⟨u,L⟩))
      (mass (count L) (inputs B d L a b r s)) := by
  let x := inputs B d L a b r s
  have h := family_radius_at blockF source _ (pairT t x) _ hu
  have z := term_le_sum weights (x := pairT (count L) x) ht
  have e : Γ ⊢[PRAAx] inst2 source u (pairT t x) ≐ entry B d a b r s ⟨t,L⟩ ⟨u,L⟩ :=
    (row_entry _ _ _ _).eqTrans (plane_at false (two*B) d L t u (halfAddress B (a+r)) (b+s)
      (halfAddress B (a-r)) (b-s))
  refine le_congr ?_ (.eqRefl _) (le_trans h (le_congr (weights_at _ _ _) (.eqRefl _) z))
  ipra_congr (U blockF (var 0) : PTm 1) with [e] using [subst_U]

def budget (B d L : PTm n) (a b r s : ZT n) :=
  U scalarF (scalar B b s)+mass (count L) (inputs B d L a b r s)+one+two

theorem uniform (B d L t u j : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ht : Γ ⊢[PRAAx] lt t (count L)) (hu : Γ ⊢[PRAAx] lt u (count L)) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (ap2 scalarF j (scalar B b s))
        (inst2 observations u (pairT t (pairT j (inputs B d L a b r s)))))
      (ap2 blockF j (inst2 table t (pairT u (params B d L L a b r s))))
      (budget B d L a b r s) (unit j) := by
  have z := bound B d L t u a b r s ht hu
  refine distance_radius_mono_same (unit_positive _) ?_ (comparison B d L t u j a b r s hB hd)
  exact add_le_add₂ (add_le_add₂ (add_le_add₂ (le_refl _) z) (le_refl _)) (le_refl _)

#print axioms weights_at
#print axioms bound
#print axioms uniform

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTableBudget
