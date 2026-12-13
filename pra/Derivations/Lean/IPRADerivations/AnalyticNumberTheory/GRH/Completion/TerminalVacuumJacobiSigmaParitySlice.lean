import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityTable

/-! Sum the Fourier pair in the even index and factor the resulting column from the minor. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParitySlice

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm cross_refl cross_data_congr)
open GaussianNameRingLaws (negativeF negativeData negative_fast)
open GaussianNamedFiniteProductFamily (regularRows regular_at)
open GaussianNamedFiniteProductFamilyCongruence (equalRows)
open GaussianNamedFiniteSumFamily (nameF data regular)
open GaussianNamedFiniteSumFamilyCongruence (family_sum_cross)
open TerminalVacuumJacobiSigmaParityMinor (minorF minor)
open TerminalVacuumJacobiSigmaParityWaves (modeF)
open TerminalVacuumJacobiSigmaParityPair (frequencyTerm)
open TerminalVacuumJacobiSigmaParityBlock (block blockF section_name determinant)
open TerminalVacuumJacobiSigmaParityCodes (subst_frequencyTerm subst_block)
open TerminalVacuumJacobiSigmaParityLift (point_congr)
open TerminalVacuumJacobiSigmaParityModes (key subst_key modeBody mode_at modes_regular columnF column column_name subst_column)
open TerminalVacuumJacobiSigmaParityLinear (first second linear linearF)
open TerminalVacuumJacobiSigmaParityLineSum (linear_congr terms)
open TerminalVacuumJacobiSigmaParityTable (table params subst_params table_at sliceF slice subst_slice)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factor_at (B d L M i j : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent blockF (linearF modeF modeF)
      (inst2 table i (pairT j (params B d L M a b r s)))
      (linear modeF modeF (inst2 (modeBody false) i (key B d L a b))
        (inst2 (modeBody false) i (key B d L r s))
        (frequencyTerm true B d r s ⟨j,M⟩) (frequencyTerm true B d a b ⟨j,M⟩)) := by
  have l := linear_congr modeF modeF (mode_at (Γ := Γ) false B d L i a b)
    (mode_at false B d L i r s) (.eqRefl (frequencyTerm true B d r s ⟨j,M⟩))
      (.eqRefl (frequencyTerm true B d a b ⟨j,M⟩))
  refine cross_data_congr _ _ _ _ _ _ (table_at B d L M i j a b r s).eqSymm l.eqSymm ?_
  refine cross_trans _ _ _ _ _ _ (determinant B d a b r s ⟨i,L⟩ ⟨j,M⟩ hB hd) ?_
  exact first modeF modeF _ _ _ _ (section_name false B d a b ⟨i,L⟩ hB hd)
    (section_name true B d a b ⟨j,M⟩ hB hd) (section_name false B d r s ⟨i,L⟩ hB hd)
      (section_name true B d r s ⟨j,M⟩ hB hd)

theorem sum (B d L M N j : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent sliceF (minorF (columnF false) modeF)
      (slice B d L M N j a b r s)
      (minor (columnF false) modeF (column B d L N a b) (frequencyTerm true B d a b ⟨j,M⟩)
        (column B d L N r s) (frequencyTerm true B d r s ⟨j,M⟩)) := by
  have rows : Γ ⊢[PRAAx] terms blockF modeF modeF table (modeBody false) N
      (pairT j (params B d L M a b r s)) (key B d L a b) (key B d L r s)
      (frequencyTerm true B d r s ⟨j,M⟩) (frequencyTerm true B d a b ⟨j,M⟩) := by
    unfold terms
    ipra_enter [_hi] with [hB,hd] using [subst_params,subst_key,subst_frequencyTerm]
    exact factor_at _ _ _ _ _ _ _ _ _ _ hB hd
  have x := modes_regular false B d L N a b hB hd
  have y := modes_regular false B d L N r s hB hd
  have v := section_name true B d r s ⟨j,M⟩ hB hd
  have w := section_name true B d a b ⟨j,M⟩ hB hd
  have z := TerminalVacuumJacobiSigmaParityLineSum.sum _ _ _ _ _ _ _ _ _ _ _ x y v w rows
  exact cross_trans _ _ _ _ _ _ z (cross_symm _ _ _ _
    (first _ _ _ _ _ _ (regular _ _ _ _ x) w (regular _ _ _ _ y) v))

#print axioms factor_at
#print axioms sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParitySlice
