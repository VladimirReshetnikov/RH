import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParitySlice

/-! The complete finite parity rectangle is a determinant of two independent Gaussian columns. The two intervals may have different origins and lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityRectangle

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

def outer : PTm 2 := data (fstT (var 1)) (pairT (var 0) (sndT (var 1)))
def rectangleF := nameF sliceF outer
def rectangle (B d L M N K : PTm n) (a b r s : ZT n) :=
  data K (pairT N (params B d L M a b r s))
ipra_subst rectangle [subst_params]

theorem outer_at (j N p : PTm n) :
    Γ ⊢[PRAAx] inst2 outer j (pairT N p) ≐ data N (pairT j p) := by
  simp only [outer,inst2,GaussianNamedFiniteSumFamily.subst_data,subst_fstT,subst_sndT,
    subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrPairT (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))

theorem factor_at (B d L M N j : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent sliceF (linearF modeF (columnF false))
      (inst2 outer j (pairT N (params B d L M a b r s)))
      (linear modeF (columnF false) (inst2 (modeBody true) j (key B d M r s))
        (inst2 (modeBody true) j (key B d M a b)) (column B d L N a b) (column B d L N r s)) := by
  have l := linear_congr modeF (columnF false) (mode_at (Γ := Γ) true B d M j r s)
    (mode_at true B d M j a b) (.eqRefl (column B d L N a b)) (.eqRefl (column B d L N r s))
  refine cross_data_congr _ _ _ _ _ _ (outer_at j N _).eqSymm l.eqSymm ?_
  refine cross_trans _ _ _ _ _ _ (TerminalVacuumJacobiSigmaParitySlice.sum B d L M N j a b r s hB hd) ?_
  exact second _ _ _ _ _ _ (column_name false B d L N a b hB hd)
    (section_name true B d a b ⟨j,M⟩ hB hd) (column_name false B d L N r s hB hd)
      (section_name true B d r s ⟨j,M⟩ hB hd)

def determinantF := minorF (columnF false) (columnF true)
def determinantData (B d L M N K : PTm n) (a b r s : ZT n) :=
  minor (columnF false) (columnF true) (column B d L N a b) (column B d M K a b)
    (column B d L N r s) (column B d M K r s)
ipra_subst determinantData [minor,subst_column]

theorem sum (B d L M N K : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent rectangleF determinantF
      (rectangle B d L M N K a b r s) (determinantData B d L M N K a b r s) := by
  have rows : Γ ⊢[PRAAx] terms sliceF modeF (columnF false) outer (modeBody true) K
      (pairT N (params B d L M a b r s)) (key B d M r s) (key B d M a b)
      (column B d L N a b) (column B d L N r s) := by
    unfold terms
    ipra_enter [_hj] with [hB,hd] using [subst_params,subst_key,subst_column]
    exact factor_at _ _ _ _ _ _ _ _ _ _ hB hd
  have x := modes_regular true B d M K r s hB hd
  have y := modes_regular true B d M K a b hB hd
  have v := column_name false B d L N a b hB hd
  have w := column_name false B d L N r s hB hd
  have z := TerminalVacuumJacobiSigmaParityLineSum.sum _ _ _ _ _ _ _ _ _ _ _ x y v w rows
  exact cross_trans _ _ _ _ _ _ z (cross_symm _ _ _ _
    (second _ _ _ _ _ _ v (regular _ _ _ _ y) w (regular _ _ _ _ x)))

theorem regular_det (B d L M N K : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN determinantF (determinantData B d L M N K a b r s) :=
  TerminalVacuumJacobiSigmaParityMinor.regular _ _ _ _ _ _
    (column_name false _ _ _ _ _ _ hB hd) (column_name true _ _ _ _ _ _ hB hd)
    (column_name false _ _ _ _ _ _ hB hd) (column_name true _ _ _ _ _ _ hB hd)

#print axioms outer_at
#print axioms factor_at
#print axioms sum
#print axioms regular_det

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityRectangle
