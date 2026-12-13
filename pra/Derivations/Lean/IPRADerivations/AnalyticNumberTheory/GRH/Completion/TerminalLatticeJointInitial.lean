import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointSpectrum

/-! The residual on the initial grid fixes the integer model and
proves the rank bound. Only the annihilator and the local mixed
rectangles remain on the algebraic side of this column test. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra exports
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalIndexedMatrix (lift)
open TerminalIndexedCompanion (companion)
open TerminalLatticeJoint (spectral_data demand)
open TerminalLatticeMixed (eigen coefficientPacket rootTests companion_entries eigen_of_roots)
open TerminalLatticePolynomial (annihilator)
open GaussianCharacteristicFactorBounds (entryBounds)
open RationalDeterminantPrimeIntegral (integerMatrix)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalSeparatedDeflation (separation)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (T : PTm 1)

theorem eigen_columns (N x X C H Q : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hb : Γ ⊢[PRAAx] length (scalarAt T x) ≐ scalarAt a.degree x)
    (hh : Γ ⊢[PRAAx] le one H) (hq : Γ ⊢[PRAAx] le one Q)
    (hB : Γ ⊢[PRAAx] TerminalGeneratorHankel.images (scalarAt T x) (scalarAt a.degree x) H)
    (sep : Γ ⊢[PRAAx] separation (scalarAt T x) Q)
    (hx : Γ ⊢[PRAAx] integerMatrix X (scalarAt a.degree x))
    (ha : Γ ⊢[PRAAx] entryBounds (lift X (scalarAt a.degree x)) (scalarAt a.degree x) C)
    (e : Γ ⊢[PRAAx] eigen (scalarAt T x) X (scalarAt a.degree x) (demand (scalarAt a.degree x) C H Q))
    (f : Γ ⊢[PRAAx] annihilator (scalarAt a.F x) (lift X (scalarAt a.degree x))
      (scalarAt a.degree x) (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] rectangleNeeded s P τ h r a g w (TerminalTraceGenerator.powers T a.degree) N x
      (lift X (scalarAt a.degree x)) (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (observationProgram a (TerminalTraceGenerator.powers T a.degree)))) N x := by
  have y := spectral_data _ _ _ _ _ _ hb hh hq hB sep hx ha e
  have eq : scalarAt (TerminalTraceGenerator.powers T a.degree) x = TerminalTraceGenerator.powers (scalarAt T x) (scalarAt a.degree x) := by
    simp only [scalarAt,TerminalTraceGenerator.subst_powers]
  refine rectangle_columns _ _ _ _ _ _ _ _ _ _ _ _ _ hm hm ?_ ?_ f b
  · rw [eq]
    exact y.andE₁
  · rw [eq]
    exact y.andE₂

theorem root_rectangle_columns (N x F C H Q : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hb : Γ ⊢[PRAAx] length (scalarAt T x) ≐ scalarAt a.degree x)
    (hh : Γ ⊢[PRAAx] le one H) (hq : Γ ⊢[PRAAx] le one Q)
    (hB : Γ ⊢[PRAAx] TerminalGeneratorHankel.images (scalarAt T x) (scalarAt a.degree x) H)
    (sep : Γ ⊢[PRAAx] separation (scalarAt T x) Q)
    (c : Γ ⊢[PRAAx] coefficientPacket F (scalarAt a.degree x) C)
    (e : Γ ⊢[PRAAx] rootTests F (scalarAt T x) (scalarAt a.degree x)
      (demand (scalarAt a.degree x) (one+C) H Q))
    (f : Γ ⊢[PRAAx] annihilator (scalarAt a.F x)
      (lift (companion F (scalarAt a.degree x)) (scalarAt a.degree x)) (scalarAt a.degree x) (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] rectangleNeeded s P τ h r a g w (TerminalTraceGenerator.powers T a.degree) N x
      (lift (companion F (scalarAt a.degree x)) (scalarAt a.degree x)) (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (observationProgram a (TerminalTraceGenerator.powers T a.degree)))) N x := by
  have a₀ := companion_entries _ _ _ c
  have u : Γ ⊢[PRAAx] le one (demand (scalarAt a.degree x) (one+C) H Q) :=
    Common.one_le_mul _ _ (Common.one_le_succ _) (le_trans (Common.one_le_succ _) (le_add_left _ _))
  exact eigen_columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm hb hh hq hB sep a₀.andE₁ a₀.andE₂
    (eigen_of_roots _ _ _ _ hb u e) f b

#print axioms eigen_columns
#print axioms root_rectangle_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
