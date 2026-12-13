import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicReadback

/-! The scalar tests on the initial grid now supply the
annihilator as well as the Hankel rank and exact traces. Only
the local mixed trace bounds are left to prove for the product. -/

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
open TerminalLatticeMixed (coefficientPacket rootTests coarsePrecision)
open TerminalLatticeCyclic (certified_model initial_prefix recovered_annihilator companion_power)
open TerminalGeneratorRank (denominator)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalSeparatedDeflation (separation)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (T : PTm 1)

theorem recovered_columns (N x F C H Q L : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hb : Γ ⊢[PRAAx] length (scalarAt T x) ≐ scalarAt a.degree x)
    (hh : Γ ⊢[PRAAx] le one H) (hq : Γ ⊢[PRAAx] le one Q)
    (hB : Γ ⊢[PRAAx] TerminalGeneratorHankel.images (scalarAt T x) (scalarAt a.degree x) H)
    (sep : Γ ⊢[PRAAx] separation (scalarAt T x) Q)
    (hd : Γ ⊢[PRAAx] le (denominator (scalarAt a.degree x) H Q) L)
    (c : Γ ⊢[PRAAx] coefficientPacket F (scalarAt a.degree x) C)
    (e : Γ ⊢[PRAAx] rootTests F (scalarAt T x) (scalarAt a.degree x)
      (coarsePrecision (scalarAt a.degree x) C H Q L))
    (hr : Γ ⊢[PRAAx] scalarAt a.modulus x ≐
      TerminalTraceGenerator.relation (scalarAt T x) (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] rectangleNeeded s P τ h r a g w (TerminalTraceGenerator.powers T a.degree) N x
      (lift (companion F (scalarAt a.degree x)) (scalarAt a.degree x)) (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (observationProgram a (TerminalTraceGenerator.powers T a.degree)))) N x := by
  have t := certified_model _ _ _ _ _ _ _ hd hb hh hq hB sep c e
  have eq : scalarAt (TerminalTraceGenerator.powers T a.degree) x =
      TerminalTraceGenerator.powers (scalarAt T x) (scalarAt a.degree x) := by
    simp only [scalarAt,TerminalTraceGenerator.subst_powers]
  refine rectangle_columns _ _ _ _ _ _ _ _ _ _ _ _ _ hm hm ?_ ?_ ?_ b
  · rw [eq]
    exact t.andE₁
  · rw [eq]
    exact initial_prefix _ _ _ _ t.andE₂
  · rw [show scalarAt a.F x = TerminalCrossScalar.rows (scalarAt a.modulus x) (scalarAt a.degree x) from
      TerminalCrossScalar.subst_rows (fun _ => x) _ _]
    ipra_rw [hr] using [TerminalCrossScalar.subst_rows,TerminalLatticePolynomial.subst_annihilator]
    exact recovered_annihilator _ _ _ _ _ hm t.andE₁ (companion_power _ _ hm) t.andE₂

#print axioms recovered_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
