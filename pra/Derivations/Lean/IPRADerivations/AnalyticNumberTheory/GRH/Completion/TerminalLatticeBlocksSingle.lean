import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksSurvey

/-! It suffices to find one local monic equation for the charged
product. Use the original generator samples for the pivot choice,
and the refined observations to supply the equation for the generator. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra exports
open LeanProofs.IPRA.Analysis
open Primes (prime)
open SpreadMatrixTrace (same subst_same)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (simple)
open TerminalWeightedPair (atInput)
open TerminalLatticePolynomial (annihilator exactTraces subst_annihilator subst_exactTraces)
open TerminalLatticeBlocks (surveyed_generator satisfiesMonic)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalLatticePolynomial (factors subst_factors)
open TerminalGeneratorRank (certified denominator)
open TerminalGeneratorSchedule (traces)
open TerminalTraceRecovery (subst_modulus)
open TerminalLatticeChart (refinement refined_survey same_modulus subst_checkedSurvey)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (T : PTm 1)

def productMonicNeeded (N x W : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) (scalarAt a.degree z)) ⟶
    satisfiesMonic (var 0) (dilate (directCost s τ h r (var 0) z) (Syn.shift W) (scalarAt a.degree z))
      (scalarAt a.degree z))

theorem single_monic_columns (N x H Q D A W B U L : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hg : Γ ⊢[PRAAx] traces (scalarAt T x) (scalarAt a.degree x) H Q D)
    (hd : Γ ⊢[PRAAx] le (denominator (scalarAt a.degree x) H Q) D)
    (hr : Γ ⊢[PRAAx] scalarAt a.modulus x ≐ TerminalTraceGenerator.relation (scalarAt T x) (scalarAt a.degree x))
    (hu : Γ ⊢[PRAAx] refinement (scalarAt T x) B U (scalarAt a.degree x) H Q L)
    (e : Γ ⊢[PRAAx] exactTraces (lift A (scalarAt a.degree x)) (scalarAt a.degree x)
      (scalarAt (TerminalTraceGenerator.powers T a.degree) x) (scalarAt a.degree x))
    (f : Γ ⊢[PRAAx] annihilator (atInput a x).F (lift A (scalarAt a.degree x))
      (scalarAt a.degree x) (scalarAt a.degree x))
    (z : Γ ⊢[PRAAx] same (factors (lift A (scalarAt a.degree x)) (atInput a x).D (atInput a x).G (atInput a x).Z
      (scalarAt a.degree x) (scalarAt a.degree x) ((atInput a x).auxiliary (scalarAt r x)))
      (lift W (scalarAt a.degree x)) (scalarAt a.degree x) (scalarAt a.degree x))
    (ht : Γ ⊢[PRAAx] productMonicNeeded s P τ h r a g w N x W) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g)
      (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (observationProgram a (TerminalTraceGenerator.powers T a.degree)))) N x := by
  refine monic_columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm hg hd hm e f z ?_
  have v := refined_survey _ _ _ _ _ _ _ _ hg hu
  have eq := hr.eqTrans (same_modulus _ _ _ v.andE₂)
  have sv := v.andE₁
  unfold monicNeeded
  simp only [Data.F,atInput] at f
  ipra_enter [hi,hp,bad] with [hm,f,eq,sv] using [subst_annihilator,subst_lift,subst_scalarAt,
    subst_modulus,subst_checkedSurvey,TerminalCrossScalar.subst_rows]
  exact .andI (surveyed_generator _ _ _ _ _ _ _ _ _ hp hm f eq sv)
    (((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

#print axioms single_monic_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
