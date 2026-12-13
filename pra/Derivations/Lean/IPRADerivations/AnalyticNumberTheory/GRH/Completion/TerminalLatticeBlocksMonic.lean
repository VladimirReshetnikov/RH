import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksEquations

/-! Use two monic equations on the original unit columns to
supply every exceptional test of the determinant program. -/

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
open TerminalLatticeBlocks (monic_basis satisfiesMonic)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalLatticePolynomial (factors subst_factors)
open TerminalGeneratorRank (certified denominator)
open TerminalGeneratorSchedule (traces)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (T : PTm 1)

def monicNeeded (N x A W d : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) (scalarAt a.degree z)) ⟶
    satisfiesMonic (var 0) (Syn.shift A) (Syn.shift d) ⋏
    satisfiesMonic (var 0) (dilate (directCost s τ h r (var 0) z) (Syn.shift W) (Syn.shift d)) (Syn.shift d))

theorem monic_columns (N x H Q D A W d : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hg : Γ ⊢[PRAAx] traces (scalarAt T x) (scalarAt a.degree x) H Q D)
    (hd : Γ ⊢[PRAAx] le (denominator (scalarAt a.degree x) H Q) D)
    (hs : Γ ⊢[PRAAx] le one d)
    (e : Γ ⊢[PRAAx] exactTraces (lift A d) d (scalarAt (TerminalTraceGenerator.powers T a.degree) x)
      (scalarAt a.degree x))
    (f : Γ ⊢[PRAAx] annihilator (atInput a x).F (lift A d) d (scalarAt a.degree x))
    (z : Γ ⊢[PRAAx] same (factors (lift A d) (atInput a x).D (atInput a x).G (atInput a x).Z
      d (scalarAt a.degree x) ((atInput a x).auxiliary (scalarAt r x))) (lift W d) d d)
    (ht : Γ ⊢[PRAAx] monicNeeded s P τ h r a g w N x A W d) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g)
      (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (observationProgram a (TerminalTraceGenerator.powers T a.degree)))) N x := by
  refine conjugate_columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm hg hd e f ?_
  unfold conjugatesNeeded
  simp only [Data.D,Data.G,Data.Z,Data.pairing,Data.auxiliary,atInput] at z
  ipra_enter [hi,hp,bad] with [hs,z] using [subst_same,subst_factors,subst_lift,subst_scalarAt,
    TerminalLocalPair.subst_scalar,TerminalCrossGram.subst_gram,TerminalCrossScalar.subst_rows]
  have t := ((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  exact monic_basis _ _ _ _ _ _ _ _ _ _ hp hs z t.andE₁ t.andE₂

#print axioms monic_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
