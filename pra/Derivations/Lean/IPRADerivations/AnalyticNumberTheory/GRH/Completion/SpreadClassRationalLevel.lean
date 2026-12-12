import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassTorus
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassLocalLevel

/-! Apply the rational row counts to a trace after averaging it
over the nonzero scalar conjugations. The original trace may have
nonreal entries. The averaging is only used for the mass bound. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass.Lines

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianPositiveRealArithmetic (positive positive_congr)
open SpreadClassPairing (central coeff character meanEnergy)
open SpreadProjectionPairing (orthogonal)
open SpreadLevelScale (coefficient Level)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Lines)

def phaseTrace (Y V p r t : PTm 2) (N G J x y : PTm n) :=
  selection r (pred J) G (args G x y) y ⋏
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    readPhase (Syn.shift J) (inst2 t (var 0) (Syn.shift y))
      (torusSum Y p r (Syn.shift G) (Syn.shift J) (Syn.shift x) (Syn.shift y) (var 0))
      (inst2 V (var 0) (Syn.shift y)))

theorem trace_mass (Y V p q r t : PTm 2) (N G J x y z : PTm n)
    (hg : Γ ⊢[PRAAx] le one G)
    (hc : Γ ⊢[PRAAx] central coeff p q N G x y)
    (h : Γ ⊢[PRAAx] a.checks V p N G x y J z)
    (trace : Γ ⊢[PRAAx] phaseTrace Y V p r t N G J x y) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint two) (meanEnergy Y p N G x y)) := by
  have act : Γ ⊢[PRAAx] action p q a.multiply a.divide N G x y := by
    unfold action
    ipra_enter [hi]
    exact .andI (hc.allOpen.wk.impE hi).andE₁ (h.andE₂.andE₂.allOpen.wk.impE hi).andE₁
  have avg := torus_sample Y V p r t N G J x y h.andE₁ trace.andE₁ trace.andE₂
  have e := sample_energy _ _ _ _ _ _ _ _ _ _ _ _ hg act avg
  exact positive_congr (qsub_congr (.eqRefl _) e) (a.mass _ _ _ _ _ _ _ _ _ hg hc h)

theorem rational_level (s : Level n) (V r t : PTm 2) (b d J z : PTm n) :
    let k := coefficient b
    let x := pairT k s.projection
    let y := pairT d s.input
    (Γ ⊢[PRAAx] le one s.size) → (Γ ⊢[PRAAx] le one s.group) →
    (Γ ⊢[PRAAx] orthogonal s.projection s.size) →
    (Γ ⊢[PRAAx] central coeff s.perm s.inv s.size s.group x y) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint two) (qmul (naturalPoint (k*k)) (cell s.projection zero zero)))) →
    (Γ ⊢[PRAAx] a.checks V s.perm s.size s.group x y J z) →
    (Γ ⊢[PRAAx] phaseTrace (character s.matrices) V s.perm r t s.size s.group J x y) →
    (Γ ⊢[PRAAx] s.tests b d) := by
  intro k x y hn hg hp hc hd h trace
  have est := a.trace_mass _ _ _ _ _ _ _ _ _ _ _ _ hg hc h trace
  exact .andI hn (.andI hg (.andI hp (.andI hc (.andI hd est))))

#print axioms rational_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass.Lines
