import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiIndex

/-! A vertical step inside a quotient interval keeps both signed
Fourier index addresses. The native radial and phase reads respect
this exact integer equality. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCentredModes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_congr)
open GaussianEulerDecayMesh (observation observation_numerator_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalVacuumJacobiGaugeCoordinates (base holomorphicIndex radialSquare)
open TerminalVacuumJacobiGaugeSamples (holomorphicSample rotation)
open TerminalVacuumJacobiIndex (mode)
open TerminalVacuumJacobiSummand (wave halfIndex phaseOrder order_positive)
open TerminalVacuumSignedPhaseMod (phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem same_mode (back : Bool) (N j : PTm n) (b b' : ZT n)
    (same : Γ ⊢[PRAAx] ZT.eq (quotient b N) (quotient b' N)) :
    Γ ⊢[PRAAx] ZT.eq (mode back N b j) (mode back N b' j) := by
  ipra_lc [mode] -ZT.toZ_eq same

theorem radial_congr (q N c H D : PTm n) (b i j : ZT n)
    (same : Γ ⊢[PRAAx] ZT.eq i j) :
    Γ ⊢[PRAAx] observation (c*radialSquare N H b i) D q ≐
      observation (c*radialSquare N H b j) D q := by
  have w := zabs_congr (Γ := Γ) (u := wave N b i) (v := wave N b j) (by
    simp only [wave,halfIndex,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq same])
  exact observation_numerator_congr _ _ D q
    (congrMul (.eqRefl c) (congrAdd (congrMul w w) (.eqRefl _)))

theorem sample_congr (p q N c e H : PTm n) (a b i j : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (same : Γ ⊢[PRAAx] ZT.eq i j) :
    Γ ⊢[PRAAx] holomorphicSample p q N c e H a b i ≐ holomorphicSample p q N c e H a b j := by
  have phaseEq : Γ ⊢[PRAAx] ZT.eq (holomorphicIndex N a b i-holomorphicIndex N a b j)
      (ZT.ofNat (phaseOrder N)*ZT.ofNat zero) := by
    apply ZT.derive
    simp only [holomorphicIndex,base,halfIndex,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_ofNat,ZT.toZ_eq same]
    ipra_simps
    ring
  exact qmul_congr (radial_congr q N c H _ b i j same)
    (phase_congr p _ _ _ _ (order_positive N hN) phaseEq)

#print axioms same_mode
#print axioms sample_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCentredModes
