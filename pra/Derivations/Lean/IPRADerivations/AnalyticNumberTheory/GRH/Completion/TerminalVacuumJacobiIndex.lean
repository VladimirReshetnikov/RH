import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSummand
import IPRADerivations.DiophantineNumberTheory.SignedQuotientOffsets

/-! Center both halves of the finite Jacobi window by the signed
Euclidean quotient of the second torsion coordinate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiIndex

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedQuotientOffsets (mode_translate)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open GaussianFourierMomentCommonGrid (weight subst_weight)
open GaussianRationalHorner (qadd subst_qadd)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open TerminalVacuumJacobiSummand
  (sample subst_sample phaseIndex phaseOrder order_positive halfIndex wave heightShift numeratorShift sample_shift)
open TerminalVacuumSignedPhaseMod (phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.DiophantineNumberTheory.SignedQuotientOffsets (stepIndex mode subst_mode)

def paired (p q N c d : PTm n) (a b : ZT n) (j : PTm n) :=
  qadd (sample p q N c d a b (mode false N b j)) (sample p q N c d a b (mode true N b j))

theorem subst_paired {m : ℕ} (σ : Fin n → PTm m) (p q N c d : PTm n) (a b : ZT n) (j : PTm n) :
    Syn.subst σ (paired p q N c d a b j) =
      paired (Syn.subst σ p) (Syn.subst σ q) (Syn.subst σ N) (Syn.subst σ c) (Syn.subst σ d)
        (a.subst σ) (b.subst σ) (Syn.subst σ j) := by
  simp only [paired,subst_qadd,subst_sample,subst_mode]

theorem mode_shift (back : Bool) (N j : PTm n) (b v : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ZT.eq (mode back N (numeratorShift N b v) j+heightShift N v) (mode back N b j) :=
  mode_translate back N j b (heightShift N v) hN

private theorem mode_congr (p q N c d : PTm n) (a b i j : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (e : Γ ⊢[PRAAx] ZT.eq i j) :
    Γ ⊢[PRAAx] sample p q N c d a b i ≐ sample p q N c d a b j := by
  have w : Γ ⊢[PRAAx] zabs (wave N b i) ≐ zabs (wave N b j) := by
    apply zabs_congr
    simp only [wave,halfIndex,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_eq e]
  have weightRead : Γ ⊢[PRAAx] weight q (zabs (wave N b i)) (two*N) c d ≐
      weight q (zabs (wave N b j)) (two*N) c d := by
    ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q,w,.eqRefl _,.eqRefl c,.eqRefl d] using [subst_weight]
  have phaseRead : Γ ⊢[PRAAx] ZT.eq (phaseIndex N a b i-phaseIndex N a b j)
      (ZT.ofNat (phaseOrder N)*ZT.ofNat zero) := by
    apply ZT.derive
    simp only [phaseIndex,wave,halfIndex,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_ofNat,ZT.toZ_eq e]
    ipra_simps
    ring
  exact qmul_congr weightRead (phase_congr p _ _ _ _ (order_positive N hN) phaseRead)

/-- The original Gaussian and phase rows at both signed indices agree
exactly in the centered window, independently of either clock. -/
theorem paired_shift (p q N c d : PTm n) (a b u v : ZT n) (j : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] paired p q N c d (numeratorShift N a u) (numeratorShift N b v) j ≐ paired p q N c d a b j := by
  have read (back : Bool) : Γ ⊢[PRAAx]
      sample p q N c d (numeratorShift N a u) (numeratorShift N b v)
        (mode back N (numeratorShift N b v) j) ≐ sample p q N c d a b (mode back N b j) :=
    (sample_shift p q N c d a b _ u v hN).eqTrans
      (mode_congr p q N c d a b _ _ hN (mode_shift back N j b v hN))
  exact qadd_congr (read false) (read true)

#print axioms mode_shift
#print axioms paired_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiIndex
