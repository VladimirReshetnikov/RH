import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSignedPhaseMod
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierMomentCommonGrid

/-! The degree-one Jacobi theta series at a torsion point with
coordinates `a/N,b/N` in the principal lattice, after the Hermitian
translation factor. The characteristic is `(1/2,0)`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSummand

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder subst_remainder)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr subst_zabs)
open CharacterRootObservation (rootSample subst_rootSample)
open GaussianFourierMomentCommonGrid (weight subst_weight)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalVacuumSignedPhaseMod (phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def halfIndex (i : ZT n) := ZT.ofNat two*i+ZT.ofNat one
def wave (N : PTm n) (b i : ZT n) := ZT.ofNat N*halfIndex i+ZT.ofNat two*b
def phaseOrder (N : PTm n) := num 16*(N*N)

def phaseIndex (N : PTm n) (a b i : ZT n) : ZT n :=
  wave N b i*wave N b i + (ZT.ofNat (num 8*N)*halfIndex i*a+ZT.ofNat (num 8)*a*b)

/-- The quadratic Gaussian uses the same original finite weight as the
periodized Fourier transform. Here its real coefficient `c/d`
represents `π*Im(β)` and is independent of the phase precision. -/
def sample (p q N c d : PTm n) (a b i : ZT n) :=
  qmul (weight q (zabs (wave N b i)) (two*N) c d)
    (rootSample p (phaseOrder N) (remainder (phaseIndex N a b i) (phaseOrder N)))

def heightShift (N : PTm n) (v : ZT n) := ZT.ofNat (two*N)*v
def numeratorShift (N : PTm n) (a u : ZT n) := a+ZT.ofNat N*heightShift N u

private def wholeTurns (N : PTm n) (a b i u v : ZT n) :=
  ZT.ofNat N*(halfIndex i*u+u*heightShift N v)+u*b-v*a

ipra_subst halfIndex [ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]
ipra_subst wave [ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]
ipra_subst phaseOrder
ipra_subst phaseIndex [ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]
theorem subst_sample {m : ℕ} (σ : Fin n → PTm m) (p q N c d : PTm n) (a b i : ZT n) :
    Syn.subst σ (sample p q N c d a b i) =
      sample (Syn.subst σ p) (Syn.subst σ q) (Syn.subst σ N) (Syn.subst σ c) (Syn.subst σ d)
        (a.subst σ) (b.subst σ) (i.subst σ) := by
  simp only [sample,subst_qmul,subst_weight,subst_zabs,subst_wave,subst_rootSample,subst_phaseOrder,
    subst_remainder,subst_phaseIndex,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero]
ipra_subst heightShift [ZT.subst_mul,ZT.subst_ofNat]
ipra_subst numeratorShift [ZT.subst_add,ZT.subst_mul,ZT.subst_ofNat]

theorem order_positive (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (phaseOrder N) :=
  Common.one_le_mul _ _ (by ipra_le!) (Common.one_le_mul _ _ hN hN)

/-- Reindexing by the second coordinate of the `2N` lattice
displacement leaves the exact real exponential argument unchanged. -/
theorem wave_shift (N : PTm n) (b i v : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (wave N (numeratorShift N b v) i) (wave N b (i+heightShift N v)) := by
  ipra_lc [wave,numeratorShift,heightShift,halfIndex]

/-- The two signed phase angles differ by a whole number of turns. -/
theorem phase_shift (N : PTm n) (a b i u v : ZT n) :
    Γ ⊢[PRAAx] ZT.eq
      (phaseIndex N (numeratorShift N a u) (numeratorShift N b v) i -
        phaseIndex N a b (i+heightShift N v)) (ZT.ofNat (phaseOrder N)*wholeTurns N a b i u v) := by
  ipra_lc [phaseIndex,wave,phaseOrder,numeratorShift,heightShift,halfIndex,wholeTurns]

/-- The literal finite Gaussian and phase observations agree exactly
after changing the summation index. Observation clocks are independent. -/
theorem sample_shift (p q N c d : PTm n) (a b i u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] sample p q N c d (numeratorShift N a u) (numeratorShift N b v) i ≐
      sample p q N c d a b (i+heightShift N v) := by
  have spatial : Γ ⊢[PRAAx] weight q (zabs (wave N (numeratorShift N b v) i)) (two*N) c d ≐
      weight q (zabs (wave N b (i+heightShift N v))) (two*N) c d := by
    ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q,zabs_congr (ZT.toZ_eq (wave_shift N b i v)),.eqRefl _,.eqRefl c,.eqRefl d]
      using [subst_weight]
  exact qmul_congr spatial (phase_congr p (phaseOrder N) _ _ _ (order_positive N hN) (phase_shift N a b i u v))

#print axioms wave_shift
#print axioms phase_shift
#print axioms sample_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSummand
