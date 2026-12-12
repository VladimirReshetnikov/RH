import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSinglePhaseMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTorusPairing

/-! Read the inversion phase as the bilinear contraction of the
translation digits and the supplied lattice form. Columns are indexed
by the lattice shift, and rows by the position on the dual quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePhase

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open CharacterRootObservation (rootSample subst_rootSample)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadFrequencyPairing (dot subst_dot)
open TerminalVacuumPhaseWord (exponent exponent_at reference subst_exponent)
open TerminalVacuumTorusPairing (digitBody frequency frequency_at frequencyBody frequency_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (P D z j r : PTm n) := pairT (pairT P D) (pairT z (pairT j r))

def term (B : PTm 2) (P D z j r i : PTm n) :=
  dot digitBody B D (pairT P j) (pairT i z)*digit P r i

def body (B : PTm 2) : PTm 2 :=
  let parameters := fstT (var 1)
  let rows := sndT (var 1)
  term B (fstT parameters) (sndT parameters) (fstT rows) (fstT (sndT rows)) (sndT (sndT rows)) (var 0)

def contraction (B : PTm 2) (P D z j r : PTm n) := ap2 (sumF (body B)) D (data P D z j r)

ipra_subst data
ipra_subst term [subst_dot,subst_digit]
ipra_subst contraction

theorem body_at (B : PTm 2) (P D z j r i : PTm n) :
    Γ ⊢[PRAAx] inst2 (body B) i (data P D z j r) ≐ term B P D z j r i := by
  ipra_eval [body,data,subst_term]

/-- Construction of the frequency vector leaves the actual double
bilinear sum unchanged before reducing it modulo the conductor. -/
theorem exponent_read (B : PTm 2) (P D z j r : PTm n) :
    Γ ⊢[PRAAx] exponent P D (frequency B P D z j) r ≐ contraction B P D z j r := by
  unfold exponent contraction
  apply sum_congr_bounded
  ipra_enter [hi] using [TerminalVacuumPhaseWord.subst_data,subst_data,TerminalVacuumTorusPairing.subst_frequency]
  let S (a : PTm n) := Syn.shift a
  let i : PTm (n+1) := var 0
  exact (exponent_at (S P) (frequency B (S P) (S D) (S z) (S j)) (S r) i).eqTrans
    ((congrMul (frequency_at B (S P) (S D) (S z) (S j) i hi) (.eqRefl _)).eqTrans
      (body_at B (S P) (S D) (S z) (S j) (S r) i).eqSymm)

/-- At the indexed matrix cell the literal phase is sampled from the
full contraction in the two coordinate words. -/
theorem sample_at (B u : PTm 2) (p P D z x j r : PTm n) :
    let y := TerminalVacuumTorusPairing.data P D z x
    Γ ⊢[PRAAx] inst3 (TerminalVacuumSinglePhaseMatrix.body (frequencyBody B) u) j r
        (TerminalVacuumTorusAverage.data p P D y) ≐
      qmul (inst2 u j y) (rootSample p P (rem (contraction B P D z j r) P)) := by
  intro y
  refine (TerminalVacuumSinglePhaseMatrix.body_at (frequencyBody B) u p P D j r y).eqTrans ?_
  unfold TerminalVacuumSinglePhaseMatrix.entry reference
  apply qmul_congr (.eqRefl _)
  have eq : Γ ⊢[PRAAx] exponent P D (inst2 (frequencyBody B) j y) r ≐ contraction B P D z j r := by
    refine Prf.eqTrans ?_ (exponent_read B P D z j r)
    ipra_congr (exponent (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl P,.eqRefl D,frequency_body_at B P D z x j,.eqRefl r] using [subst_exponent]
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,.eqRefl P,congrAp2 remF eq (.eqRefl P)] using [subst_rootSample]

#print axioms exponent_read
#print axioms sample_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePhase
