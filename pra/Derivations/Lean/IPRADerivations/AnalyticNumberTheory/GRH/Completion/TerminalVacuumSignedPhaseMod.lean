import IPRADerivations.DiophantineNumberTheory.SignedRemainders
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.RootObservation

/-! Phase indices of opposite signs can be compared by an exact signed
multiple of the root order. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumSignedPhaseMod

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder)
open CharacterRootObservation (rootSample subst_rootSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (same_residue)

theorem phase_congr (p P : PTm n) (a b k : ZT n) (hP : Γ ⊢[PRAAx] le one P)
    (e : Γ ⊢[PRAAx] ZT.eq (a-b) (ZT.ofNat P*k)) :
    Γ ⊢[PRAAx] rootSample p P (remainder a P) ≐ rootSample p P (remainder b P) := by
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,.eqRefl P,same_residue P a b k hP e] using [subst_rootSample]

#print axioms phase_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumSignedPhaseMod
