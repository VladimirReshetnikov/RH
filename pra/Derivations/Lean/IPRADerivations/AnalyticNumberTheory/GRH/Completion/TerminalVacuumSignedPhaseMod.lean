import IPRADerivations.DiophantineNumberTheory.SignedEuclidean
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootObservation

/-! Phase indices of opposite signs can be compared by an exact signed
multiple of the root order. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumSignedPhaseMod

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (euclidean quotient remainder)
open CharacterRootObservation (rootSample subst_rootSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- The actual signed division program computes the same residue on
indices whose signed difference is a multiple of the modulus. -/
theorem same_residue (P : PTm n) (a b k : ZT n) (hP : Γ ⊢[PRAAx] le one P)
    (e : Γ ⊢[PRAAx] ZT.eq (a-b) (ZT.ofNat P*k)) :
    Γ ⊢[PRAAx] remainder a P ≐ remainder b P := by
  let h := k + quotient b P - quotient a P
  have ha := euclidean a P hP
  have hb := euclidean b P hP
  have common : Γ ⊢[PRAAx] P*h.neg+remainder a P ≐ P*h.pos+remainder b P := by
    have ea := ZT.toZ_eq ha.andE₁
    have eb := ZT.toZ_eq hb.andE₁
    have ed := ZT.toZ_eq e
    apply deriveNat
    simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_ofNat] at ea eb ed
    have eh : ZT.toZ Γ h = ZT.toZ Γ k + ZT.toZ Γ (quotient b P) - ZT.toZ Γ (quotient a P) := by
      simp only [h,ZT.toZ_add,ZT.toZ_sub]
    change 𝔞(h.pos) - 𝔞(h.neg) = _ at eh
    ipra_simps
    linear_combination -ea + eb + ed - 𝔞(P)*eh
  exact (euclid_unique common ha.andE₂ hb.andE₂).andE₂

theorem phase_congr (p P : PTm n) (a b k : ZT n) (hP : Γ ⊢[PRAAx] le one P)
    (e : Γ ⊢[PRAAx] ZT.eq (a-b) (ZT.ofNat P*k)) :
    Γ ⊢[PRAAx] rootSample p P (remainder a P) ≐ rootSample p P (remainder b P) := by
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,.eqRefl P,same_residue P a b k hP e] using [subst_rootSample]

#print axioms same_residue
#print axioms phase_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumSignedPhaseMod
