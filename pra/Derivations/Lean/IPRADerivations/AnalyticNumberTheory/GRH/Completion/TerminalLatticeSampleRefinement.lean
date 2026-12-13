import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFrameFloor

/-! The observation mesh is monotone in the requested accuracy.
This allows an inverse bound to be fixed in advance and verified
on the resulting data. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalGeneratorSchedule (resolution)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem stage_mono (F P m : PTm n) {D T : PTm n} (h : Γ ⊢[PRAAx] le D T) :
    Γ ⊢[PRAAx] le (stage F P m D) (stage F P m T) :=
  mul_le_mul_left _ (mul_le_mul_left _ (add_le_add₂ (le_refl _) h))

private theorem read_mesh (F m L D i : PTm n) :
    Γ ⊢[PRAAx] inst2 meshBody i (pairT (pairT F m) (pairT D L)) ≐
      stage F (entry L i) m D := by
  ipra_eval [meshBody]

theorem mesh_mono (F m L : PTm n) {D T : PTm n} (h : Γ ⊢[PRAAx] le D T) :
    Γ ⊢[PRAAx] le (mesh F m L D) (mesh F m L T) := by
  refine add_le_add₂ (mul_le_mul_left _ h) ?_
  ipra_sum_le [hi] with [h]
  exact le_congr (read_mesh _ _ _ _ _).eqSymm (read_mesh _ _ _ _ _).eqSymm
    (stage_mono _ _ _ h)

theorem charge_mono (m H Q : PTm n) {p q : PTm n} (h : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] le (TerminalGeneratorSchedule.charge m H Q p)
      (TerminalGeneratorSchedule.charge m H Q q) := by
  have a : Γ ⊢[PRAAx] le (resolution Q p) (resolution Q q) := add_le_add₂ (le_refl _) h
  exact add_le_add₂ (add_le_add₂ (le_refl _) a)
    (Common.succ_le_succ (mul_le_mul_left _ (pw_le_pw m a)))

theorem inverseDemand_mono (m E : PTm n) {H V : PTm n} (h : Γ ⊢[PRAAx] le H V) :
    Γ ⊢[PRAAx] le (inverseDemand m H E) (inverseDemand m V E) :=
  Common.succ_le_succ (mul_le_mul_right _ (mul_le_mul_left _ (mul_le_mul_right _ h)))

#print axioms stage_mono
#print axioms mesh_mono
#print axioms charge_mono
#print axioms inverseDemand_mono

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
