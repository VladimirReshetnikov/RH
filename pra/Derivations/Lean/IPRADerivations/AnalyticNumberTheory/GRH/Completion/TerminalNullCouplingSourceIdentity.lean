import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceReadout

/-! State the source polynomial identity before applying the transpose. A single identity covers all output labels and coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)
open LiftDual (projected subst_projected)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  coordinateBody coordinate_body_at)
open MinorSubst (volume subst_volume)
open TerminalFillingKronecker (labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceTermValue (a : FamilyNetwork n) (H b d A J L r X : PTm n) :=
  let U := volume a.Q b a.m
  let V := selectedValues a.p a.degree a.S H X a.Q b a.m a.edges a.forward A L
  let T := liftPacket a.p a.degree a.S H
  liftMul a.p a.degree a.S H (poweredValues a.p a.degree a.S H (unit T) J V L)
    (monomial a.p a.degree a.S H X (degreeCounts (succ d) r U) U)

theorem subst_sourceTermValue {m : ℕ} (σ : Fin n → PTm m) (a : FamilyNetwork n)
    (H b d A J L r X : PTm n) :
    Syn.subst σ (sourceTermValue a H b d A J L r X) =
      sourceTermValue (mapNetwork σ a) (Syn.subst σ H) (Syn.subst σ b) (Syn.subst σ d)
        (Syn.subst σ A) (Syn.subst σ J) (Syn.subst σ L) (Syn.subst σ r) (Syn.subst σ X) := by
  simp only [sourceTermValue,subst_network_degree,subst_liftMul,subst_liftPacket,subst_unit,
    subst_monomial,subst_poweredValues,subst_selectedValues,subst_degreeCounts,subst_volume,PTm.subst_succ]
  rfl

namespace SourceTerms

variable (s : SourceTerms) (a : FamilyNetwork 1)

/-- The source identity uses only the coupling polynomials and the monomial.
It quantifies over all assignments before any choice of output label or coordinate. -/
def atAllInputs (H b d J : PTm 1) : Fm PTm 2 :=
  let v := ReplayLinear.extend a
  let U := volume a.Q b a.m
  Fm.all (readSource a.p a.degree a.S H d U s.coefficients (Syn.shift (Syn.shift J))
      (Syn.shift (Syn.shift (var 0))) (Syn.shift (var 0)) (var 0) ≐
    sourceTermValue (ReplayLinear.extend v) (Syn.shift (Syn.shift H)) (Syn.shift (Syn.shift b))
      (Syn.shift (Syn.shift d)) (Syn.shift s.edges) (Syn.shift s.powers)
      (Syn.shift s.length) (Syn.shift s.prefactor) (var 0))

def evaluates (H b d J : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift s.size) ⟶ s.atAllInputs a H b d J)

theorem read_input {Δ : List (Fm PTm 2)} (H b d J : PTm 1) (X : PTm 2)
    (e : Δ ⊢[PRAAx] s.atAllInputs a H b d J) :
    Δ ⊢[PRAAx] readSource a.p a.degree a.S H d (volume a.Q b a.m) s.coefficients (Syn.shift J)
      (Syn.shift (var 0)) (var 0) X ≐
      sourceTermValue (ReplayLinear.extend a) (Syn.shift H) (Syn.shift b) (Syn.shift d)
        s.edges s.powers s.length s.prefactor X := by
  have h := e.allE X
  simp only [Fm.subst_eq,subst_readSource,subst_sourceTermValue,Syn.subst_inst_shift,
    Syn.subst_var,Syn.inst_zero] at h
  have u : mapNetwork (Syn.inst X) (ReplayLinear.extend (ReplayLinear.extend a)) =
      ReplayLinear.extend a := by
    simp only [mapNetwork,ReplayLinear.extend,Syn.subst_inst_shift]
  rw [u] at h
  exact h

end SourceTerms

#print axioms subst_sourceTermValue
#print axioms SourceTerms.read_input

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
