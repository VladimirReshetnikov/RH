import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableDecision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceVectorSize

/-! Test for the existence of an invariant lattice only at the exceptional primes. Keep the same pivot program and deadline. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalLatticeSource (integers subst_integers)
open TerminalLatticeBlocks (satisfiesMonic ascending subst_ascending)
open TerminalLatticeSpan (extend nonsingular representation subst_monic)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalIndexedCompanion (unit subst_unit companion subst_companion)
open TerminalLatticeCyclic (local_generator replace_product initial_prefix exact_moments integer_rank annihilates)
open TerminalIndexSplit (chargedAction subst_chargedAction charged_central charged_matrix charged_vector
  vectorWitness arithmeticTable arithmetic_at primeRectangle sourceOperator)
open TerminalLatticeDescent (settled limit bounded)
open TerminalTraceRecovery (hankel)
open TerminalIndexSplit (pivotChoice clock clock_at observationProgram observation_at all_pivot pivotNeeded)
open TerminalStandardBasis (simple)
open TerminalLatticeSource (normalized_input)
open TerminalLatticeSample (admissible charges localProducer cutoff fixed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2)

def needed (N x : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) (scalarAt a.degree z)) ⟶
    admits (var 0) (chargedAction s τ h r a (var 0) z) (scalarAt a.degree z))

theorem columns (N x : PTm n) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (i : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] needed s P τ h r a g w N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (observationProgram a (arithmeticTable a)))) N x := by
  refine all_pivot _ _ _ _ _ _ _ _ _ _ _ ?_
  unfold pivotNeeded
  ipra_enter [hi,hp,bad] with [hm,i,rank] using [subst_scalarAt,subst_integers,TerminalEulerRank.subst_test]
  ipra_scope p sh Δ shifting [x]
  rw [clock_at,observation_at]
  exact (decides s τ h r a p x' hp hm i rank).iffMp (((b.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

variable (d : TerminalTraceGram.Data 1) (L k : PTm 1)

def lattices :=
  let f := fixed d L r
  needed s P τ h r f g w (cutoff s P τ h k r f g w) (var 0 : PTm 1)

theorem places {Δ : List (Fm PTm 1)}
    (ha : Δ ⊢[PRAAx] admissible d) (hc : Δ ⊢[PRAAx] charges s h k)
    (v : Δ ⊢[PRAAx] lattices s P τ h r g w d L k) :
    Δ ⊢[PRAAx] (localProducer s P τ h k r (fixed d L r) g w).localTests r s := by
  let f := fixed d L r
  unfold admissible at ha
  ipra_rcases ha as ⟨hm,int,rank⟩
  have z : Δ ⊢[PRAAx] le one (scalarAt f.degree (var 0)) ⋏
      integers (scalarAt f.modulus (var 0)) (scalarAt f.degree (var 0)) ⋏
      TerminalEulerRank.test (scalarAt f.modulus (var 0)) (scalarAt f.degree (var 0)) := by
    simp only [TerminalGainPrice.at_variable]
    exact normalized_input _ _ hm int rank
  unfold charges at hc
  ipra_rcases hc as ⟨t,l,u,x,y⟩
  have cap := TerminalIndexEffective.bound s P τ h k t l u x y
  have b := columns s P τ h r f g w (cutoff s P τ h k r f g w) (var 0)
    z.andE₁ z.andE₂.andE₁ z.andE₂.andE₂ v
  exact TerminalEffectiveColumns.checked _ _ _ _ _ _ _ _ _ _ _ _ _ cap b

#print axioms columns
#print axioms places

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
