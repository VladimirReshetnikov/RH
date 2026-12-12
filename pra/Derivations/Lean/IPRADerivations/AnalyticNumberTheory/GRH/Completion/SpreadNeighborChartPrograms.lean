import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBasisProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborReverseLabel

/-! Install rank, split prime and basis dimensions at the two
different addresses of a chart. At the complement only the stage
matters. At a local place we skip both the place and the oriented
record to find that same stage. The local change matrix works at
all places, without bounds on either address. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborIntegralBasis (Basis shape)
open SpreadNeighborBasisProgram (prepared)
open SpreadNeighborCodeExt (localBasis)
open SpreadNeighborFiniteChart (localBases)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localPrime (split : PTm 1) : PTm 1 :=
  inst1 split (inst1 previous (sndT (sndT (var 0))))

def localRank : PTm 1 :=
  fstT (inst1 previous (sndT (sndT (var 0))))

def integralChart (B : Basis) (split dim : PTm 1) : Basis :=
  let p := inst1 split (inst1 previous (sndT (var 0)))
  {B with size := inst1 dim (sndT (var 0)), modulus := p*p}

def chartsFor (A : Program) (split : PTm 1) : Program :=
  {A with base := {A.base with
    basis := integralChart A.base.basis split A.base.size
    change := prepared A.base.change (localPrime split) localRank}}

theorem local_prime (split : PTm 1) (i x d l : PTm n) :
    Γ ⊢[PRAAx] inst1 (localPrime split) (pairT l (pairT d (pairT (succ i) x))) ≐
      inst1 split (pairT i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![pairT l (pairT d (pairT (succ i) x))] (localPrime split) ≐ _
  simp only [localPrime,subst_inst1,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw* [snd_pair,previous_at] using [subst_inst1]

theorem local_rank (i x d l : PTm n) :
    Γ ⊢[PRAAx] inst1 localRank (pairT l (pairT d (pairT (succ i) x))) ≐ i := by
  change Γ ⊢[PRAAx] Syn.subst ![pairT l (pairT d (pairT (succ i) x))] localRank ≐ _
  simp only [localRank,subst_fstT,subst_inst1,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw* [snd_pair,previous_at,fst_pair] using [subst_inst1]

theorem integral_shape (B : Basis) (split dim : PTm 1) (i x t : PTm n) :
    let y := pairT (succ i) x
    let p := inst1 split (pairT i x)
    Γ ⊢[PRAAx] shape (integralChart B split dim) (inst1 dim y) (p*p) (pairT t y) := by
  intro y p
  unfold shape
  change Γ ⊢[PRAAx] (Syn.subst ![pairT t y] (inst1 dim (sndT (var 0))) ≐ _) ⋏
    (Syn.subst ![pairT t y] (inst1 split (inst1 previous (sndT (var 0))) *
      inst1 split (inst1 previous (sndT (var 0)))) ≐ _)
  simp only [y,p,subst_inst1,subst_sndT,PTm.subst_mul,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw* [snd_pair,previous_at] using [subst_inst1]
  exact .andI (.eqRefl _) (.eqRefl _)

theorem all_bases (H : SpreadNeighborBasisChange.Basis) (split : PTm 1) (i x d f : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 split (pairT i x))) :
    Γ ⊢[PRAAx] localBases (localBasis (prepared H (localPrime split) localRank))
      (inst1 split (pairT i x)) i f (pairT d (pairT (succ i) x)) := by
  ipra_enter [hl] with [hp] using [Fermat.subst_prime,subst_inst1]
  exact SpreadNeighborBasisProgram.ready H (var 0) (Syn.shift d) (pairT (succ (Syn.shift i)) (Syn.shift x)) hp
    (local_prime split _ _ _ _) (local_rank _ _ _ _)
    (local_prime split _ _ _ _) (local_rank _ _ _ _)

#print axioms integral_shape
#print axioms all_bases

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
