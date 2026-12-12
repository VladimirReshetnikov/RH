import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborColumnImage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborChartPrograms

/-! Reverse membership in the local lattice is equivalent to the
two computed image tests on integral columns. The place program
reads the stage from the oriented record. The column address is
independent and may refer to either a forward map or a dual lift. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLocalMembership

open_ipra
open SpreadNeighborRankWeights.Program (localPrime localRank local_prime local_rank all_bases)
open SpreadNeighborBasisChange (Basis)
open SpreadNeighborBasisProgram (prepared source)
open SpreadNeighborCodeExt (localBasis)
open SpreadNeighborBasisProducts (maps changed)
open SpreadNeighborCongruence (accepts)
open SpreadNeighborIntegral (lattice subst_column)
open SpreadNeighborLocalChart (image images included subst_image)
open SpreadNeighborLocalMap (subst_hits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def basis (B : Basis) (S : PTm 1) := localBasis (prepared B (localPrime S) localRank)

def chart (B : Basis) (S : PTm 1) (u w : PTm 2) :=
  SpreadNeighborBasisProducts.split (basis B S) u w

def first (B : Basis) (S : PTm 1) (u : PTm 2) :=
  SpreadNeighborPositivePreimage.vector (basis B S) (source B.row (localPrime S) localRank) u

def second (B : Basis) (S : PTm 1) (w : PTm 2) :=
  SpreadNeighborNegativePreimage.vector (basis B S) w

def readers (B : Basis) (S : PTm 1) (u w : PTm 2) :=
  maps (basis B S) (first B S u) (second B S w)

theorem across_places (B : Basis) (S : PTm 1) (u w : PTm 2) (i x d f s : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 S (pairT i x)))
    (h : Γ ⊢[PRAAx] accepts (chart B S u w) (inst1 S (pairT i x)) i f
      (pairT d (pairT (succ i) x)) s) :
    Γ ⊢[PRAAx] image (chart B S u w) (readers B S u w) (inst1 S (pairT i x)) i f
      (pairT d (pairT (succ i) x)) s := by
  ipra_enter [hl] with [hp] using [Fermat.subst_prime,subst_inst1,subst_hits]
  have a := h.allOpen.wk.impE hl
  simp only [Syn.shift,subst_pairT,subst_inst1,PTm.subst_succ] at a
  exact SpreadNeighborColumnImage.at_place B u w (localPrime S) localRank (var 0)
    (Syn.shift d) (Syn.shift s) hp (local_prime S _ _ _ _) (local_rank _ _ _ _)
      (local_prime S _ _ _ _) (local_rank _ _ _ _) a

theorem across_columns (B : Basis) (S : PTm 1) (u w : PTm 2) (i x d f N y X : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 S (pairT i x)))
    (h : Γ ⊢[PRAAx] lattice (chart B S u w) (inst1 S (pairT i x)) i f N
      (pairT d (pairT (succ i) x)) y X) :
    Γ ⊢[PRAAx] images (chart B S u w) (readers B S u w) (inst1 S (pairT i x)) i f N
      (pairT d (pairT (succ i) x)) y X := by
  refine .andI h.andE₁ ?_
  ipra_enter [ht] with [hp] using [Fermat.subst_prime,subst_inst1,subst_column,subst_image]
  have a := h.andE₂.allOpen.wk.impE ht
  simp only [Syn.shift,subst_pairT,subst_inst1,PTm.subst_succ] at a
  exact across_places B S u w _ _ _ _ _ hp a

theorem equivalent (B : Basis) (S : PTm 1) (u w : PTm 2) (i x d f N y X : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 S (pairT i x))) :
    let p := inst1 S (pairT i x)
    let z := pairT d (pairT (succ i) x)
    let L := lattice (chart B S u w) p i f N z y X
    let T := images (chart B S u w) (readers B S u w) p i f N z y X
    Γ ⊢[PRAAx] (L ⟶ T) ⋏ (T ⟶ L) := by
  intro p z L T
  refine .andI (.impI (across_columns B S u w i x d f N y X hp.wk Prf.hyp0)) (.impI ?_)
  refine included hp.wk (Prf.wk ?_) Prf.hyp0
  have h := all_bases B S i x d f hp
  unfold p z
  ipra_enter [hl] with [hp] using [Fermat.subst_prime,subst_inst1,
    SpreadNeighborLocalMap.subst_compatible]
  have a := h.allOpen.wk.impE hl
  simp only [Syn.shift,subst_pairT,subst_inst1,PTm.subst_succ] at a
  exact changed (basis B S) u w (first B S u) (second B S w) _ _ _ hp a.andE₁ a.andE₂

#print axioms equivalent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLocalMembership
