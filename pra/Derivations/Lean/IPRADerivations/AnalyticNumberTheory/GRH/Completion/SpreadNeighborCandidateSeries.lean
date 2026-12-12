import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCandidateCharts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborProgramSeries

/-! Volume reduction on an unfiltered collection of candidates.
No choice of representatives, automorphisms, orientations, marked
columns, inverse weights or transport permutations is required.
The hypotheses still include the finite geometric witnesses of the
maps and a lower count on the enumerated square shell. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts volume)
open SpreadLinkReserve (reserve)
open SpreadBesselFactorials (series)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def candidate (A : Program) (split : PTm 1) (x D f a i : PTm n) :=
  let p := inst1 split (pairT i x)
  let J := inst1 A.install.counts (pairT i x)
  Primes.prime p ⋏ le (succ (num 4*f)) p ⋏
    A.atlasTests p i f J (pairT (succ i) x) ⋏ A.install.shell p i f x D a

def candidates (A : Program) (split : PTm 1) (x D f a k s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶ A.candidate split (Syn.shift x) (Syn.shift D)
    (Syn.shift f) (Syn.shift a) (Syn.shift k+var 0))

variable {A : Program} {split : PTm 1} {x D f a k s ρ P Q : PTm n}

theorem prepare (h : Γ ⊢[PRAAx] A.frames x)
    (ht : Γ ⊢[PRAAx] lt (k+s) (inst1 A.height x))
    (c : Γ ⊢[PRAAx] A.candidates split x D f a k s) :
    Γ ⊢[PRAAx] A.install.rows split x D f a k s := by
  ipra_enter [hi] with [h,ht] using [subst_frames,subst_inst1]
  ipra_obtain ⟨hp,room,v,r⟩ := c.allOpen.wk.impE hi
  exact .andI hp (.andI room (.andI (from_candidates h (by ipra_le sl ht + sl hi) hp v) r))

theorem volume_of_candidates (W : PTm n) (h : Γ ⊢[PRAAx] A.frames x)
    (hk : Γ ⊢[PRAAx] le one k) (ht : Γ ⊢[PRAAx] lt (k+(two*ρ+one)) (inst1 A.height x))
    (hf : Γ ⊢[PRAAx] le one f) (hd : Γ ⊢[PRAAx] le one D)
    (clock : Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ)))
    (c : Γ ⊢[PRAAx] A.candidates split x D f a k (two*ρ+one)) :
    Γ ⊢[PRAAx] volume P Q k f ρ (inst2 A.install.total k x*reserve f (lifts ρ))
      (inst2 A.install.total (k+(two*ρ+one)) x) (series k (pred (lifts ρ))) :=
  measured (A := A.install) W (compact_frames h) hk ht hf hd clock (prepare h ht c)

#print axioms volume_of_candidates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
