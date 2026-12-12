import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSampleMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCompiledDimension

/-! Supply the finite density condition with a family of trial
columns indexed by class and rank. Geometry uses the complete
enumeration. The lower count can use any decodable subfamily. -/

set_option autoImplicit false
set_option maxHeartbeats 195000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborMetricProgram (chart chart_root)
open SpreadNeighborMetricProgram.Chart (subst_root subst_chains)
open SpreadNeighborShellSampling (trials density sufficient)
open SpreadNeighborIntegral (integral)
open SpreadOrthogonalProjector (gram)
open SpreadMatrixTrace (same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def trialRows (A : Program) (Z : Family) (R P seed : PTm 1) (F G : PTm 2)
    (E : PTm 1) (U H Q : PTm 2) (x D a k s : PTm n) :=
  let Y := Z.measured.compiled
  let K := chart Y R P
  let B := ((K.prepared Y A.channels seed).sized seed).compact
  let J := A.compiledProgram Z R P seed F G
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let z := pairT i (Syn.shift x)
    let p := inst1 Z.split z
    let f := inst1 Z.places (Syn.shift x)
    Primes.prime p ⋏ le (succ (num 4*f)) p ⋏
      neg (rem (inst1 Z.measured.discriminant (Syn.shift x)) p ≐ zero) ⋏
      J.localMaps Z.measured seed F G E i (Syn.shift x) ⋏
      trials B U H Q (pairT (succ i) (Syn.shift x)) ⋏
      density B Q p i f (Syn.shift x) (Syn.shift D) (Syn.shift a))

private theorem unramified_positive {d p : PTm n} (h : Γ ⊢[PRAAx] neg (rem d p ≐ zero)) :
    Γ ⊢[PRAAx] le one d := by
  ipra_rcases zero_or_succ d as z | a with [h]
  · exact .botE _ (h.impE ((congrAp2 remF z (.eqRefl _)).eqTrans (rem_zero _)))
  exact Common.one_le_of_pos a

private theorem same_shell (A B : Program) (p i f x D a : PTm n)
    (h : Γ ⊢[PRAAx] A.shell p i f x D a)
    (e : A.height = B.height) (g : A.params = B.params)
    (j : A.base.forms = B.base.forms) (n₀ : A.base.size = B.base.size)
    (b : A.counts = B.counts) : Γ ⊢[PRAAx] B.shell p i f x D a := by
  unfold shell SpreadMassSquare.shell SpreadMassOrbit.marked at h ⊢
  have w : A.classes.ambient = B.classes.ambient := by
    change A.weights = B.weights
    unfold weights den orders
    rw [e,g,j,n₀,b]
  have m : A.classes.marks = B.classes.marks := by
    change SpreadNeighborShellProgram.marks A.params A.base.forms A.base.size =
      SpreadNeighborShellProgram.marks B.params B.base.forms B.base.size
    rw [g,j,n₀]
  rw [w,m,b] at h
  exact h

theorem sampled_geometry (A : Program) (Z : Family) (R P seed : PTm 1) (F G : PTm 2)
    (E : PTm 1) (U H Q : PTm 2) (x D a k s : PTm n)
    (hm : Γ ⊢[PRAAx] le one (Z.width x))
    (hi : Γ ⊢[PRAAx] integral (inst2 Z.reference zero x) (Z.width x))
    (hg : Γ ⊢[PRAAx] same (inst2 Z.reference zero x) (gram (inst1 P x) (inst1 R x) (Z.width x))
      (Z.width x) (Z.width x))
    (hs : Γ ⊢[PRAAx] le one s)
    (ht : Γ ⊢[PRAAx] lt (k+s) (inst1 A.height x))
    (h : Γ ⊢[PRAAx] A.trialRows Z R P seed F G E U H Q x D a k s) :
    Γ ⊢[PRAAx] (A.compiledProgram Z R P seed F G).geometry Z.measured seed F G E x D a k s := by
  let Y := Z.measured.compiled
  let K := chart Y R P
  have dl : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      le one (inst1 Z.measured.discriminant (Syn.shift x))) := by
    ipra_enter [hj] using [subst_inst1]
    exact unramified_positive (h.allOpen.wk.impE hj).andE₂.andE₂.andE₁
  have hd : Γ ⊢[PRAAx] le one (inst1 Z.measured.discriminant x) := by
    ipra_elim dl at zero with [show Γ ⊢[PRAAx] lt zero s from hs] using [subst_inst1]
  have u := chart_root Y R P x (Z.reference_of_gram _ _ _ hm hi hg) hd hg
  have v := compiled_chains ((K.schedule Y A seed).sized seed) Z.measured x (Γ := Γ)
  ipra_enter [hj] with [ht,u,v] using [subst_inst1,subst_root,subst_chains]
  ipra_obtain ⟨hp,room,good,maps,row,b⟩ := h.allOpen.wk.impE hj
  have t : lt (var 0) (Syn.shift s) :: List.map Fm.shift Γ ⊢[PRAAx]
      lt (succ (Syn.shift k+var 0)) (inst1 A.height (Syn.shift x)) := by
    unfold Syn.shift
    ipra_le sl ht + sl hj
  have c := sufficient K Y A.channels seed U H Q _ (Syn.shift k+var 0) _ (Syn.shift x) _ _ u v
    t row b
  exact .andI hp (.andI room (.andI good (.andI maps
    (same_shell _ _ _ _ _ _ _ _ c rfl rfl rfl rfl rfl))))

#print axioms sampled_geometry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
