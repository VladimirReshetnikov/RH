import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexOrbit

/-! # Uniform local tests from a single trace expansion

The projected character fixes the weights at all primes. The same
nonzero factor normalizes the expansion and determines the lift of
the source matrix. Only the tests on the bases, the measurement and
the restricted lift still depend on the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Primes (prime)
open RationalCyclicAction (traceExpansion subst_traceExpansion weightedProjection_reciprocal
  ramifiedScale_reciprocal)
open RationalDivision (reciprocal)
open RationalIndependentColumns (idempotent subst_idempotent)
open RationalIntegralProjection (traceWeights traceWeights_action)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matMul)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalProjectedEnergy (preserves subst_preserves leftAction subst_leftAction ProjectionData OrbitTests)
open RationalLocalClearing (Readout)
open SpreadColumnBasis (listInputs scalarMoves scalarTest)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure LocalFrame (n : ℕ) where
  target : Readout n
  C : PTm n
  Q : PTm n
  level : LevelMap n
  aug : Augmentation n

namespace LocalFrame

def tests (a : LocalFrame n) (I : Index n) (U : PTm 2)
    (p S q c Y X k f J z B R L m N y V s : PTm n) :=
  let T := scalarMoves S q c z f B
  let F := scalarTest p S q c a.C a.Q k f z B
  listInputs p S q c Y X a.C a.Q k f J B ⋏ a.target.checks U p R L m N y ⋏
    checks I a.level a.aug p a.target.F V F T m s (succ z) f

def program (a : LocalFrame n) (D : PTm 2) (M d N x b Z m s : PTm n) : PrimeData n :=
  ⟨a.target,a.C,a.Q,traceWeights D M d N x,b,scaleMat (reciprocal b) Z m s,a.level,a.aug⟩

def uniform (a : LocalFrame (n+1)) (I : Index n) (U : PTm 2)
    (S q c Y X k f J z B R L m N y b Z s : PTm n) :=
  Fm.all (prime (var 0) ⟶ a.tests I.shift U (var 0) (Syn.shift S) (Syn.shift q)
    (Syn.shift c) (Syn.shift Y) (Syn.shift X) (Syn.shift k) (Syn.shift f) (Syn.shift J)
    (Syn.shift z) (Syn.shift B) (Syn.shift R) (Syn.shift L) (Syn.shift m) (Syn.shift N)
    (Syn.shift y) (scaleMat (reciprocal (Syn.shift b)) (Syn.shift Z) (Syn.shift m) (Syn.shift s))
    (Syn.shift s))

def data (a : LocalFrame (n+1)) (D : PTm 2) (M d N x b Z m s : PTm n) : PrimeData (n+1) :=
  a.program D (Syn.shift M) (Syn.shift d) (Syn.shift N) (Syn.shift x) (Syn.shift b)
    (Syn.shift Z) (Syn.shift m) (Syn.shift s)

end LocalFrame

variable {I : Index n} {U D u v : PTm 2} {S q c Y X k f J z B R L m N y P Z s M d x w b : PTm n}

theorem localTests_of_projection {a : LocalFrame n} {p : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] nonzero b)
    (idem : Γ ⊢[PRAAx] idempotent M d)
    (comm : Γ ⊢[PRAAx] preserves D M N d x)
    (act : Γ ⊢[PRAAx] leftAction D u v N d x w)
    (expansion : Γ ⊢[PRAAx] traceExpansion U D P M b m d N y x)
    (h : Γ ⊢[PRAAx] a.tests I U p S q c Y X k f J z B R L m N y (scaleMat (reciprocal b) Z m s) s) :
    Γ ⊢[PRAAx] localTests I U p S q c Y X k f J z B R L m N y P Z s (a.program D M d N x b Z m s) := by
  have proj := weightedProjection_reciprocal hb (traceWeights_action hp idem comm act) expansion
  have scale := ramifiedScale_reciprocal Z (scalarMoves S q c z f B) m s f hb
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI proj (.andI scale h.andE₂.andE₂)))

theorem everyPrime_of_projection {a : LocalFrame (n+1)}
    (hb : Γ ⊢[PRAAx] nonzero b) (idem : Γ ⊢[PRAAx] idempotent M d)
    (comm : Γ ⊢[PRAAx] preserves D M N d x)
    (act : Γ ⊢[PRAAx] leftAction D u v N d x w)
    (expansion : Γ ⊢[PRAAx] traceExpansion U D P M b m d N y x)
    (h : Γ ⊢[PRAAx] a.uniform I U S q c Y X k f J z B R L m N y b Z s) :
    Γ ⊢[PRAAx] everyPrime I U S q c Y X k f J z B R L m N y P Z s (a.data D M d N x b Z m s) := by
  unfold everyPrime
  ipra_enter [hp] with [hb,idem,comm,act,expansion] using [subst_nonzero,subst_idempotent,
    subst_preserves,subst_leftAction,subst_traceExpansion]
  exact localTests_of_projection hp hb idem comm act expansion (h.allOpen.wk.impE hp)

/-- Reuse the action and commutation laws already present in the orbit test. -/
theorem everyPrime_of_orbit {Γ : List (Fm PTm 1)} {A : Inputs} {I : Index 1} {a : LocalFrame 2}
    {D₁ D₂ : ProjectionData 1} {O : OrbitTests 1}
    {r t G H E F ρ l S q c Y X k f J z B R L m N y Z s w b : PTm 1}
    (orbit : Γ ⊢[PRAAx] orbitInputs A r t U u v D₁ D₂ O G H E F Z ρ N m s l y w)
    (hb : Γ ⊢[PRAAx] nonzero b)
    (expansion : Γ ⊢[PRAAx] traceExpansion U U (matMul E F m m m) (matMul E F m m m) b m m N y y)
    (h : Γ ⊢[PRAAx] a.uniform I U S q c Y X k f J z B R L m N y b Z s) :
    let P := matMul E F m m m
    Γ ⊢[PRAAx] everyPrime I U S q c Y X k f J z B R L m N y P Z s (a.data U P m N y b Z m s) := by
  dsimp only [orbitInputs] at orbit
  ipra_rcases orbit as ⟨_,_,pr,_,_,comm,act,_⟩
  exact everyPrime_of_projection hb pr.andE₁ comm act expansion h

#print axioms everyPrime_of_projection
#print axioms everyPrime_of_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
