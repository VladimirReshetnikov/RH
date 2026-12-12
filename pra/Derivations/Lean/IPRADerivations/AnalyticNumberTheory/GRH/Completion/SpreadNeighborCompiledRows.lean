import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCompiledMark

/-! Keep the arithmetic guards, the geometric maps and the
weighted shell lower bound at every step. The generated family
supplies all component counts and chain checks. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborMetricProgram (Chart chart chart_root)
open SpreadNeighborIntegral (integral)
open SpreadOrthogonalProjector (gram)
open SpreadMatrixTrace (same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def geometry (A : Program) (Z : Family) (seed : PTm 1) (F G : PTm 2)
    (E : PTm 1) (x D a k s : PTm n) :=
  let J := A.withFamily Z.compiled.generated
  let B := (J.installTurns seed F G E).descend seed
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let z := pairT i (Syn.shift x)
    let p := inst1 Z.split z
    let f := inst1 Z.places (Syn.shift x)
    Primes.prime p ⋏ le (succ (num 4*f)) p ⋏
      neg (rem (inst1 Z.discriminant (Syn.shift x)) p ≐ zero) ⋏
      A.localMaps Z seed F G E i (Syn.shift x) ⋏
      B.install.shell p i f (Syn.shift x) (Syn.shift D) (Syn.shift a))

theorem compiled_rows (A R : Program) (Z : Family) (seed : PTm 1) (F G : PTm 2)
    (E : PTm 1) (x D a k s : PTm n) (e : A.params.forms = R.channels.params.forms)
    (h : Γ ⊢[PRAAx] A.geometry Z seed F G E x D a k s) :
    Γ ⊢[PRAAx] A.localRows Z.compiled.generated seed F G E x D a k s := by
  refine .allI (.impI ?_)
  ipra_obtain ⟨hp,room,good,u,b⟩ := h.allOpen.wk.impE Prf.hyp0
  exact .andI hp (.andI room (.andI good (.andI (A.compiled_maps R Z seed F G E _ _ e u) b)))

def compiledProgram (A : Program) (Z : Family) (B P seed : PTm 1) (F G : PTm 2) :=
  let Y := Z.measured.compiled
  let K := chart Y B P
  (K.prepared Y A.channels seed).installedFamily Y.generated seed F G

theorem compiled_checks (A : Program) (Z : Family) (B P seed : PTm 1) (F G : PTm 2)
    (E : PTm 1) (x D a k s : PTm n) :
    let J := A.compiledProgram Z B P seed F G
    let Y := Z.measured.compiled
    let K := chart Y B P
    let m := Z.width x
    let C := inst2 Z.reference zero x
    (Γ ⊢[PRAAx] le one m) →
    (Γ ⊢[PRAAx] integral C m) →
    (Γ ⊢[PRAAx] same C (gram (inst1 P x) (inst1 B x) m) m m) →
    (Γ ⊢[PRAAx] le one s) →
    (Γ ⊢[PRAAx] J.localRows Y.generated seed F G E x D a k s) →
    (Γ ⊢[PRAAx] K.checks Y (J.sized seed) x) := by
  intro J Y K m C hm hi hg hs h
  have v := Z.reference_of_gram x _ _ hm hi hg
  have hd := discriminant_positive h hs
  have u := chart_root Y B P x v hd hg
  have b := compiled_chains ((K.schedule Y A seed).sized seed) Z.measured x (Γ := Γ)
  exact K.funded_checks Y A.channels seed x u b

#print axioms compiled_rows
#print axioms compiled_checks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
