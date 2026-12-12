import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborReferenceDual

/-! Separate the local geometry from the shared reference test.
The computed discriminant is automatically positive on a nonempty
descent, because the first local prime does not divide it. This
pays the denominator of the reference dual. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborMetricProgram (chart chart_root)
open SpreadNeighborIntegral (integral)
open SpreadOrthogonalProjector (gram)
open SpreadMatrixTrace (same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def localRows (A : Program) (Z : Family) (seed : PTm 1) (F G : PTm 2)
    (E : PTm 1) (x D a k s : PTm n) :=
  let J := A.withFamily Z
  let B := (J.installTurns seed F G E).descend seed
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let z := pairT i (Syn.shift x)
    let p := inst1 Z.split z
    let f := inst1 Z.places (Syn.shift x)
    Primes.prime p ⋏ le (succ (num 4*f)) p ⋏
      neg (rem (inst1 Z.discriminant (Syn.shift x)) p ≐ zero) ⋏
      A.familyAt Z seed F G E i (Syn.shift x) ⋏
      B.install.shell p i f (Syn.shift x) (Syn.shift D) (Syn.shift a))

private theorem positive_of_residue {d p : PTm n} (h : Γ ⊢[PRAAx] neg (rem d p ≐ zero)) :
    Γ ⊢[PRAAx] le one d := by
  ipra_rcases zero_or_succ d as z | a with [h]
  · exact .botE _ (h.impE ((congrAp2 remF z (.eqRefl _)).eqTrans (rem_zero _)))
  exact Common.one_le_of_pos a

theorem discriminant_positive {A : Program} {Z : Family} {seed E : PTm 1} {F G : PTm 2}
    {x D a k s : PTm n} (h : Γ ⊢[PRAAx] A.localRows Z seed F G E x D a k s)
    (u : Γ ⊢[PRAAx] le one s) : Γ ⊢[PRAAx] le one (inst1 Z.discriminant x) := by
  have v : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶ le one (inst1 Z.discriminant (Syn.shift x))) := by
    ipra_enter [hi] using [subst_inst1]
    exact positive_of_residue (h.allOpen.wk.impE hi).andE₂.andE₂.andE₁
  have u₀ : Γ ⊢[PRAAx] lt zero s := u
  ipra_elim v at zero with [u₀] using [subst_inst1]

theorem measured_descent (A : Program) (Z : Family) (B P seed : PTm 1) (F G : PTm 2)
    (E : PTm 1) (x D a k s : PTm n) :
    let K := chart Z.measured B P
    let J := (K.install Z.measured A).installedFamily Z.measured.generated seed F G
    let m := Z.width x
    let C := inst2 Z.reference zero x
    (Γ ⊢[PRAAx] le one m) →
    (Γ ⊢[PRAAx] integral C m) →
    (Γ ⊢[PRAAx] same C (gram (inst1 P x) (inst1 B x) m) m m) →
    (Γ ⊢[PRAAx] le one s) →
    (Γ ⊢[PRAAx] K.checks Z.measured (J.sized seed) x) →
    (Γ ⊢[PRAAx] J.localRows Z.measured.generated seed F G E x D a k s) →
    (Γ ⊢[PRAAx] (J.sized seed).metrics x ⋏ J.familyDescent Z.measured.generated seed F G E x D a k s) := by
  intro K J m C hm hi hg hs checks rows
  have v := Z.reference_of_gram x _ _ hm hi hg
  have hd := discriminant_positive rows hs
  have u := chart_root Z.measured B P x v hd hg
  exact .andI (K.installed Z.measured A seed F G x u checks) (.andI v rows)

#print axioms measured_descent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
