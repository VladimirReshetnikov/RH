import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitForms
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAssignmentBlocks
import IPRADerivations.Combinatorics.WeightedTests.SpreadAssignmentWindow

/-! # Compute the orbit tests at the first unassigned place

Use the digit assignment maximizing weighted mass. A full assignment
can use the terminal estimate. In the other case the first vacancy
supplies all the required stabilizer and matrix tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9400

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
open LeanProofs.IPRA.Combinatorics.WeightedTests
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalNaturalKernel (KernelWitness)

structure Assignment where
  action : PTm 2
  scale : PTm 2
  rows : PTm 2

variable {n : ℕ} {Γ : List (Fm PTm n)}

def Assignment.tests (B : Assignment) : KernelWitness := ⟨readField, B.rows⟩

def assignments (T : OrbitTests n) (B : Assignment) (q ρ f z : PTm n) :=
  let D := radix (pw q ρ)
  { T with
    fixer := Slots.fixer B.action
    rank := Slots.rank
    coset := Slots.coset B.action B.scale
    vectorChild := refineAt primal
    dualChild := refineAt Slots.dual
    pairing := ResiduePivot.pairing
    vector := orbit B.action primal
    dual := orbit B.action Slots.dual
    lastIndex := pred (pw D f)
    cosetCount := pw (inst2 B.scale zero z) f
    fixerArg := params D f z
    fieldSize := q
    minorCount := succ ρ }

def assigned (T : OrbitTests n) (B : Assignment) (U : PTm 2)
    (G H A N m s b y q ρ f z t : PTm n) :=
  let S := T.assignments B q ρ f z
  let i := S.selected U G H A N m s b y
  let M := pw q ρ
  { S with testArg := atPlace (firstVacant (radix M) f i) M z (window q ρ t) }

def localTests (B : Assignment) (inv : PTm 2) (N q ρ f d u z t i : PTm n) :=
  let M := pw q ρ
  let L := inst2 B.scale zero z
  lt (size (radix M) f i) f ⋏ le one L ⋏
    laws inv B.action N (radix M) f L u z ⋏
    B.tests.atPlaceTests inv B.action N q d u M (firstVacant (radix M) f i) z (window q ρ t) ρ

def assignmentCases (T : OrbitTests n) (B : Assignment) (U inv F : PTm 2)
    (G H A N m s v b y u K x I q ρ f z t : PTm n) (terminal : Fm PTm n) :=
  let S := T.assigned B U G H A N m s b y q ρ f z t
  (S.screened B.tests readCount).decayCases U F G H A N m s v b y K x I q f terminal
    (localTests B inv N q ρ f T.dimension u z t)

theorem forms_of_assignment {T : OrbitTests n} {B : Assignment} {U inv F : PTm 2}
    {G H A N m s v b y u K x I q ρ f z t : PTm n} {terminal : Fm PTm n}
    (hp : Γ ⊢[PRAAx] prime q)
    (h : Γ ⊢[PRAAx] T.assignmentCases B U inv F G H A N m s v b y u K x I q ρ f z t terminal) :
    Γ ⊢[PRAAx] (T.assigned B U G H A N m s b y q ρ f z t).formTests B.tests readCount
      U inv F G H A N m s v b y u K x I q f terminal := by
  let S := T.assignments B q ρ f z
  let i := S.selected U G H A N m s b y
  have hM := pw_one_le (le_trans Common.one_le_two hp.andE₁) ρ
  have hD : Γ ⊢[PRAAx] le one (radix (pw q ρ)) := le_trans hM (le_add_left _ _)
  dsimp only [assignmentCases,decayCases,localTests] at h
  ipra_rcases h as full | ⟨openSum,small,pos,act,geo⟩ with [hp,hM,hD]
  · exact .orI₁ full
  · have labels := cosets_of_equivariant B.scale pos (equivariant_of_laws i hD pos act)
    have tests := KernelWitness.blocks_of_place hp hM act small (le_refl _) geo
    let j := firstVacant (radix (pw q ρ)) f i
    exact .orI₂ (.andI openSum (.andI (pw_one_le pos f) (.andI labels
      (.andI (readCount_at j _ _ _ _ _) (.andI (readField_at j _ _ _ _ _) tests)))))

#print axioms forms_of_assignment

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
