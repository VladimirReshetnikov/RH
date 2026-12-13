import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiPhaseName
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSignedPhaseAdd
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameRingLaws
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.EvalTactics

/-! Addition of signed turn indices gives multiplication of the
actual native Gaussian phase names. All observations can use their
independent precision schedules. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNamedPhaseAdd

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range subst_remainder)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyData multiplyF multiply_fast multiplyModulus product_distance)
open GaussianNameBounds (U sample_bound)
open GaussianNameConjugation (pointwiseEqual equal_samples_cross)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (equivalent_of_envelope multiply_sample_error)
open GaussianRationalDistanceOrder (distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open GaussianValueNormalizerExtensionality (rawDiagonal)
open TerminalVacuumJacobiPhaseName (nameF against_name name_at)
open TerminalVacuumSignedPhaseAdd (phase_product)
open TerminalVacuumSignedPhaseMod (same_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => pw (num 3) (num 8)
local notation "B" => (productBudget : PTm _)

def data (P : PTm n) (a : ZT n) := TerminalVacuumJacobiPhaseName.data P (remainder a P)
def mulData (P : PTm n) (a b : ZT n) := multiplyData nameF nameF (data P a) (data P b)

private def errorCost (P : PTm n) (a b : ZT n) :=
  (multiplyModulus nameF nameF (data P a) (data P b)+one)+
    (B*U nameF (data P b)+C*B)+TerminalVacuumSignedPhaseAdd.budget+B

ipra_subst data [subst_remainder]
ipra_subst mulData
ipra_subst errorCost [productBudget,pw]

theorem name (P : PTm n) (a : ZT n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] pointCN nameF (data P a) :=
  TerminalVacuumJacobiPhaseName.point_name P (remainder a P) hP (le_of_lt (remainder_range _ _ hP))

private theorem multiplication_at (P j : PTm n) (a b : ZT n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 (multiplyF nameF nameF) j (mulData P a b)) (ap2 nameF j (data P (a+b)))
      (errorCost P a b) (unit j) := by
  let p := phasePrecisionFloor j
  let E := unit j
  have hE := unit_positive (Γ := Γ) j
  have hA := name P a hP
  have hB := name P b hP
  have late (c : ZT n) := against_name p P (remainder c P) j j hP
    (le_of_lt (remainder_range _ _ hP)) (le_refl _) (le_refl _)
  have cap := root_sample_bounded p P (remainder a P) hP (le_of_lt (remainder_range _ _ hP))
  have change := product_distance _ _ _ _ B B E (U nameF (data P b)) C hE
    (distance_symmetric _ _ _ _ hE (late a)) (distance_symmetric _ _ _ _ hE (late b))
    (sample_bound nameF (data P b) j hB) cap
  have start := multiply_sample_error nameF nameF (data P a) (data P b) j hA hB
  have compare := phase_product p P j a b hP (le_refl _)
  exact distance_triangle_same _ _ _ _ _ _ hE
    (distance_triangle_same _ _ _ _ _ _ hE (distance_triangle_same _ _ _ _ _ _ hE start change) compare)
    (late (a+b))

/-- Wrapped signed indexing is additive as an exact law of names. -/
theorem multiplication (P : PTm n) (a b : ZT n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF nameF nameF) nameF (mulData P a b) (data P (a+b)) := by
  refine equivalent_of_envelope _ _ _ _ (errorCost P a b)
    (multiply_fast _ _ _ _ (name P a hP) (name P b hP)) (name P (a+b) hP) ?_
  unfold rawDiagonal
  ipra_enter with [hP] using [subst_mulData,subst_data,subst_errorCost,ZT.subst_add]
  let j : PTm (n+1) := var 0
  let sh := fun (z : PTm n) => Syn.shift z
  let shift := fun (z : ZT n) => z.subst (fun i => var i.succ)
  exact multiplication_at (sh P) j (shift a) (shift b) hP

/-- The exact period quotient is immaterial at every observation of
the corresponding native phase. -/
theorem modulus (P : PTm n) (a b k : ZT n) (hP : Γ ⊢[PRAAx] le one P)
    (rel : Γ ⊢[PRAAx] ZT.eq (a-b) (ZT.ofNat P*k)) :
    Γ ⊢[PRAAx] crossEquivalent nameF nameF (data P a) (data P b) := by
  have same := same_residue P a b k hP rel
  apply equal_samples_cross _ _ _ _ (name P a hP) (name P b hP)
  unfold pointwiseEqual
  ipra_enter with [same] using [subst_data,subst_remainder]
  let j : PTm (n+1) := var 0
  unfold data
  exact congrAp2 nameF (.eqRefl j) (by
    ipra_congr (TerminalVacuumJacobiPhaseName.data (var 0) (var 1) : PTm 2)
      with [.eqRefl (Syn.shift P),same] using [TerminalVacuumJacobiPhaseName.subst_data,Syn.shift])

#print axioms multiplication
#print axioms modulus

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNamedPhaseAdd
