import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaLiteralNodeComparison
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SumLemmas

/-!
# Pay the literal geometric node errors on a whole finite mesh

After the harmonic numerator is fixed, a single precision for the
geometric multiplier pays the powered errors at all nodes. The center
multiplication costs are bounded by the sum of their natural budgets.
Both clocks can be increased independently of the physical spacing.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaLiteralNodeClock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedIntegerExponentialSample (sampleBudget)
open CenteredGeometricPrimeMoment (harmonicSlope)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianGammaFiniteApproximantName (exponentialInputData)
open GaussianRootAdequacySchedule (binary_power_budget)
open GaussianRootSchedule (binaryLength)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (power)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderNamedMeshClock (clock)
open Products (fact)
open RationalHarmonicInterval (horizon)
open SignedGammaExponentialRateStep (multiplier)
open SignedGammaLiteralNodeComparison (centerCost compare_at_node powerCost)
open SignedGammaNamedExponentialRate (cutoff)
open SignedGammaNamedGeometricCenter (slopeData)
open SignedGammaNamedPhysicalNode (exponentData sampleData sampleF)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def centerSchema : PTm 4 := centerCost (var 1) (var 2) (var 3) (var 0)
private def centerBody : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 2 (var 1))) centerSchema
private def centerData (S M Q : PTm n) : PTm n := pairVector 2 ![S,M,Q]

def powerClock (A N r : PTm n) : PTm n := r+binaryLength (powerCost A N N)
def centerClock (S M Q N r : PTm n) : PTm n :=
  r+binaryLength (ap2 (sumF centerBody) N (centerData S M Q))

ipra_subst powerCost [sampleBudget,one,two]
ipra_subst centerCost [sampleData,exponentData,exponentialInputData,slopeData,one,two]
ipra_subst powerClock
@[simp] theorem subst_centerData {m : ℕ} (σ : Fin n → PTm m) (S M Q : PTm n) :
    Syn.subst σ (centerData S M Q) = centerData (Syn.subst σ S) (Syn.subst σ M) (Syn.subst σ Q) := by
  simp [centerData,pairVector]
ipra_subst centerClock

private theorem center_cost_at (S M Q i : PTm n) :
    Γ ⊢[PRAAx] inst2 centerBody i (centerData S M Q) ≐ centerCost S M Q i := by
  have read := subst_pairVector_eq (Γ := Γ) centerSchema i ![S,M,Q]
  change Γ ⊢[PRAAx] inst2 centerBody i (centerData S M Q) ≐ Syn.subst ![i,S,M,Q] centerSchema at read
  have unpack : Syn.subst ![i,S,M,Q] centerSchema = centerCost S M Q i := by
    simp [centerSchema,centerCost,sampleData,exponentData,exponentialInputData,slopeData]
  exact unpack ▸ read

private theorem power_cost_le (A N i : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] le (powerCost A N i) (powerCost A N N) := by
  have base := GaussianBoundedIntegerExponential.multiplier_positive (Γ := Γ) N (A+one) one
  have pwOrder := pw_le_pw_exp base (Order.succ_le_succ hi)
  exact add_le_add₂ (mul_le_mul_left (num 4+one) pwOrder) (le_refl two)

theorem pay_power (A N i r p : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hp : Γ ⊢[PRAAx] le (powerClock A N r) p) :
    Γ ⊢[PRAAx] le (powerCost A N i*unit r) (unit p) :=
  le_trans (mul_le_mul_right (unit r) (power_cost_le A N i (le_of_lt hi)))
    (le_trans (binary_power_budget (powerCost A N N) r)
      (pw_le_pw_exp (Common.one_le_succ one) hp))

theorem pay_center (S M Q N i r y : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hy : Γ ⊢[PRAAx] le (centerClock S M Q N r) y) :
    Γ ⊢[PRAAx] le (centerCost S M Q i*unit r) (unit y) := by
  let B := ap2 (sumF centerBody) N (centerData S M Q)
  have boundedCost : Γ ⊢[PRAAx] le (centerCost S M Q i) B :=
    le_congr (center_cost_at S M Q i) (.eqRefl _) (term_le_sum centerBody hi)
  exact le_trans (mul_le_mul_right (unit r) boundedCost)
    (le_trans (binary_power_budget B r) (pw_le_pw_exp (Common.one_le_succ one) hy))

/-- Both extra payments hold uniformly for the original bounded mesh. -/
theorem mesh_payments (S M A Q N r p y : PTm n)
    (hp : Γ ⊢[PRAAx] le (powerClock A N r) p)
    (hy : Γ ⊢[PRAAx] le (centerClock S M Q N r) y) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (le (powerCost (Syn.shift A) (Syn.shift N) (var 0)*unit (Syn.shift r)) (unit (Syn.shift p)) ⋏
        le (centerCost (Syn.shift S) (Syn.shift M) (Syn.shift Q) (var 0)*unit (Syn.shift r))
          (unit (Syn.shift y)))) := by
  ipra_enter [hi] with [power := hp, center := hy] using [subst_powerClock,subst_centerClock]
  exact .andI (pay_power _ _ _ _ _ hi power) (pay_center _ _ _ _ _ _ _ hi center)


/-- After choosing the harmonic sample, use one rate clock and one
exponential observation clock for all of its literal physical nodes. -/
theorem compare_at_mesh_clock (S a Q N l L r i : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (ha : Γ ⊢[PRAAx] le one a) (hQ : Γ ⊢[PRAAx] le one Q)
    (hi : Γ ⊢[PRAAx] lt i N) (hsmall : Γ ⊢[PRAAx] le (pw a (num 3)) Q)
    (hL : Γ ⊢[PRAAx] le (horizon (succ S) S (mesh l)) L)
    (hl : Γ ⊢[PRAAx] le (clock S a Q N r) l) :
    let M := pw a (num 3)
    let A := harmonicSlope a S (mesh l) L
    let c := clock S a Q N r
    let p := c+powerClock A N r
    let y := c+centerClock S M Q N r
    let u := multiplier A (fact L) Q (cutoff A p)
    let t := qadd (radiusPoint one M) (radiusPoint i Q)
    Γ ⊢[PRAAx] distanceBounded
      (qmul (radiusPoint S (succ S)) (power u i)) (ap2 sampleF y (sampleData S M t)) (num 3) (unit r) := by
  intro M A c p y u t
  have hP := le_add_left (Γ := Γ) (powerClock A N r) c
  have hY := le_add_left (Γ := Γ) (centerClock S M Q N r) c
  have payments : Γ ⊢[PRAAx] le (powerCost A N i*unit r) (unit p) ⋏
      le (centerCost S M Q i*unit r) (unit y) := by
    ipra_elim (mesh_payments S M A Q N r p y hP hY) at i with [hi]
      using [subst_powerCost, subst_centerCost, GaussianCoefficientNameBounds.subst_unit]
  exact compare_at_node S a Q N l L p y l r i hS ha hQ hi hL hsmall hl hl
    (le_add_right _ _) (le_add_right _ _) payments.andE₁ payments.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaLiteralNodeClock
