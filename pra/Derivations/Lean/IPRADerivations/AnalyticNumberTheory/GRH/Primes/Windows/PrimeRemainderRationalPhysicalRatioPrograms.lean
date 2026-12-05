import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalPhysicalEntryFold

/-! The physical numerator and denominator are scalar programs whenever
the physical mesh and observation clocks are scalar programs. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalPhysicalRatioPrograms

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (subst_radiusPoint)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPolynomialExponential (subst_scalarSum)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderNamedMeshClock (clock)
open PrimeRemainderRationalFold (entryBody terminalCostBody)
open PrimeRemainderRationalPhysicalEntryFold
  (physicalDenominator physicalNumerator original_entry_fold_same_physical_node)
open Products (fact)
open SignedGammaExponentialRateStep (input)
open SignedGammaLiteralNodeClock (subst_powerClock)
open SignedGammaRationalMeshBase (multiplierDenominator multiplierNumerator nodeDenominator nodeNumerator)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (f : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt f x) = scalarAt f (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem subst_clock {m : ℕ} (σ : Fin n → PTm m) (S a Q N r : PTm n) :
    Syn.subst σ (clock S a Q N r) = clock (Syn.subst σ S) (Syn.subst σ a) (Syn.subst σ Q) (Syn.subst σ N) (Syn.subst σ r) := by
  unfold clock
  change Syn.subst σ (ap2 (sumF _) N (pairVector 3 ![S,a,Q,r])) =
    ap2 (sumF _) (Syn.subst σ N) (pairVector 3 ![Syn.subst σ S,Syn.subst σ a,Syn.subst σ Q,Syn.subst σ r])
  simp [subst_ap2,pairVector]

private theorem subst_positive_numerator {m : ℕ} (σ : Fin n → PTm m) (q : PTm n) :
    Syn.subst σ (GaussianPositiveRealArithmetic.numerator q) = GaussianPositiveRealArithmetic.numerator (Syn.subst σ q) := by
  simp only [GaussianPositiveRealArithmetic.numerator,RationalSupMetric.numeratorOf,PTm.subst_monus,subst_fstT,subst_sndT]

private theorem subst_physicalNumerator {m : ℕ} (σ : Fin n → PTm m) (grid : Grid) (x Q l L r i : PTm n) :
    Syn.subst σ (physicalNumerator grid x Q l L r i) =
      physicalNumerator grid (Syn.subst σ x) (Syn.subst σ Q) (Syn.subst σ l) (Syn.subst σ L) (Syn.subst σ r) (Syn.subst σ i) := by
  simp [physicalNumerator,nodeNumerator,multiplierNumerator,input,subst_scalarAt,subst_clock,
    subst_powerClock,subst_scalarSum,RationalSupMetric.subst_denominatorOf,
    subst_radiusPoint,pw,fact,subst_ap2]

private theorem subst_physicalDenominator {m : ℕ} (σ : Fin n → PTm m) (grid : Grid) (x Q l L r i : PTm n) :
    Syn.subst σ (physicalDenominator grid x Q l L r i) =
      physicalDenominator grid (Syn.subst σ x) (Syn.subst σ Q) (Syn.subst σ l) (Syn.subst σ L) (Syn.subst σ r) (Syn.subst σ i) := by
  simp [physicalDenominator,nodeDenominator,multiplierDenominator,input,subst_scalarAt,subst_clock,
    subst_powerClock,subst_scalarSum,subst_positive_numerator,subst_radiusPoint,pw,fact,subst_ap2]

/-- The exact natural component bodies on the original grid input. -/
def numeratorProgram (grid : Grid) (Q l L r i : PTm 1) : PTm 1 :=
  physicalNumerator grid (var 0) Q l L r i

def denominatorProgram (grid : Grid) (Q l L r i : PTm 1) : PTm 1 :=
  physicalDenominator grid (var 0) Q l L r i

theorem numerator_at (grid : Grid) (Q l L r i : PTm 1) (x : PTm n) :
    scalarAt (numeratorProgram grid Q l L r i) x = physicalNumerator grid x (scalarAt Q x) (scalarAt l x)
      (scalarAt L x) (scalarAt r x) (scalarAt i x) := by
  simp only [numeratorProgram,scalarAt,subst_physicalNumerator,Syn.subst_var]

theorem denominator_at (grid : Grid) (Q l L r i : PTm 1) (x : PTm n) :
    scalarAt (denominatorProgram grid Q l L r i) x = physicalDenominator grid x (scalarAt Q x) (scalarAt l x)
      (scalarAt L x) (scalarAt r x) (scalarAt i x) := by
  simp only [denominatorProgram,scalarAt,subst_physicalDenominator,Syn.subst_var]

/-- Supply both literal numerator and denominator programs without
additional correspondence premises. The harmonic clocks may differ. -/
theorem original_entry_fold_computed_physical_node (grid : Grid) (horizon Q l₀ L₀ l₁ L₁ r i : PTm 1)
    (data : SmoothingData) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt grid.scale x)) (hQ : Γ ⊢[PRAAx] le one (scalarAt Q x))
    (hi : Γ ⊢[PRAAx] lt (scalarAt i x) (succ (scalarAt grid.order x)))
    (hsmall : Γ ⊢[PRAAx] le (pw (scalarAt grid.scale x) (num 3)) (scalarAt Q x)) :
    let S := scalarAt grid.denominator x
    let a := scalarAt grid.scale x
    let N := succ (scalarAt grid.order x)
    let q := scalarAt Q x
    let t := scalarAt r x
    let U := numeratorProgram grid Q l₀ L₀ r i
    let V := denominatorProgram grid Q l₀ L₀ r i
    let W := numeratorProgram grid Q l₁ L₁ r i
    let Z := denominatorProgram grid Q l₁ L₁ r i
    let E := num 3+num 3
    let K := scalarAt (succ data.cutoff) x
    let C := ap2 (sumF (terminalCostBody grid horizon data)) K x
    let T := scalarAt horizon x
    let F := E*succ S+succ S*succ S*E
    (Γ ⊢[PRAAx] le (RationalHarmonicInterval.horizon (succ S) S (mesh (scalarAt l₀ x))) (scalarAt L₀ x)) →
    (Γ ⊢[PRAAx] le (clock S a q N t) (scalarAt l₀ x)) →
    (Γ ⊢[PRAAx] le (RationalHarmonicInterval.horizon (succ S) S (mesh (scalarAt l₁ x))) (scalarAt L₁ x)) →
    (Γ ⊢[PRAAx] le (clock S a q N t) (scalarAt l₁ x)) →
    (Γ ⊢[PRAAx] distanceBounded (sum (entryBody grid horizon U V data) K x)
      (sum (entryBody grid horizon W Z data) K x) (K*(C*(T*E+F))) (unit t)) := by
  intro S a N q t U V W Z E K C T F hL₀ hl₀ hL₁ hl₁
  exact original_entry_fold_same_physical_node grid horizon U V W Z data x q
    (scalarAt l₀ x) (scalarAt L₀ x) (scalarAt l₁ x) (scalarAt L₁ x) t (scalarAt i x) hS ha hQ hi hsmall
    ((numerator_at grid Q l₀ L₀ r i x).symm ▸ .eqRefl _) ((denominator_at grid Q l₀ L₀ r i x).symm ▸ .eqRefl _)
    ((numerator_at grid Q l₁ L₁ r i x).symm ▸ .eqRefl _) ((denominator_at grid Q l₁ L₁ r i x).symm ▸ .eqRefl _)
    hL₀ hl₀ hL₁ hl₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalPhysicalRatioPrograms
