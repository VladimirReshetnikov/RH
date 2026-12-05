import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerTwistedSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.PrincipalSquareCharacterSamples
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalEulerRealFactorReadback

/-! The literal local Euler factors on the vertical line at ordinate t.
The squared factor is taken at 2t and may use a different phase clock.
Its coefficient is the retained square character or the principal unit. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerTwistedFactors

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open NonrealEulerLocalFactors (factor)
open NonrealEulerCenterPayment (eulerCombination)
open NonrealEulerLocalFactorPerturbation (localBudget local_near_unit)
open NonrealEulerTwistedSamples (squareBudget)
open NonrealEulerRetainedFactorRows (principalFactor)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedCharacterDyadicRadius (phaseClock sample_bound)
open GeneratedExponentTables (count)
open ChangedLevelCharacterSamples (sample)
open GeneratedCharacterSquare (squareSourceDigit squareIndex)
open PrincipalRightUnitArithmetic (unitDirichletRow)
open PrincipalTaylorCommonHead (unitSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowBudget : PTm n := localBudget (squareBudget cyclicProductBudget)

private theorem switch (x w ph : PTm n) : Γ ⊢[PRAAx] qmul x (qmul w ph) ≐ qmul w (qmul x ph) :=
  (qmul_associative x w ph).eqSymm.eqTrans ((qmul_congr (qmul_commutative x w) (.eqRefl _)).eqTrans (qmul_associative w x ph))

theorem retained_factor (q o c K p N a b u v D : PTm n) :
    Γ ⊢[PRAAx] ChangedLevelEulerFactorName.factor q o c K p N a b u v D ≐
      factor (rootWeight K a b N) (unit K) (qmul (sample q o c N) (ComplexPhase.sample p N u v D)) :=
  qsub_congr (.eqRefl _) (switch _ _ _)

theorem principal_factor (q K p N a b u v D : PTm n) (hu : Γ ⊢[PRAAx] gcd N q ≐ one) :
    Γ ⊢[PRAAx] qsub qone (unitDirichletRow q K p N a b u v D) ≐
      factor (rootWeight K a b N) (unit K) (qmul qone (ComplexPhase.sample p N u v D)) := by
  have mask : Γ ⊢[PRAAx] unitSample q N ≐ qone :=
    GaussianDominantPairAlgebra.radius_congr (eqb_of_eq hu) (.eqRefl one)
  exact qsub_congr (.eqRefl _) ((qmul_congr mask (.eqRefl _)).eqTrans (switch _ _ _))

private theorem combination_congr {x x' y y' z z' : PTm n} (e : Γ ⊢[PRAAx] x ≐ x')
    (f : Γ ⊢[PRAAx] y ≐ y') (g : Γ ⊢[PRAAx] z ≐ z') :
    Γ ⊢[PRAAx] eulerCombination x y z ≐ eulerCombination x' y' z' :=
  qmul_congr (congrAp2 GaussianRationalReciprocal.powerF (.eqRefl _) e)
    (qmul_congr (congrAp2 GaussianRationalReciprocal.powerF (.eqRefl _) f) g)

private theorem factor_cap (K N a b x y s : PTm n)
    (hx : Γ ⊢[PRAAx] bounded x (unit s+one) (unit s)) (hy : Γ ⊢[PRAAx] bounded y two one)
    (hxy : Γ ⊢[PRAAx] distanceBounded y (qmul x x) (squareBudget cyclicProductBudget) (unit s)) :
    let T := rootWeight K a b N
    let R := unit K
    Γ ⊢[PRAAx] bounded (eulerCombination (principalFactor K N a b) (factor T R x) (factor T R y))
      (unit s+rowBudget) (unit s) := by
  intro T R
  let V := monus R T
  have eq : Γ ⊢[PRAAx] R ≐ T+V := eq_add_of_le (rw_le K a b N)
  have pos := le_congr (.eqRefl _) eq (unit_positive K)
  have both := local_near_unit T V x y (squareBudget cyclicProductBudget) (unit s) pos (unit_positive s) hx hy hxy
  have estimate := GaussianReconstructionRoots.norm_from_distance _ _ _ _ _ _ (unit_positive s) (le_refl _) both.andE₂ both.andE₁
  have term {z : PTm n} : Γ ⊢[PRAAx] factor T (T+V) z ≐ factor T R z := by
    unfold factor
    exact qsub_congr (.eqRefl _) (qmul_congr (GaussianRationalHorner.ofGaussian_congr (.eqRefl _) eq.eqSymm) (.eqRefl _))
  exact bound_congr (combination_congr term term term) (by unfold rowBudget; ipra_ring) (by ipra_ring) estimate

theorem retained_row (s q o j c K p p₂ N a b u v D : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hj : Γ ⊢[PRAAx] lt j q) (hw : Γ ⊢[PRAAx] lt one (squareSourceDigit q o j))
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] le (phaseClock (s+two)) c)
    (hp : Γ ⊢[PRAAx] le (s+num 3) p) (hp₂ : Γ ⊢[PRAAx] le (s+num 3) p₂) :
    Γ ⊢[PRAAx] bounded (eulerCombination (principalFactor K N a b) (ChangedLevelEulerFactorName.factor q o c K p N a b u v D)
      (ChangedLevelEulerFactorName.factor q (squareIndex q o) c K p₂ N a b (two*u) (two*v) D)) (unit s+rowBudget) (unit s) := by
  have t := NonrealEulerTwistedSamples.retained s q o j c p p₂ N u v D hq ho hj hw hN hD hc hp hp₂
  exact bound_congr (combination_congr (.eqRefl _) (retained_factor _ _ _ _ _ _ _ _ _ _ _).eqSymm
    (retained_factor _ _ _ _ _ _ _ _ _ _ _).eqSymm) (.eqRefl _) (.eqRefl _) (factor_cap K N a b _ _ s t.andE₁ t.andE₂.andE₁ t.andE₂.andE₂)

theorem principal_square_row (s q o c K p p₂ N a b u v D : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hu : Γ ⊢[PRAAx] gcd N q ≐ one) (hsmall : Γ ⊢[PRAAx] le (squareSourceDigit q o (rem N q)) one)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] le (phaseClock (s+two)) c)
    (hp : Γ ⊢[PRAAx] le (s+num 3) p) (hp₂ : Γ ⊢[PRAAx] le (s+num 3) p₂) :
    Γ ⊢[PRAAx] bounded (eulerCombination (principalFactor K N a b) (ChangedLevelEulerFactorName.factor q o c K p N a b u v D)
      (qsub qone (unitDirichletRow q K p₂ N a b (two*u) (two*v) D))) (unit s+rowBudget) (unit s) := by
  have h : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c := le_trans
    (add_le_add_right (num 526) (le_trans (le_trans (le_add_right _ _) (le_add_right (s+two) (s+two)))
      (le_add_right _ _))) hc
  let B := unit (s+two)
  have y : Γ ⊢[PRAAx] bounded qone (B+one) B := bounded_radius_mono _ _ _ _ _ (le_refl one) (unit_positive _)
    (le_congr (one_mul _).eqSymm (Common.mul_one_right _).eqSymm (le_add_right _ _))
    (GaussianRationalReciprocal.qone_bounded)
  have t := NonrealEulerTwistedSamples.twisted s p p₂ N u v D _ qone _ hN hD hp hp₂
    (sample_bound q o c N (s+two) hq ho hc) y (PrincipalSquareCharacterSamples.product_at_unit s q o c N hq ho hu hsmall h)
  exact bound_congr (combination_congr (.eqRefl _) (retained_factor _ _ _ _ _ _ _ _ _ _ _).eqSymm
    (principal_factor q K p₂ N a b (two*u) (two*v) D hu).eqSymm) (.eqRefl _) (.eqRefl _) (factor_cap K N a b _ _ s t.andE₁ t.andE₂.andE₁ t.andE₂.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerTwistedFactors
