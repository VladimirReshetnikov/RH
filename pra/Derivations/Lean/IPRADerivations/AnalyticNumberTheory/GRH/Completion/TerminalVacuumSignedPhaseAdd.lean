import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.RootWrappedProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSignedPhaseMod
import IPRADerivations.Analysis.Trigonometry.Arctangent.Machin.MachinFullTurnPeriod

/-! The original finite roots of unity multiply at the sum of two
arbitrary signed indices after reduction modulo the phase order. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumSignedPhaseAdd

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (remainder euclidean)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootWrappedProduct (wrapBudget root_sample_product_mod)
open CharacterMachinFullTurnPeriod (full_turn_sample_bound)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (remainder_nat remainder_neg_nat remainder_add)

def budget : PTm n := wrapBudget (num 3+pw (num 3) (num 8))
ipra_subst budget [wrapBudget,CharacterRootPhaseCutoffs.productBudget,pw]

/-- Wrapped multiplication uses the original full-turn estimate. -/
theorem phase_product (p P t : PTm n) (a b : ZT n) (hP : Γ ⊢[PRAAx] le one P)
    (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (qmul (rootSample p P (remainder a P)) (rootSample p P (remainder b P)))
      (rootSample p P (remainder (a+b) P)) budget (unit t) := by
  have e : Γ ⊢[PRAAx] rootSample p P (rem (remainder a P+remainder b P) P) ≐ rootSample p P (remainder (a+b) P) := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl P,(remainder_add P a b hP).eqSymm] using [subst_rootSample]
  exact distance_congr (.eqRefl _) e (.eqRefl _) (.eqRefl _)
    (root_sample_product_mod p P _ _ t _ hP (euclidean a P hP).andE₂ (euclidean b P hP).andE₂ late
      (full_turn_sample_bound p P t hP late))

#print axioms phase_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumSignedPhaseAdd
