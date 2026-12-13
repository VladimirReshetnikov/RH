import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassNativeDensity

/-! The actual shell count suffices directly, with no rank bound from an auxiliary system. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadNeighborSeries (mainTerm weighted lower_of_target)
open SpreadNeighborShellSampling (density)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quarter (A : Program) (Z : Family) (radius : PTm 1) (i x Δ a : PTm n) :=
  le (mainTerm A.compact (inst1 Z.split (pairT i x)) i (inst1 Z.places x) x Δ a)
    (num 4*weighted A.compact (nativeCount A Z radius) i x)

theorem quarter_density (A : Program) (Z : Family) (radius : PTm 1)
    (hf : A.base.forms = Z.generated.forms) (hv : A.params.targets = Z.storedTargets)
    (hs : A.base.size = Z.size) (i x Δ a : PTm n)
    (pos : Γ ⊢[PRAAx] le one (inst1 Z.places x))
    (hd : Γ ⊢[PRAAx] le one Δ)
    (pay : Γ ⊢[PRAAx] quarter A Z radius i x Δ a) :
    Γ ⊢[PRAAx] density A.compact (A.storedCount radius) (inst1 Z.split (pairT i x))
      i (inst1 Z.places x) x Δ a := by
  have hb := (FinalLevelPiBracket.size_bounds _
    (FinalLevelPiBracket.precision_positive (Γ := Γ) a)).andE₁
  have e := native_credit A Z radius hf hv hs _ _ (A.positive_size Z hs i x pos)
  dsimp only [density]
  ipra_rw [e] using [SpreadMassFormula.subst_lower]
  unfold quarter mainTerm weighted at pay
  exact lower_of_target _ _ _ _ _ _ _ hd hb pay

#print axioms quarter_density

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
